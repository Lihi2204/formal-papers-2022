module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Paquet, "Bi-invariance for Uniform
   Strategies on Event Structures", arXiv:2212.07976 (v4), https://arxiv.org/abs/2212.07976,
   DOI: https://doi.org/10.46298/entics.10498. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07976.UniformStrategies

/-!
# Token Game and Motivating Uniform and Non-Uniform Strategies

This module formalizes the motivating token game and the five introductory strategies (three
uniform and two non-uniform) from Section 1.1 of Hugo Paquet, "Bi-invariance for Uniform Strategies
on Event Structures" (`arXiv:2212.07976v4`).

## Main declarations

- `tokenES`, `tokenPolAut`, `tokenGame`: Discrete token event structure on `Polarity × ℕ` and
  game with independent `Equiv.Perm ℕ` actions on negative and positive tokens coupled by the
  trivial distributive law.
- `tokenStrat1`, `tokenStrat1Uniform`: Copycat-like token-matching strategy and its uniformity
  structure (`posIndex := fun _ ↦ α⁻¹`).
- `tokenStrat2`, `tokenStrat2Uniform`: Empty Blue play strategy and its uniformity structure
  (`posIndex := fun _ ↦ 1`).
- `Strat3Event`, `strat3PosLift`, `tokenStrat3`, `tokenStrat3Uniform`: Free-plus-pair strategy
  playing one initial Blue token and two Blue tokens per Red token, with uniformity structure via
  `strat3PosLift : Equiv.Perm ℕ →* Equiv.Perm ℕ`.
- `Strat4Event`, `tokenStrat4`, `tokenStrat4_not_weakMap_swap02`, `tokenStrat4_not_uniform`:
  Token-2-triggered strategy and proofs of non-uniformity.
- `Strat5Event`, `tokenStrat5`, `tokenStrat5_not_weakMap_swap12`, `tokenStrat5_not_uniform`:
  Index-counting strategy and proofs of non-uniformity.

## Source correspondence

References `fscd.tex` (`arXiv:2212.07976v4`):
- `§1.1` (token game): `tokenES`, `tokenPolAut`, `tokenGame`.
- `§1.1` (copycat-like token-matching uniform strategy): `tokenStrat1ES`, `tokenStrat1Proj`,
  `isStrategyMap_tokenStrat1Proj`, `tokenStrat1`, `tokenStrat1Map`, `tokenStrat1Unif`,
  `tokenStrat1Uniform`.
- `§1.1` (empty Blue play uniform strategy): `tokenStrat2ES`, `tokenStrat2Proj`,
  `isStrategyMap_tokenStrat2Proj`, `tokenStrat2`, `tokenStrat2Map`, `tokenStrat2Unif`,
  `tokenStrat2Uniform`.
- `§1.1` (free-plus-pair uniform strategy): `Strat3Event`, `strat3PosLift`, `tokenStrat3ES`,
  `tokenStrat3Proj`, `isStrategyMap_tokenStrat3Proj`, `tokenStrat3`, `tokenStrat3Map`,
  `tokenStrat3Unif`, `tokenStrat3Uniform`.
- `§1.1` (token-2-triggered non-uniform strategy): `Strat4Event`, `tokenStrat4ES`,
  `tokenStrat4Proj`, `isStrategyMap_tokenStrat4Proj`, `tokenStrat4`,
  `tokenStrat4_not_weakMap_swap02`, `tokenStrat4_not_uniform`.
- `§1.1` (index-counting non-uniform strategy): `Strat5Event`, `tokenStrat5ES`, `tokenStrat5Proj`,
  `isStrategyMap_tokenStrat5Proj`, `tokenStrat5`, `tokenStrat5_not_weakMap_swap12`,
  `tokenStrat5_not_uniform`.
-/

@[expose] public section

namespace Papers.arxiv_2212_07976

/-! ## Token game -/

/-- Discrete, conflict-free event structure of the token game with events `Polarity × ℕ`. -/
def tokenES : EventStructure.{0} where
  Event := Polarity × ℕ
  partialOrder :=
    { le := (· = ·), lt := fun _ _ ↦ False, le_refl := fun _ ↦ rfl,
      le_trans := fun _ _ _ ↦ Eq.trans, lt_iff_le_not_ge := fun _ _ ↦ by simp [eq_comm],
      le_antisymm := fun _ _ h _ ↦ h }
  finite_causes a := (Set.finite_singleton a).subset fun _ h ↦ h
  pol := Prod.fst
  conflict _ _ := False
  conflict_irrefl _ h := h
  conflict_symm h := h
  conflict_hereditary _ h := h

@[simp] theorem tokenES_le_iff {a b : tokenES.Event} : a ≤ b ↔ a = b := Iff.rfl
@[simp] theorem tokenES_pol (a : tokenES.Event) : tokenES.pol a = a.1 := rfl
@[simp] theorem tokenES_conflict (a b : tokenES.Event) : tokenES.conflict a b ↔ False := Iff.rfl

/-- Any finite subset of `Polarity × ℕ` is a configuration of `tokenES`. -/
theorem isConfig_tokenES_iff {s : Set tokenES.Event} : IsConfig tokenES s ↔ s.Finite :=
  ⟨fun h ↦ h.1, fun hs ↦ ⟨hs, fun _ _ ha hba ↦ (hba : _ = _) ▸ ha, fun _ _ _ _ hc ↦ hc⟩⟩

/-- Automorphism of `tokenES` permuting token indices of polarity `k` by `π` while fixing the
opposite polarity. -/
def tokenPolAut (k : Polarity) (π : Equiv.Perm ℕ) : EventStructure.Aut tokenES :=
  let e : tokenES.Event ≃ tokenES.Event :=
    { toFun := fun a ↦ (a.1, if a.1 = k then π a.2 else a.2)
      invFun := fun a ↦ (a.1, if a.1 = k then π⁻¹ a.2 else a.2)
      left_inv := fun ⟨p, n⟩ ↦ by cases p <;> cases k <;> simp <;> rfl
      right_inv := fun ⟨p, n⟩ ↦ by cases p <;> cases k <;> simp <;> rfl }
  EventStructure.Aut.ofOrderConflictEquiv e (fun _ ↦ rfl)
    (fun {a₁ a₂} ↦ by change e a₁ = e a₂ ↔ a₁ = a₂; exact e.apply_eq_iff_eq)
    (fun {_ _} ↦ Iff.rfl)

@[simp] theorem tokenPolAut_apply (k : Polarity) (π : Equiv.Perm ℕ) (a : tokenES.Event) :
    tokenPolAut k π a = (a.1, if a.1 = k then π a.2 else a.2) := rfl

lemma tokenPolAut_one (k : Polarity) : tokenPolAut k 1 = 1 :=
  EventStructure.Aut.ext fun ev ↦ by
    rw [tokenPolAut_apply, EventStructure.Aut.one_apply]
    rcases ev with ⟨p, n⟩; cases p <;> simp <;> rfl

lemma tokenPolAut_mul (k : Polarity) (π₁ π₂ : Equiv.Perm ℕ) :
    tokenPolAut k (π₁ * π₂) = tokenPolAut k π₁ * tokenPolAut k π₂ :=
  EventStructure.Aut.ext fun ev ↦ by
    rw [EventStructure.Aut.mul_apply, tokenPolAut_apply, tokenPolAut_apply, tokenPolAut_apply]
    rcases ev with ⟨p, n⟩; cases p <;> cases k <;> simp <;> rfl

/-- The token game on `tokenES` with `Neg = Pos = Equiv.Perm ℕ` acting independently on `.neg`
and `.pos` tokens and coupled by `GroupDistLaw.trivial`. -/
def tokenGame : Game.{0} where
  es := tokenES
  Neg := Equiv.Perm ℕ
  Pos := Equiv.Perm ℕ
  negAct :=
    { toFun := tokenPolAut .neg
      map_one' := tokenPolAut_one .neg
      map_mul' := tokenPolAut_mul .neg }
  posAct :=
    { toFun := tokenPolAut .pos
      map_one' := tokenPolAut_one .pos
      map_mul' := tokenPolAut_mul .pos }
  isNegAction := fun π x y hx hxy ⟨p, n⟩ hp ↦ by
    cases p with
    | neg =>
      have hmem : ((.neg, n) : tokenES.Event) ∈ x.1 := by
        by_contra hnx; exact Polarity.noConfusion (hxy.2 (.neg, n) hp hnx)
      exact hx (.neg, n) hmem
    | pos => rfl
  isPosAction := fun π x y hx hxy ⟨p, n⟩ hp ↦ by
    cases p with
    | neg => rfl
    | pos =>
      have hmem : ((.pos, n) : tokenES.Event) ∈ x.1 := by
        by_contra hnx; exact Polarity.noConfusion (hxy.2 (.pos, n) hp hnx)
      exact hx (.pos, n) hmem
  distLaw := GroupDistLaw.trivial (Equiv.Perm ℕ) (Equiv.Perm ℕ)
  act_dist := fun _ _ ⟨p, _⟩ ↦ by cases p <;> rfl

theorem tokenGame_es : tokenGame.es = tokenES := rfl
theorem tokenGame_Neg : tokenGame.Neg = Equiv.Perm ℕ := rfl
theorem tokenGame_Pos : tokenGame.Pos = Equiv.Perm ℕ := rfl
@[simp] theorem tokenGame_negAct_neg (π : Equiv.Perm ℕ) (n : ℕ) :
    tokenGame.negAct π (.neg, n) = (.neg, π n) := rfl
@[simp] theorem tokenGame_negAct_pos (π : Equiv.Perm ℕ) (n : ℕ) :
    tokenGame.negAct π (.pos, n) = (.pos, n) := rfl
@[simp] theorem tokenGame_posAct_neg (π : Equiv.Perm ℕ) (n : ℕ) :
    tokenGame.posAct π (.neg, n) = (.neg, n) := rfl
@[simp] theorem tokenGame_posAct_pos (π : Equiv.Perm ℕ) (n : ℕ) :
    tokenGame.posAct π (.pos, n) = (.pos, π n) := rfl
@[simp] theorem tokenGame_distLaw :
    tokenGame.distLaw = GroupDistLaw.trivial (Equiv.Perm ℕ) (Equiv.Perm ℕ) := rfl

private theorem isStrategyMap_tokenProj_of {E : EventStructure.{0}}
    (proj : EventStructure.Hom E tokenES) (hinj : Function.Injective proj)
    (hconf : ∀ a b : E.Event, ¬ E.conflict a b)
    (harrows : ∀ {a b : E.Event}, b < a → E.pol b = .neg ∧ E.pol a = .pos)
    (hneg : ∀ n : ℕ, ∃ e : E.Event, proj e = (.neg, n)) : IsStrategyMap proj where
  receptive x z hz := by
    have hy_dc : IsDownClosed E (proj ⁻¹' z.1) := by
      intro a b ha hba
      rcases lt_or_eq_of_le hba with hlt | rfl
      · have hpos : E.pol a = .pos := (harrows hlt).2
        have hmemx : proj a ∈ (proj.mapConfig x).1 := by
          by_contra hnx
          have hpol := hz.2 (proj a) ha hnx
          have hmp : tokenES.pol (proj a) = E.pol a := proj.map_pol a
          change tokenES.pol (proj a) = .neg at hpol
          rw [hmp, hpos] at hpol; cases hpol
        rcases hmemx with ⟨a', ha', haa'⟩
        exact hz.1 ⟨b, x.downClosed ((hinj haa') ▸ ha') hba, rfl⟩
      · exact ha
    let y : Config E :=
      ⟨proj ⁻¹' z.1, z.finite.preimage hinj.injOn, hy_dc, fun _ _ _ _ ↦ hconf _ _⟩
    refine ⟨y, ⟨fun e he ↦ hz.1 ⟨e, he, rfl⟩, Config.ext (Set.ext fun ⟨p, m⟩ ↦ ?_)⟩, ?_⟩
    · simp only [EventStructure.Hom.coe_mapConfig]
      refine ⟨fun ⟨e, he, heq⟩ ↦ heq ▸ he, fun hm ↦ ?_⟩
      by_cases hmx : ((p, m) : tokenES.Event) ∈ (proj.mapConfig x).1
      · rcases hmx with ⟨e, he, heq⟩; exact ⟨e, (by simpa [y, heq] using hm : e ∈ y.1), heq⟩
      · have hp : p = .neg := hz.2 (p, m) hm hmx
        subst hp; obtain ⟨e, he⟩ := hneg m
        exact ⟨e, (by simpa [y, he] using hm : e ∈ y.1), he⟩
    · intro y' ⟨_, hy'⟩
      refine Config.ext (Set.ext fun e ↦ ?_)
      have hmem := congrArg (fun c : Config tokenES ↦ proj e ∈ c.1) hy'
      change e ∈ y'.1 ↔ proj e ∈ z.1
      rw [← hmem]
      exact ⟨fun he ↦ ⟨e, he, rfl⟩, fun ⟨e', he', heq⟩ ↦ (hinj heq) ▸ he'⟩
  courteous x z hz := by
    have hy_dc : IsDownClosed E (proj ⁻¹' z.1) := by
      intro a b ha hba
      rcases lt_or_eq_of_le hba with hlt | rfl
      · have hnegb : E.pol b = .neg := (harrows hlt).1
        rcases hz.1 ha with ⟨a', ha', haa'⟩
        have hbx : b ∈ x.1 := x.downClosed ((hinj haa') ▸ ha') hba
        by_contra hnz
        have hpol := hz.2 (proj b) ⟨b, hbx, rfl⟩ hnz
        have hmp : tokenES.pol (proj b) = E.pol b := proj.map_pol b
        change tokenES.pol (proj b) = .pos at hpol
        rw [hmp, hnegb] at hpol; cases hpol
      · exact ha
    let y : Config E :=
      ⟨proj ⁻¹' z.1, z.finite.preimage hinj.injOn, hy_dc, fun _ _ _ _ ↦ hconf _ _⟩
    refine ⟨y, fun e he ↦ ?_, Config.ext (Set.ext fun a ↦ ?_)⟩
    · rcases hz.1 (he : proj e ∈ z.1) with ⟨e', he', heq⟩; exact (hinj heq) ▸ he'
    · simp only [EventStructure.Hom.coe_mapConfig, Set.mem_image]
      refine ⟨fun ⟨e, he, heq⟩ ↦ heq ▸ he, fun ha ↦ ?_⟩
      rcases hz.1 ha with ⟨e, _, heq⟩; exact ⟨e, (by simpa [y, heq] using ha : e ∈ y.1), heq⟩

/-! ## Uniform strategy 1: copycat-like token matching -/

/-- Event structure for the token-matching strategy: events `Polarity × ℕ`, causal dependency
`(.neg, n) < (.pos, n)`, and empty conflict. -/
def tokenStrat1ES : EventStructure.{0} where
  Event := Polarity × ℕ
  partialOrder :=
    { le := fun e₁ e₂ ↦ e₁.2 = e₂.2 ∧ (e₁.1 = e₂.1 ∨ e₁.1 = .neg)
      lt := fun e₁ e₂ ↦ e₁.2 = e₂.2 ∧ e₁.1 = .neg ∧ e₂.1 = .pos
      le_refl := fun _ ↦ ⟨rfl, Or.inl rfl⟩
      le_trans := fun _ _ _ h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, by rcases h₁.2 with h | h <;> simp_all⟩
      lt_iff_le_not_ge := fun ⟨p₁, _⟩ ⟨p₂, _⟩ ↦ by cases p₁ <;> cases p₂ <;> simp [eq_comm]
      le_antisymm := fun ⟨p₁, _⟩ ⟨p₂, _⟩ h₁ h₂ ↦ by cases p₁ <;> cases p₂ <;> simp_all }
  finite_causes a := by
    refine ((Set.finite_singleton (.pos, a.2)).insert (.neg, a.2)).subset fun ⟨p, m⟩ hm ↦ ?_
    have hmeq : m = a.2 := hm.1; cases p <;> simp [hmeq]
  pol := Prod.fst
  conflict _ _ := False
  conflict_irrefl _ h := h
  conflict_symm h := h
  conflict_hereditary _ h := h

/-- Causality `(.neg, n) ≤ (.pos, n)` in `tokenStrat1ES`. -/
theorem tokenStrat1_neg_le_pos (n : ℕ) :
    @LE.le tokenStrat1ES.Event _ (.neg, n) (.pos, n) := ⟨rfl, Or.inr rfl⟩

/-- Strict causality `(.neg, n) < (.pos, n)` in `tokenStrat1ES`. -/
theorem tokenStrat1_neg_lt_pos (n : ℕ) :
    @LT.lt tokenStrat1ES.Event _ (.neg, n) (.pos, n) := ⟨rfl, rfl, rfl⟩

/-- Identity-on-events projection from `tokenStrat1ES` into `tokenES`. -/
def tokenStrat1Proj : EventStructure.Hom tokenStrat1ES tokenES where
  toFun := id
  map_pol _ := rfl
  map_config x := isConfig_tokenES_iff.mpr (x.finite.image _)
  injOn_config _ := Set.injOn_id _

@[simp] theorem tokenStrat1Proj_apply (e : tokenStrat1ES.Event) : tokenStrat1Proj e = e := rfl

/-- `tokenStrat1Proj` is a strategy map. -/
theorem isStrategyMap_tokenStrat1Proj : IsStrategyMap tokenStrat1Proj :=
  isStrategyMap_tokenProj_of tokenStrat1Proj Function.injective_id (fun _ _ h ↦ h)
    (fun hlt ↦ ⟨hlt.2.1, hlt.2.2⟩) (fun n ↦ ⟨(.neg, n), rfl⟩)

/-- Copycat-like token-matching strategy on `tokenGame`. -/
def tokenStrat1 : Strategy tokenGame where
  es := tokenStrat1ES
  proj := tokenStrat1Proj
  isStrategy := isStrategyMap_tokenStrat1Proj

/-- Weak map `α • tokenStrat1 → tokenStrat1` permuting both Red and Blue tokens by `α` with
positive response `α⁻¹`. -/
def tokenStrat1Map (α : Equiv.Perm ℕ) :
    WeakStrategyMap (negActStrategy α tokenStrat1) tokenStrat1 where
  toHom :=
    let f : tokenStrat1ES.Event ≃ tokenStrat1ES.Event :=
      { toFun := fun ⟨p, n⟩ ↦ (p, α n), invFun := fun ⟨p, n⟩ ↦ (p, α⁻¹ n),
        left_inv := fun ⟨p, n⟩ ↦ by simp; rfl, right_inv := fun ⟨p, n⟩ ↦ by simp; rfl }
    EventStructure.Hom.ofOrderConflictEquiv f (fun _ ↦ rfl)
      (fun {e₁ e₂} ↦ by
        rcases e₁ with ⟨p₁, n₁⟩; rcases e₂ with ⟨p₂, n₂⟩
        change (α n₁ = α n₂ ∧ (p₁ = p₂ ∨ p₁ = .neg)) ↔ (n₁ = n₂ ∧ (p₁ = p₂ ∨ p₁ = .neg))
        simp only [α.apply_eq_iff_eq])
      (fun {_ _} ↦ Iff.rfl)
  posIndex := fun _ ↦ α⁻¹
  comm _ e _ := by
    rcases e with ⟨p, n⟩
    cases p with
    | neg => rfl
    | pos => change ((.pos, α⁻¹ (α n)) : Polarity × ℕ) = (.pos, n); simp

@[simp] theorem tokenStrat1Map_apply (α : Equiv.Perm ℕ) (p : Polarity) (n : ℕ) :
    tokenStrat1Map α (p, n) = (p, α n) := rfl
@[simp] theorem tokenStrat1Map_posIndex (α : Equiv.Perm ℕ) (x : Config tokenStrat1ES) :
    (tokenStrat1Map α).posIndex x = α⁻¹ := rfl

/-- Uniformity structure on `tokenStrat1` via `tokenStrat1Map`. -/
def tokenStrat1Unif : Uniformity tokenStrat1 where
  map := tokenStrat1Map
  unit x := by
    let x' : Config tokenStrat1ES := x
    change ((1 : Equiv.Perm ℕ)⁻¹, (tokenStrat1Map 1).toHom.mapConfig x') = (1, x')
    refine Prod.ext inv_one (Config.ext (Set.ext fun ev ↦ ?_))
    exact ⟨fun ⟨e, he, h⟩ ↦ h ▸ he, fun he ↦ ⟨ev, he, by cases ev; rfl⟩⟩
  assoc α' α x := by
    let α₁ : Equiv.Perm ℕ := α'; let α₀ : Equiv.Perm ℕ := α
    let x' : Config tokenStrat1ES := x
    change ((α₁ * α₀)⁻¹, (tokenStrat1Map (α₁ * α₀)).toHom.mapConfig x') =
      let r := GroupDistLaw.trivial (Equiv.Perm ℕ) (Equiv.Perm ℕ) (α₁, α₀⁻¹)
      (r.1 * r.2⁻¹, (tokenStrat1Map r.2).toHom.mapConfig ((tokenStrat1Map α₀).toHom.mapConfig x'))
    rw [GroupDistLaw.trivial_apply]; dsimp only; rw [mul_inv_rev]
    refine Prod.ext rfl (Config.ext (Set.ext fun e ↦ ⟨?_, ?_⟩))
    · rintro ⟨t, ht, heq⟩; exact ⟨(tokenStrat1Map α₀).toHom t, ⟨t, ht, rfl⟩,
        by rw [← heq]; cases t; rfl⟩
    · rintro ⟨u, ⟨t, ht, hu⟩, heq⟩; exact ⟨t, ht, by rw [← hu] at heq; rw [← heq]; cases t; rfl⟩

/-- The token-matching strategy packaged as a `UniformStrategy tokenGame`. -/
def tokenStrat1Uniform : UniformStrategy tokenGame := ⟨tokenStrat1, tokenStrat1Unif⟩

theorem tokenStrat1Uniform_toStrategy : tokenStrat1Uniform.toStrategy = tokenStrat1 := rfl
@[simp] theorem tokenStrat1Uniform_phiMap_neg (α : Equiv.Perm ℕ) (n : ℕ) :
    tokenStrat1Uniform.phiMap α (.neg, n) = (.neg, α n) := rfl
@[simp] theorem tokenStrat1Uniform_phiMap_pos (α : Equiv.Perm ℕ) (n : ℕ) :
    tokenStrat1Uniform.phiMap α (.pos, n) = (.pos, α n) := rfl
@[simp] theorem tokenStrat1Uniform_phiMap_posIndex (α : Equiv.Perm ℕ)
    (x : Config tokenStrat1Uniform.es) : (tokenStrat1Uniform.phiMap α).posIndex x = α⁻¹ := rfl

/-! ## Uniform strategy 2: empty Blue play -/

/-- Event structure for the empty-Blue strategy: discrete negative events `ℕ`. -/
def tokenStrat2ES : EventStructure.{0} where
  Event := ℕ
  partialOrder :=
    { le := (· = ·), lt := fun _ _ ↦ False, le_refl := fun _ ↦ rfl,
      le_trans := fun _ _ _ ↦ Eq.trans, lt_iff_le_not_ge := fun _ _ ↦ by simp [eq_comm],
      le_antisymm := fun _ _ h _ ↦ h }
  finite_causes a := (Set.finite_singleton a).subset fun _ h ↦ h
  pol _ := .neg
  conflict _ _ := False
  conflict_irrefl _ h := h
  conflict_symm h := h
  conflict_hereditary _ h := h

/-- Projection of `tokenStrat2ES` onto Red tokens `(.neg, n)` of `tokenES`. -/
def tokenStrat2Proj : EventStructure.Hom tokenStrat2ES tokenES where
  toFun n := (.neg, n)
  map_pol _ := rfl
  map_config x := isConfig_tokenES_iff.mpr (x.finite.image _)
  injOn_config _ _ _ _ _ h := (Prod.ext_iff.mp h).2

@[simp] theorem tokenStrat2Proj_apply (n : ℕ) : tokenStrat2Proj n = (.neg, n) := rfl

/-- `tokenStrat2Proj` is a strategy map. -/
theorem isStrategyMap_tokenStrat2Proj : IsStrategyMap tokenStrat2Proj :=
  isStrategyMap_tokenProj_of tokenStrat2Proj (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
    (fun _ _ h ↦ h) (fun hlt ↦ False.elim hlt) (fun n ↦ ⟨n, rfl⟩)

/-- Empty Blue play strategy on `tokenGame`. -/
def tokenStrat2 : Strategy tokenGame where
  es := tokenStrat2ES
  proj := tokenStrat2Proj
  isStrategy := isStrategyMap_tokenStrat2Proj

/-- Weak map `α • tokenStrat2 → tokenStrat2` acting by `α` on `ℕ` with `posIndex := 1`. -/
def tokenStrat2Map (α : Equiv.Perm ℕ) :
    WeakStrategyMap (negActStrategy α tokenStrat2) tokenStrat2 where
  toHom := EventStructure.Hom.ofOrderConflictEquiv α (fun _ ↦ rfl)
    (fun {n₁ n₂} ↦ by change α n₁ = α n₂ ↔ n₁ = n₂; exact α.apply_eq_iff_eq)
    (fun {_ _} ↦ Iff.rfl)
  posIndex := fun _ ↦ 1
  comm _ _ _ := rfl

@[simp] theorem tokenStrat2Map_apply (α : Equiv.Perm ℕ) (n : ℕ) : tokenStrat2Map α n = α n := rfl
@[simp] theorem tokenStrat2Map_posIndex (α : Equiv.Perm ℕ) (x : Config tokenStrat2ES) :
    (tokenStrat2Map α).posIndex x = 1 := rfl

/-- Uniformity structure on `tokenStrat2` via `tokenStrat2Map`. -/
def tokenStrat2Unif : Uniformity tokenStrat2 where
  map := tokenStrat2Map
  unit x := by
    let x' : Config tokenStrat2ES := x
    change ((1 : Equiv.Perm ℕ), (tokenStrat2Map 1).toHom.mapConfig x') = (1, x')
    refine Prod.ext rfl (Config.ext (Set.ext fun n ↦ ?_))
    exact ⟨fun ⟨m, hm, h⟩ ↦ h ▸ hm, fun hn ↦ ⟨n, hn, rfl⟩⟩
  assoc α' α x := by
    let α₁ : Equiv.Perm ℕ := α'; let α₀ : Equiv.Perm ℕ := α
    let x' : Config tokenStrat2ES := x
    change ((1 : Equiv.Perm ℕ), (tokenStrat2Map (α₁ * α₀)).toHom.mapConfig x') =
      let r := GroupDistLaw.trivial (Equiv.Perm ℕ) (Equiv.Perm ℕ) (α₁, (1 : Equiv.Perm ℕ))
      (r.1 * 1, (tokenStrat2Map r.2).toHom.mapConfig ((tokenStrat2Map α₀).toHom.mapConfig x'))
    rw [GroupDistLaw.trivial_apply]; dsimp only; rw [one_mul]
    refine Prod.ext rfl (Config.ext (Set.ext fun n ↦ ⟨?_, ?_⟩))
    · rintro ⟨m, hm, heq⟩; exact ⟨(tokenStrat2Map α₀).toHom m, ⟨m, hm, rfl⟩, heq⟩
    · rintro ⟨u, ⟨m, hm, hu⟩, heq⟩; exact ⟨m, hm, by rw [← hu] at heq; exact heq⟩

/-- The empty Blue play strategy packaged as a `UniformStrategy tokenGame`. -/
def tokenStrat2Uniform : UniformStrategy tokenGame := ⟨tokenStrat2, tokenStrat2Unif⟩

theorem tokenStrat2Uniform_toStrategy : tokenStrat2Uniform.toStrategy = tokenStrat2 := rfl
@[simp] theorem tokenStrat2Uniform_phiMap_apply (α : Equiv.Perm ℕ) (n : ℕ) :
    tokenStrat2Uniform.phiMap α n = α n := rfl
@[simp] theorem tokenStrat2Uniform_phiMap_posIndex (α : Equiv.Perm ℕ)
    (x : Config tokenStrat2Uniform.es) : (tokenStrat2Uniform.phiMap α).posIndex x = 1 := rfl

/-! ## Uniform strategy 3: free Blue token plus two per Red token -/

/-- Events of the free-plus-pair token strategy: Red tokens `red n`, one unguarded Blue token
`blueFree`, and two Blue response tokens `bluePair n false`, `bluePair n true` for each `n`. -/
inductive Strat3Event : Type
  | red (n : ℕ)
  | blueFree
  | bluePair (n : ℕ) (b : Bool)
  deriving DecidableEq, Repr

/-- Equivalence coding `Unit ⊕ (ℕ × Bool)` onto `ℕ`
(`inl () ↦ 0`, `inr (n, b) ↦ 2 * n + cond b 2 1`). -/
def strat3PosCodeEquiv : Unit ⊕ (ℕ × Bool) ≃ ℕ where
  toFun
    | .inl () => 0
    | .inr (n, b) => 2 * n + cond b 2 1
  invFun
    | 0 => .inl ()
    | k + 1 => .inr (k / 2, decide (k % 2 = 1))
  left_inv x := by
    rcases x with ⟨⟩ | ⟨n, b⟩
    · rfl
    · cases b
      · change Sum.inr ((2 * n) / 2, decide ((2 * n) % 2 = 1)) = Sum.inr (n, false)
        have h1 : (2 * n) / 2 = n := by omega
        have h2 : decide ((2 * n) % 2 = 1) = false := by
          simp only [decide_eq_false_iff_not]; omega
        rw [h1, h2]
      · change Sum.inr ((2 * n + 1) / 2, decide ((2 * n + 1) % 2 = 1)) = Sum.inr (n, true)
        have h1 : (2 * n + 1) / 2 = n := by omega
        have h2 : decide ((2 * n + 1) % 2 = 1) = true := by simp only [decide_eq_true_eq]; omega
        rw [h1, h2]
  right_inv m := by
    cases m with
    | zero => rfl
    | succ k => dsimp only; by_cases hk : k % 2 = 1 <;> simp [hk] <;> omega

/-- Positive symmetry lift `Equiv.Perm ℕ →* Equiv.Perm ℕ` fixing `0` and sending
`2 * n + 1 ↦ 2 * α n + 1` and `2 * n + 2 ↦ 2 * α n + 2`. -/
def strat3PosLift : Equiv.Perm ℕ →* Equiv.Perm ℕ where
  toFun α := strat3PosCodeEquiv.permCongr
    (Equiv.sumCongr (Equiv.refl Unit) (Equiv.prodCongr α (Equiv.refl Bool)))
  map_one' := by
    ext m; simp only [Equiv.permCongr_apply, Equiv.Perm.one_apply]
    rcases strat3PosCodeEquiv.surjective m with ⟨⟨⟩ | ⟨n, b⟩, rfl⟩ <;> simp
  map_mul' α₁ α₂ := by
    ext m; simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
    rcases strat3PosCodeEquiv.surjective m with ⟨⟨⟩ | ⟨n, b⟩, rfl⟩ <;> simp

@[simp] theorem strat3PosLift_zero (α : Equiv.Perm ℕ) : strat3PosLift α 0 = 0 := rfl

theorem strat3PosLift_cond (α : Equiv.Perm ℕ) (n : ℕ) (b : Bool) :
    strat3PosLift α (2 * n + cond b 2 1) = 2 * α n + cond b 2 1 := by
  change strat3PosCodeEquiv (Equiv.sumCongr (Equiv.refl Unit) (Equiv.prodCongr α (Equiv.refl Bool))
    (strat3PosCodeEquiv.symm (strat3PosCodeEquiv (.inr (n, b))))) = 2 * α n + cond b 2 1
  rw [strat3PosCodeEquiv.symm_apply_apply]; rfl

@[simp] theorem strat3PosLift_odd (α : Equiv.Perm ℕ) (n : ℕ) :
    strat3PosLift α (2 * n + 1) = 2 * α n + 1 := strat3PosLift_cond α n false
@[simp] theorem strat3PosLift_even (α : Equiv.Perm ℕ) (n : ℕ) :
    strat3PosLift α (2 * n + 2) = 2 * α n + 2 := strat3PosLift_cond α n true

/-- Causal partial order relation on `Strat3Event` (`red n ≤ bluePair n b` plus reflexivity). -/
def strat3LE : Strat3Event → Strat3Event → Prop
  | .red n₁, .red n₂ => n₁ = n₂
  | .red n₁, .bluePair n₂ _ => n₁ = n₂
  | .blueFree, .blueFree => True
  | .bluePair n₁ b₁, .bluePair n₂ b₂ => n₁ = n₂ ∧ b₁ = b₂
  | _, _ => False

/-- Strict causal relation on `Strat3Event` (`red n < bluePair n b`). -/
def strat3LT : Strat3Event → Strat3Event → Prop
  | .red n₁, .bluePair n₂ _ => n₁ = n₂
  | _, _ => False

/-- Event structure for the free-plus-pair strategy with `red n < bluePair n b` and empty
conflict. -/
def tokenStrat3ES : EventStructure.{0} where
  Event := Strat3Event
  partialOrder :=
    { le := strat3LE, lt := strat3LT,
      le_refl := fun e ↦ by cases e <;> simp [strat3LE],
      le_trans := fun e₁ e₂ e₃ h₁ h₂ ↦ by
        cases e₁ <;> cases e₂ <;> cases e₃ <;> simp_all [strat3LE],
      lt_iff_le_not_ge := fun e₁ e₂ ↦ by
        cases e₁ <;> cases e₂ <;> simp [strat3LE, strat3LT, eq_comm],
      le_antisymm := fun e₁ e₂ h₁ h₂ ↦ by cases e₁ <;> cases e₂ <;> simp_all [strat3LE] }
  finite_causes a := by
    cases a with
    | red n =>
      refine (Set.finite_singleton (.red n)).subset fun b hb ↦ ?_
      change strat3LE b (.red n) at hb; cases b <;> simp_all [strat3LE]
    | blueFree =>
      refine (Set.finite_singleton .blueFree).subset fun b hb ↦ ?_
      change strat3LE b .blueFree at hb; cases b <;> simp_all [strat3LE]
    | bluePair n b =>
      refine ((Set.finite_singleton (.bluePair n b)).insert (.red n)).subset fun c hc ↦ ?_
      change strat3LE c (.bluePair n b) at hc; cases c <;> simp_all [strat3LE]
  pol | .red _ => .neg | .blueFree => .pos | .bluePair _ _ => .pos
  conflict _ _ := False
  conflict_irrefl _ h := h
  conflict_symm h := h
  conflict_hereditary _ h := h

/-- Causality `red n ≤ bluePair n b` in `tokenStrat3ES`. -/
theorem tokenStrat3_red_le_bluePair (n : ℕ) (b : Bool) :
    @LE.le tokenStrat3ES.Event _ (.red n) (.bluePair n b) := rfl

/-- Strict causality `red n < bluePair n b` in `tokenStrat3ES`. -/
theorem tokenStrat3_red_lt_bluePair (n : ℕ) (b : Bool) :
    @LT.lt tokenStrat3ES.Event _ (.red n) (.bluePair n b) := rfl

/-- Underlying projection function `Strat3Event → Polarity × ℕ`. -/
def tokenStrat3ProjFun : Strat3Event → Polarity × ℕ
  | .red n => (.neg, n)
  | .blueFree => (.pos, 0)
  | .bluePair n b => (.pos, 2 * n + cond b 2 1)

/-- `tokenStrat3ProjFun` is globally injective. -/
theorem tokenStrat3ProjFun_injective : Function.Injective tokenStrat3ProjFun := by
  rintro (n₁ | ⟨⟩ | ⟨n₁, b₁⟩) (n₂ | ⟨⟩ | ⟨n₂, b₂⟩) h <;>
    simp only [tokenStrat3ProjFun, Prod.mk.injEq] at h
  · exact congrArg Strat3Event.red h.2
  · cases h.1
  · cases h.1
  · cases h.1
  · rfl
  · cases b₂ <;> simp at h
  · cases h.1
  · cases b₁ <;> simp at h
  · cases b₁ <;> cases b₂ <;> simp at h
    · exact congrArg (Strat3Event.bluePair · false) (by omega)
    · omega
    · omega
    · exact congrArg (Strat3Event.bluePair · true) (by omega)

/-- Projection map from `tokenStrat3ES` into `tokenES`. -/
def tokenStrat3Proj : EventStructure.Hom tokenStrat3ES tokenES where
  toFun := tokenStrat3ProjFun
  map_pol e := by cases e <;> rfl
  map_config x := isConfig_tokenES_iff.mpr (x.finite.image _)
  injOn_config _ := tokenStrat3ProjFun_injective.injOn

@[simp] theorem tokenStrat3Proj_red (n : ℕ) : tokenStrat3Proj (.red n) = (.neg, n) := rfl
@[simp] theorem tokenStrat3Proj_blueFree : tokenStrat3Proj .blueFree = (.pos, 0) := rfl
@[simp] theorem tokenStrat3Proj_bluePair (n : ℕ) (b : Bool) :
    tokenStrat3Proj (.bluePair n b) = (.pos, 2 * n + cond b 2 1) := rfl

/-- `tokenStrat3Proj` is a strategy map. -/
theorem isStrategyMap_tokenStrat3Proj : IsStrategyMap tokenStrat3Proj :=
  isStrategyMap_tokenProj_of tokenStrat3Proj tokenStrat3ProjFun_injective (fun _ _ h ↦ h)
    (fun {a b} hlt ↦ by cases a <;> cases b <;> first | exact False.elim hlt | exact ⟨rfl, rfl⟩)
    (fun n ↦ ⟨.red n, rfl⟩)

/-- The free-plus-pair strategy on `tokenGame`. -/
def tokenStrat3 : Strategy tokenGame where
  es := tokenStrat3ES
  proj := tokenStrat3Proj
  isStrategy := isStrategyMap_tokenStrat3Proj

/-- Weak map `α • tokenStrat3 → tokenStrat3` acting by `α` on `red` and `bluePair` indices,
fixing `blueFree`, and responding positively with `strat3PosLift α⁻¹`. -/
def tokenStrat3Map (α : Equiv.Perm ℕ) :
    WeakStrategyMap (negActStrategy α tokenStrat3) tokenStrat3 where
  toHom :=
    let f : Strat3Event ≃ Strat3Event :=
      { toFun := fun
          | .red n => .red (α n) | .blueFree => .blueFree | .bluePair n b => .bluePair (α n) b
        invFun := fun
          | .red n => .red (α⁻¹ n) | .blueFree => .blueFree | .bluePair n b => .bluePair (α⁻¹ n) b
        left_inv := fun e ↦ by cases e <;> simp
        right_inv := fun e ↦ by cases e <;> simp }
    EventStructure.Hom.ofOrderConflictEquiv f (fun e ↦ by cases e <;> rfl)
      (fun {e₁ e₂} ↦ by
        change strat3LE (f e₁) (f e₂) ↔ strat3LE e₁ e₂
        cases e₁ <;> cases e₂ <;> simp [f, strat3LE])
      (fun {_ _} ↦ Iff.rfl)
  posIndex := fun _ ↦ strat3PosLift α⁻¹
  comm _ e _ := by
    cases e with
    | red n => rfl
    | blueFree => rfl
    | bluePair n b =>
      change ((.pos, strat3PosLift α⁻¹ (2 * α n + cond b 2 1)) : Polarity × ℕ) =
        (.pos, 2 * n + cond b 2 1)
      rw [strat3PosLift_cond]
      simp

@[simp] theorem tokenStrat3Map_red (α : Equiv.Perm ℕ) (n : ℕ) :
    tokenStrat3Map α (.red n) = .red (α n) := rfl
@[simp] theorem tokenStrat3Map_blueFree (α : Equiv.Perm ℕ) :
    tokenStrat3Map α .blueFree = .blueFree := rfl
@[simp] theorem tokenStrat3Map_bluePair (α : Equiv.Perm ℕ) (n : ℕ) (b : Bool) :
    tokenStrat3Map α (.bluePair n b) = .bluePair (α n) b := rfl
@[simp] theorem tokenStrat3Map_posIndex (α : Equiv.Perm ℕ) (x : Config tokenStrat3ES) :
    (tokenStrat3Map α).posIndex x = strat3PosLift α⁻¹ := rfl

/-- Uniformity structure on `tokenStrat3` via `tokenStrat3Map`. -/
def tokenStrat3Unif : Uniformity tokenStrat3 where
  map := tokenStrat3Map
  unit x := by
    let x' : Config tokenStrat3ES := x
    change (strat3PosLift (1 : Equiv.Perm ℕ)⁻¹, (tokenStrat3Map 1).toHom.mapConfig x') = (1, x')
    refine Prod.ext (by simp) (Config.ext (Set.ext fun e ↦ ?_))
    exact ⟨fun ⟨t, ht, h⟩ ↦ by rw [← h]; cases t <;> exact ht,
      fun he ↦ ⟨e, he, by cases e <;> rfl⟩⟩
  assoc α' α x := by
    let α₁ : Equiv.Perm ℕ := α'; let α₀ : Equiv.Perm ℕ := α
    let x' : Config tokenStrat3ES := x
    change (strat3PosLift (α₁ * α₀)⁻¹, (tokenStrat3Map (α₁ * α₀)).toHom.mapConfig x') =
      let r := GroupDistLaw.trivial (Equiv.Perm ℕ) (Equiv.Perm ℕ) (α₁, strat3PosLift α₀⁻¹)
      (r.1 * strat3PosLift r.2⁻¹,
        (tokenStrat3Map r.2).toHom.mapConfig ((tokenStrat3Map α₀).toHom.mapConfig x'))
    rw [GroupDistLaw.trivial_apply]; dsimp only; rw [mul_inv_rev, map_mul]
    refine Prod.ext rfl (Config.ext (Set.ext fun e ↦ ⟨?_, ?_⟩))
    · rintro ⟨t, ht, heq⟩; exact ⟨(tokenStrat3Map α₀).toHom t, ⟨t, ht, rfl⟩,
        by rw [← heq]; cases t <;> rfl⟩
    · rintro ⟨u, ⟨t, ht, hu⟩, heq⟩; exact ⟨t, ht, by rw [← hu] at heq; rw [← heq]; cases t <;> rfl⟩

/-- The free-plus-pair strategy packaged as a `UniformStrategy tokenGame`. -/
def tokenStrat3Uniform : UniformStrategy tokenGame := ⟨tokenStrat3, tokenStrat3Unif⟩

theorem tokenStrat3Uniform_toStrategy : tokenStrat3Uniform.toStrategy = tokenStrat3 := rfl
@[simp] theorem tokenStrat3Uniform_phiMap_red (α : Equiv.Perm ℕ) (n : ℕ) :
    tokenStrat3Uniform.phiMap α (.red n) = .red (α n) := rfl
@[simp] theorem tokenStrat3Uniform_phiMap_blueFree (α : Equiv.Perm ℕ) :
    tokenStrat3Uniform.phiMap α .blueFree = .blueFree := rfl
@[simp] theorem tokenStrat3Uniform_phiMap_bluePair (α : Equiv.Perm ℕ) (n : ℕ) (b : Bool) :
    tokenStrat3Uniform.phiMap α (.bluePair n b) = .bluePair (α n) b := rfl
@[simp] theorem tokenStrat3Uniform_phiMap_posIndex (α : Equiv.Perm ℕ)
    (x : Config tokenStrat3Uniform.es) :
    (tokenStrat3Uniform.phiMap α).posIndex x = strat3PosLift α⁻¹ := rfl

/-! ## Non-uniform strategy 4: Blue play triggered by Red token 2 -/

/-- Events of the token-2-triggered strategy: Red tokens `red n` and one Blue token `blue2`. -/
inductive Strat4Event : Type
  | red (n : ℕ)
  | blue2
  deriving DecidableEq, Repr

/-- Causal partial order relation on `Strat4Event` (`red 2 ≤ blue2` plus reflexivity). -/
def strat4LE : Strat4Event → Strat4Event → Prop
  | .red n₁, .red n₂ => n₁ = n₂
  | .red n, .blue2 => n = 2
  | .blue2, .blue2 => True
  | .blue2, .red _ => False

/-- Strict causal relation on `Strat4Event` (`red 2 < blue2`). -/
def strat4LT : Strat4Event → Strat4Event → Prop
  | .red n, .blue2 => n = 2
  | _, _ => False

/-- Event structure for the token-2-triggered strategy with `red 2 < blue2` and empty conflict. -/
def tokenStrat4ES : EventStructure.{0} where
  Event := Strat4Event
  partialOrder :=
    { le := strat4LE, lt := strat4LT,
      le_refl := fun e ↦ by cases e <;> simp [strat4LE],
      le_trans := fun e₁ e₂ e₃ h₁ h₂ ↦ by
        cases e₁ <;> cases e₂ <;> cases e₃ <;> simp_all [strat4LE],
      lt_iff_le_not_ge := fun e₁ e₂ ↦ by
        cases e₁ <;> cases e₂ <;> simp [strat4LE, strat4LT, eq_comm],
      le_antisymm := fun e₁ e₂ h₁ h₂ ↦ by cases e₁ <;> cases e₂ <;> simp_all [strat4LE] }
  finite_causes a := by
    cases a with
    | red n =>
      refine (Set.finite_singleton (.red n)).subset fun b hb ↦ ?_
      change strat4LE b (.red n) at hb; cases b <;> simp_all [strat4LE]
    | blue2 =>
      refine ((Set.finite_singleton .blue2).insert (.red 2)).subset fun b hb ↦ ?_
      change strat4LE b .blue2 at hb; cases b <;> simp_all [strat4LE]
  pol | .red _ => .neg | .blue2 => .pos
  conflict _ _ := False
  conflict_irrefl _ h := h
  conflict_symm h := h
  conflict_hereditary _ h := h

/-- Causality `red 2 ≤ blue2` in `tokenStrat4ES`. -/
theorem tokenStrat4_red2_le_blue2 : @LE.le tokenStrat4ES.Event _ (.red 2) .blue2 := rfl

/-- Strict causality `red 2 < blue2` in `tokenStrat4ES`. -/
theorem tokenStrat4_red2_lt_blue2 : @LT.lt tokenStrat4ES.Event _ (.red 2) .blue2 := rfl

/-- Underlying projection function `Strat4Event → Polarity × ℕ`. -/
def tokenStrat4ProjFun : Strat4Event → Polarity × ℕ
  | .red n => (.neg, n)
  | .blue2 => (.pos, 2)

/-- `tokenStrat4ProjFun` is globally injective. -/
theorem tokenStrat4ProjFun_injective : Function.Injective tokenStrat4ProjFun := by
  rintro (n₁ | ⟨⟩) (n₂ | ⟨⟩) h <;> simp only [tokenStrat4ProjFun, Prod.mk.injEq] at h
  · exact congrArg Strat4Event.red h.2
  · cases h.1
  · cases h.1
  · rfl

/-- Projection map from `tokenStrat4ES` into `tokenES`. -/
def tokenStrat4Proj : EventStructure.Hom tokenStrat4ES tokenES where
  toFun := tokenStrat4ProjFun
  map_pol e := by cases e <;> rfl
  map_config x := isConfig_tokenES_iff.mpr (x.finite.image _)
  injOn_config _ := tokenStrat4ProjFun_injective.injOn

@[simp] theorem tokenStrat4Proj_red (n : ℕ) : tokenStrat4Proj (.red n) = (.neg, n) := rfl
@[simp] theorem tokenStrat4Proj_blue2 : tokenStrat4Proj .blue2 = (.pos, 2) := rfl

/-- `tokenStrat4Proj` is a strategy map. -/
theorem isStrategyMap_tokenStrat4Proj : IsStrategyMap tokenStrat4Proj :=
  isStrategyMap_tokenProj_of tokenStrat4Proj tokenStrat4ProjFun_injective (fun _ _ h ↦ h)
    (fun {a b} hlt ↦ by cases a <;> cases b <;> first | exact False.elim hlt | exact ⟨rfl, rfl⟩)
    (fun n ↦ ⟨.red n, rfl⟩)

/-- The token-2-triggered non-uniform strategy on `tokenGame`. -/
def tokenStrat4 : Strategy tokenGame where
  es := tokenStrat4ES
  proj := tokenStrat4Proj
  isStrategy := isStrategyMap_tokenStrat4Proj

/-- Swapping Red tokens `0` and `2` yields no weak map `(Equiv.swap 0 2) • tokenStrat4 →
tokenStrat4`. -/
theorem tokenStrat4_not_weakMap_swap02 :
    IsEmpty (WeakStrategyMap (negActStrategy (Equiv.swap 0 2) tokenStrat4) tokenStrat4) := by
  refine ⟨fun f ↦ ?_⟩
  let x : Config tokenStrat4ES := tokenStrat4ES.downClosure .blue2
  have hblue_x : (Strat4Event.blue2 : tokenStrat4ES.Event) ∈ x.1 :=
    EventStructure.mem_downClosure_iff.mpr le_rfl
  have hred2_x : (Strat4Event.red 2 : tokenStrat4ES.Event) ∈ x.1 :=
    EventStructure.mem_downClosure_iff.mpr tokenStrat4_red2_le_blue2
  have hpol_blue : tokenStrat4ES.pol (f .blue2) = .pos := f.toHom.map_pol .blue2
  have hf_blue : f .blue2 = .blue2 := by
    cases hfb : f .blue2 with
    | red m => rw [hfb] at hpol_blue; cases hpol_blue
    | blue2 => rfl
  have hblue_y : (Strat4Event.blue2 : tokenStrat4ES.Event) ∈ (f.toHom.mapConfig x).1 :=
    hf_blue ▸ ⟨.blue2, hblue_x, rfl⟩
  have hred2_y : (Strat4Event.red 2 : tokenStrat4ES.Event) ∈ (f.toHom.mapConfig x).1 :=
    (f.toHom.mapConfig x).downClosed hblue_y tokenStrat4_red2_le_blue2
  rcases hred2_y with ⟨e, hex, heq⟩
  have he_red2 : e = .red 2 := by
    cases e with
    | red n => have hle : n = 2 := EventStructure.mem_downClosure_iff.mp hex; subst hle; rfl
    | blue2 => rw [hf_blue] at heq; cases heq
  subst he_red2
  have hcomm := f.comm x (.red 2) hred2_x
  change tokenGame.posAct (f.posIndex x) (tokenStrat4Proj (f (.red 2))) =
    tokenGame.negAct (Equiv.swap 0 2) (tokenStrat4Proj (.red 2)) at hcomm
  rw [show f (.red 2) = .red 2 from heq] at hcomm
  have h02 : (2 : ℕ) = Equiv.swap 0 2 2 := congrArg (fun p : tokenES.Event ↦ p.2) hcomm
  simp at h02

/-- `tokenStrat4` admits no uniformity structure. -/
theorem tokenStrat4_not_uniform : IsEmpty (Uniformity tokenStrat4) :=
  ⟨fun φ ↦ tokenStrat4_not_weakMap_swap02.false (φ.map (Equiv.swap 0 2))⟩

/-! ## Non-uniform strategy 5: `n` Blue tokens after Red token `n` -/

/-- Events of the index-counting strategy: Red tokens `red n` and `n` Blue response tokens
`blue n k` (`k : Fin n`) for each `n : ℕ`. -/
inductive Strat5Event : Type
  | red (n : ℕ)
  | blue (n : ℕ) (k : Fin n)
  deriving DecidableEq, Repr

/-- Causal partial order relation on `Strat5Event` (`red n ≤ blue n k` plus reflexivity). -/
def strat5LE (e₁ e₂ : Strat5Event) : Prop :=
  e₁ = e₂ ∨ ∃ (n : ℕ) (k : Fin n), e₁ = .red n ∧ e₂ = .blue n k

/-- Strict causal relation on `Strat5Event` (`red n < blue n k`). -/
def strat5LT (e₁ e₂ : Strat5Event) : Prop :=
  ∃ (n : ℕ) (k : Fin n), e₁ = .red n ∧ e₂ = .blue n k

/-- Event structure for the index-counting strategy with `red n < blue n k` and empty conflict. -/
def tokenStrat5ES : EventStructure.{0} where
  Event := Strat5Event
  partialOrder :=
    { le := strat5LE
      lt := strat5LT
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun _ _ _ h₁ h₂ ↦ by
        rcases h₁ with rfl | ⟨n, k, rfl, rfl⟩
        · exact h₂
        · rcases h₂ with rfl | ⟨m, j, hm, _⟩
          · exact Or.inr ⟨n, k, rfl, rfl⟩
          · cases hm
      lt_iff_le_not_ge := fun a b ↦ by
        constructor
        · rintro ⟨n, k, rfl, rfl⟩
          refine ⟨Or.inr ⟨n, k, rfl, rfl⟩, ?_⟩
          rintro (h | ⟨m, j, hm, _⟩)
          · cases h
          · cases hm
        · rintro ⟨h | ⟨n, k, rfl, rfl⟩, hnge⟩
          · exact False.elim (hnge (h ▸ Or.inl rfl))
          · exact ⟨n, k, rfl, rfl⟩
      le_antisymm := fun a b h₁ h₂ ↦ by
        rcases h₁ with rfl | ⟨n, k, rfl, rfl⟩
        · rfl
        · rcases h₂ with h | ⟨m, j, hm, _⟩
          · exact h.symm
          · cases hm }
  finite_causes a := by
    cases a with
    | red n =>
      refine (Set.finite_singleton (.red n)).subset fun b hb ↦ ?_
      change strat5LE b (.red n) at hb
      rcases hb with rfl | ⟨_, _, _, ⟨⟩⟩
      rfl
    | blue n k =>
      refine ((Set.finite_singleton (.blue n k)).insert (.red n)).subset fun b hb ↦ ?_
      change strat5LE b (.blue n k) at hb
      rcases hb with rfl | ⟨m, j, rfl, hm⟩
      · simp
      · cases hm; simp
  pol | .red _ => .neg | .blue _ _ => .pos
  conflict _ _ := False
  conflict_irrefl _ h := h
  conflict_symm h := h
  conflict_hereditary _ h := h

/-- Causality `red n ≤ blue n k` in `tokenStrat5ES`. -/
theorem tokenStrat5_red_le_blue (n : ℕ) (k : Fin n) :
    @LE.le tokenStrat5ES.Event _ (.red n) (.blue n k) := Or.inr ⟨n, k, rfl, rfl⟩

/-- Strict causality `red n < blue n k` in `tokenStrat5ES`. -/
theorem tokenStrat5_red_lt_blue (n : ℕ) (k : Fin n) :
    @LT.lt tokenStrat5ES.Event _ (.red n) (.blue n k) := ⟨n, k, rfl, rfl⟩

/-- Underlying projection function `Strat5Event → Polarity × ℕ`. -/
def tokenStrat5ProjFun : Strat5Event → Polarity × ℕ
  | .red n => (.neg, n)
  | .blue n k => (.pos, n * (n + 1) / 2 + k.1 + 2)

private lemma two_mul_tri_div_two (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    rw [hmul]; omega

private lemma tri_add_fin_lt_succ {n₁ n₂ : ℕ} (k₁ : Fin n₁) (k₂ : Fin n₂) (hn : n₁ < n₂) :
    n₁ * (n₁ + 1) / 2 + k₁.1 + 2 < n₂ * (n₂ + 1) / 2 + k₂.1 + 2 := by
  have h1 := two_mul_tri_div_two n₁; have h2 := two_mul_tri_div_two n₂
  have hsucc : (n₁ + 1) * (n₁ + 2) ≤ n₂ * (n₂ + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hlin : n₁ * (n₁ + 1) + 2 * k₁.1 < (n₁ + 1) * (n₁ + 2) := by
    have hk := k₁.2; have hmul : (n₁ + 1) * (n₁ + 2) = n₁ * (n₁ + 1) + 2 * (n₁ + 1) := by ring
    omega
  omega

/-- `tokenStrat5ProjFun` is globally injective. -/
theorem tokenStrat5ProjFun_injective : Function.Injective tokenStrat5ProjFun := by
  intro e₁ e₂ h
  cases e₁ <;> cases e₂ <;> simp only [tokenStrat5ProjFun, Prod.mk.injEq] at h
  · exact congrArg Strat5Event.red h.2
  · cases h.1
  · cases h.1
  · rename_i n₁ k₁ n₂ k₂
    have hn : n₁ = n₂ := by
      rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
      · exact False.elim ((tri_add_fin_lt_succ k₁ k₂ hlt).ne h.2)
      · rfl
      · exact False.elim ((tri_add_fin_lt_succ k₂ k₁ hgt).ne h.2.symm)
    subst hn; exact congrArg (Strat5Event.blue n₁) (Fin.ext (by omega))

/-- Projection map from `tokenStrat5ES` into `tokenES`. -/
def tokenStrat5Proj : EventStructure.Hom tokenStrat5ES tokenES where
  toFun := tokenStrat5ProjFun
  map_pol e := by cases e <;> rfl
  map_config x := isConfig_tokenES_iff.mpr (x.finite.image _)
  injOn_config _ := tokenStrat5ProjFun_injective.injOn

@[simp] theorem tokenStrat5Proj_red (n : ℕ) : tokenStrat5Proj (.red n) = (.neg, n) := rfl
@[simp] theorem tokenStrat5Proj_blue (n : ℕ) (k : Fin n) :
    tokenStrat5Proj (.blue n k) = (.pos, n * (n + 1) / 2 + k.1 + 2) := rfl

/-- `tokenStrat5Proj` is a strategy map. -/
theorem isStrategyMap_tokenStrat5Proj : IsStrategyMap tokenStrat5Proj :=
  isStrategyMap_tokenProj_of tokenStrat5Proj tokenStrat5ProjFun_injective (fun _ _ h ↦ h)
    (fun {a b} hlt ↦ by rcases hlt with ⟨n, k, rfl, rfl⟩; exact ⟨rfl, rfl⟩)
    (fun n ↦ ⟨.red n, rfl⟩)

/-- The index-counting non-uniform strategy on `tokenGame`. -/
def tokenStrat5 : Strategy tokenGame where
  es := tokenStrat5ES
  proj := tokenStrat5Proj
  isStrategy := isStrategyMap_tokenStrat5Proj

/-- Swapping Red tokens `1` and `2` yields no weak map `(Equiv.swap 1 2) • tokenStrat5 →
tokenStrat5`. -/
theorem tokenStrat5_not_weakMap_swap12 :
    IsEmpty (WeakStrategyMap (negActStrategy (Equiv.swap 1 2) tokenStrat5) tokenStrat5) := by
  refine ⟨fun f ↦ ?_⟩
  let z2Set : Set tokenStrat5ES.Event := {.red 2, .blue 2 0, .blue 2 1}
  have hz2_fin : z2Set.Finite :=
    ((Set.finite_singleton (Strat5Event.blue 2 1)).insert (.blue 2 0)).insert (.red 2)
  have hz2_dc : IsDownClosed tokenStrat5ES z2Set := by
    rintro e₁ e₂ he₁ (rfl | ⟨n, k, rfl, rfl⟩)
    · exact he₁
    · rcases he₁ with hred | hb0 | hb1
      · cases hred
      · cases hb0; exact Or.inl rfl
      · cases hb1; exact Or.inl rfl
  let z2 : Config tokenStrat5ES := ⟨z2Set, hz2_fin, hz2_dc, fun _ _ _ _ hc ↦ hc⟩
  have hred2_z2 : (Strat5Event.red 2 : tokenStrat5ES.Event) ∈ z2.1 := Or.inl rfl
  have hb0_z2 : (Strat5Event.blue 2 0 : tokenStrat5ES.Event) ∈ z2.1 := Or.inr (Or.inl rfl)
  have hb1_z2 : (Strat5Event.blue 2 1 : tokenStrat5ES.Event) ∈ z2.1 := Or.inr (Or.inr rfl)
  have hcomm := f.comm z2 (.red 2) hred2_z2
  have hpol_red : tokenStrat5ES.pol (f (.red 2)) = .neg := f.toHom.map_pol (.red 2)
  have hf_red2 : f (.red 2) = .red 1 := by
    cases hfr : f (.red 2) with
    | red m =>
      change tokenGame.posAct (f.posIndex z2) (tokenStrat5Proj (f (.red 2))) =
        tokenGame.negAct (Equiv.swap 1 2) (tokenStrat5Proj (.red 2)) at hcomm
      rw [hfr] at hcomm
      have hcomm' : ((.neg, m) : Polarity × ℕ) = (.neg, Equiv.swap 1 2 2) := hcomm
      have hm : m = 1 := by
        simpa [Equiv.swap_apply_right] using congrArg Prod.snd hcomm'
      rw [hm]
    | blue m k => rw [hfr] at hpol_red; cases hpol_red
  have blue_image_index : ∀ b : Strat5Event, b ∈ z2.1 → tokenStrat5ES.pol b = .pos →
      ∃ k : Fin 1, f b = .blue 1 k := by
    intro b hbz hpolb
    have hpol_fb : tokenStrat5ES.pol (f b) = .pos := (f.toHom.map_pol b).trans hpolb
    cases hfb : f b with
    | red m => rw [hfb] at hpol_fb; cases hpol_fb
    | blue n k =>
      have hfb_y : (Strat5Event.blue n k : tokenStrat5ES.Event) ∈ (f.toHom.mapConfig z2).1 :=
        hfb ▸ ⟨b, hbz, rfl⟩
      have hredn_y : (Strat5Event.red n : tokenStrat5ES.Event) ∈ (f.toHom.mapConfig z2).1 :=
        (f.toHom.mapConfig z2).downClosed hfb_y (tokenStrat5_red_le_blue n k)
      rcases hredn_y with ⟨e, hez, heq⟩
      have he_red : e = .red 2 := by
        rcases hez with rfl | rfl | rfl
        · rfl
        · have hp : tokenStrat5ES.pol (f (.blue 2 0)) = .pos := f.toHom.map_pol (.blue 2 0)
          rw [heq] at hp; cases hp
        · have hp : tokenStrat5ES.pol (f (.blue 2 1)) = .pos := f.toHom.map_pol (.blue 2 1)
          rw [heq] at hp; cases hp
      rw [he_red, hf_red2] at heq; cases heq; exact ⟨k, rfl⟩
  obtain ⟨k0, hfk0⟩ := blue_image_index (.blue 2 0) hb0_z2 rfl
  obtain ⟨k1, hfk1⟩ := blue_image_index (.blue 2 1) hb1_z2 rfl
  have hk_eq : k0 = k1 := Subsingleton.elim k0 k1
  have hfb_eq : f (.blue 2 0) = f (.blue 2 1) := hfk0.trans (hk_eq ▸ hfk1.symm)
  have hb_eq : (Strat5Event.blue 2 0 : tokenStrat5ES.Event) = .blue 2 1 :=
    f.toHom.injOn_config z2 hb0_z2 hb1_z2 hfb_eq
  cases hb_eq

/-- `tokenStrat5` admits no uniformity structure. -/
theorem tokenStrat5_not_uniform : IsEmpty (Uniformity tokenStrat5) :=
  ⟨fun φ ↦ tokenStrat5_not_weakMap_swap12.false (φ.map (Equiv.swap 1 2))⟩

end Papers.arxiv_2212_07976
