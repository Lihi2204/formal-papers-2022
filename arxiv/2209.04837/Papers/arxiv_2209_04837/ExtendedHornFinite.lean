module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiguang Feng, Xishun Zhao, "The Complexity
   and Expressive Power of Second-Order Extended Logic", arXiv:2209.04837,
   https://arxiv.org/abs/2209.04837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04837.ExtendedHornPi11
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Equivalence `SO-EHORN^r ≡ Π¹₁` and `Π²₁` Collapse on Finite Structures

This module formalizes **Theorem 4** and **Corollary 8** of Section 5 of Feng and Zhao
(`arXiv:2209.04837`, `revisedhorn.tex:1265-1322`) on finite structures (**Corollary 7**, `co-NP`
capture, is proved in `ExtendedHornCoNP.lean`):

* **Theorem 4 (`thm4_soEhornR_equiv_pi11_finite`)**: `SO-EHORN^r ≡ Π¹₁` on all finite
  structures.
* **Corollary 8 (`cor8_soEhornR_collapses_pi21_finite`)**: `SO-EHORN^r` collapses to
  `Π²₁-EHORN^r` on all finite structures.
-/

public section

namespace Papers.arxiv_2209_04837

open FirstOrder Language Structure Cslib.Logic.FO

universe u v w

/-! ### Part 1: Winning Strategies and the Horn Intersection Lemma for `evalPrefix` -/

section StrategyInter

/-- A winning `∃`-strategy for a second-order quantifier prefix `q` of arities `ar`. -/
private inductive Strategy (M : Type w) :
    {n : ℕ} → (Fin n → SOQuantifier) → (Fin n → ℕ) → Type w where
  | nil (q : Fin 0 → SOQuantifier) (ar : Fin 0 → ℕ) : Strategy M q ar
  | ex {n : ℕ} {q : Fin (n + 1) → SOQuantifier} {ar : Fin (n + 1) → ℕ}
      (hq : q 0 = .ex) (A : Set (Fin (ar 0) → M))
      (rest : Strategy M (fun i => q i.succ) (fun i => ar i.succ)) : Strategy M q ar
  | all {n : ℕ} {q : Fin (n + 1) → SOQuantifier} {ar : Fin (n + 1) → ℕ}
      (hq : q 0 = .all)
      (f : Set (Fin (ar 0) → M) → Strategy M (fun i => q i.succ) (fun i => ar i.succ)) :
      Strategy M q ar

private def Strategy.getEx {M : Type w} {n : ℕ} {q : Fin (n + 1) → SOQuantifier}
    {ar : Fin (n + 1) → ℕ} (hq : q 0 = .ex) :
    Strategy M q ar → Set (Fin (ar 0) → M) × Strategy M (fun i => q i.succ) (fun i => ar i.succ)
  | .ex _ A rest => (A, rest)
  | .all h _ => absurd (hq.symm.trans h) (by decide)

private def Strategy.getAll {M : Type w} {n : ℕ} {q : Fin (n + 1) → SOQuantifier}
    {ar : Fin (n + 1) → ℕ} (hq : q 0 = .all) :
    Strategy M q ar → Set (Fin (ar 0) → M) → Strategy M (fun i => q i.succ) (fun i => ar i.succ)
  | .all _ f => f
  | .ex h _ _ => absurd (hq.symm.trans h) (by decide)

/-- The relation interpretations consistent with strategy `σ`. -/
private def Strategy.Play {M : Type w} :
    {n : ℕ} → {q : Fin n → SOQuantifier} → {ar : Fin n → ℕ} →
    Strategy M q ar → RelInterp ar M → Prop
  | 0, _, _, _, _ => True
  | _ + 1, _, _, .ex _ A rest, R => R 0 = A ∧ rest.Play (fun i => R i.succ)
  | _ + 1, _, _, .all _ f, R => (f (R 0)).Play (fun i => R i.succ)

/-- Pointwise intersection of a base strategy `σ₀` and a family of strategies `σf` along all
existential coordinates. -/
private def Strategy.interPair {M : Type w} {ι : Type*} :
    {n : ℕ} → {q : Fin n → SOQuantifier} → {ar : Fin n → ℕ} →
    Strategy M q ar → (ι → Strategy M q ar) → Strategy M q ar
  | 0, q, ar, _, _ => .nil q ar
  | _ + 1, _, _, .ex hq A₀ rest₀, σf =>
    .ex hq (A₀ ∩ ⋂ i, ((σf i).getEx hq).1)
      (Strategy.interPair rest₀ (fun i => ((σf i).getEx hq).2))
  | _ + 1, _, _, .all hq f₀, σf =>
    .all hq (fun A => Strategy.interPair (f₀ A) (fun i => (σf i).getAll hq A))

private theorem strategy_ex_exists {M : Type w} :
    {n : ℕ} → {q : Fin n → SOQuantifier} → {ar : Fin n → ℕ} →
    {P : RelInterp ar M → Prop} →
    evalPrefix q ar P ↔ ∃ σ : Strategy M q ar, ∀ R, σ.Play R → P R
  | 0, q, ar, P => by
    rw [evalPrefix_zero]
    simp only [Strategy.Play]
    constructor
    · intro h
      refine ⟨.nil q ar, fun R _ => ?_⟩
      have hEq : (fun i : Fin 0 => i.elim0) = R := funext fun i => i.elim0
      rwa [← hEq]
    · rintro ⟨_, h⟩
      exact h _ trivial
  | _ + 1, q, ar, P => by
    rw [evalPrefix_succ]
    cases h0 : q 0 with
    | ex =>
      dsimp only
      constructor
      · rintro ⟨R₀, hR₀⟩
        obtain ⟨σ', hσ'⟩ := (strategy_ex_exists (q := fun i => q i.succ)
          (ar := fun i => ar i.succ)).1 hR₀
        refine ⟨.ex h0 R₀ σ', fun R hPlay => ?_⟩
        rcases hPlay with ⟨hR0, hRest⟩
        have hEqR : Fin.cons R₀ (fun i => R i.succ) = R := by
          funext i; exact Fin.cases hR0.symm (fun _ => rfl) i
        rw [← hEqR]
        exact hσ' (fun i => R i.succ) hRest
      · rintro ⟨σ, hσ⟩
        cases σ with
        | ex hq A rest =>
          refine ⟨A, (strategy_ex_exists (q := fun i => q i.succ)
            (ar := fun i => ar i.succ)).2 ⟨rest, fun Rs hPlay => hσ (Fin.cons A Rs) ⟨rfl, hPlay⟩⟩⟩
        | all hq _ => exact absurd (h0.symm.trans hq) (by decide)
    | all =>
      dsimp only
      constructor
      · intro hAll
        choose σ' hσ' using fun A =>
          (strategy_ex_exists (q := fun i => q i.succ)
            (ar := fun i => ar i.succ)).1 (hAll A)
        refine ⟨.all h0 σ', fun R hPlay => ?_⟩
        have hEqR : Fin.cons (R 0) (fun i => R i.succ) = R := by
          funext i; exact Fin.cases rfl (fun _ => rfl) i
        rw [← hEqR]
        exact hσ' (R 0) (fun i => R i.succ) hPlay
      · rintro ⟨σ, hσ⟩ A
        cases σ with
        | all hq f =>
          exact (strategy_ex_exists (q := fun i => q i.succ)
            (ar := fun i => ar i.succ)).2 ⟨f A, fun Rs hPlay => hσ (Fin.cons A Rs) hPlay⟩
        | ex hq _ _ => exact absurd (h0.symm.trans hq) (by decide)

private lemma play_getEx {M : Type w} {n : ℕ} {q : Fin (n + 1) → SOQuantifier}
    {ar : Fin (n + 1) → ℕ} (hq : q 0 = .ex) (σ : Strategy M q ar)
    (Rs : RelInterp (fun i : Fin n => ar i.succ) M) :
    σ.Play (Fin.cons (σ.getEx hq).1 Rs) ↔ (σ.getEx hq).2.Play Rs := by
  cases σ with
  | ex _ A rest => exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  | all h _ => exact absurd (hq.symm.trans h) (by decide)

private lemma play_getAll {M : Type w} {n : ℕ} {q : Fin (n + 1) → SOQuantifier}
    {ar : Fin (n + 1) → ℕ} (hq : q 0 = .all) (σ : Strategy M q ar) (A : Set (Fin (ar 0) → M))
    (Rs : RelInterp (fun i : Fin n => ar i.succ) M) :
    σ.Play (Fin.cons A Rs) ↔ (σ.getAll hq A).Play Rs := by
  cases σ with
  | all _ f => rfl
  | ex h _ _ => exact absurd (hq.symm.trans h) (by decide)

private theorem strategy_interPair_play {M : Type w} {ι : Type*} :
    {n : ℕ} → {q : Fin n → SOQuantifier} → {ar : Fin n → ℕ} →
    (σ₀ : Strategy M q ar) → (σf : ι → Strategy M q ar) →
    (R : RelInterp ar M) → (σ₀.interPair σf).Play R →
    ∃ (R₀ : RelInterp ar M) (Rf : ι → RelInterp ar M),
      σ₀.Play R₀ ∧ (∀ i, (σf i).Play (Rf i)) ∧
      (∀ k, q k = .all → R₀ k = R k ∧ ∀ i, Rf i k = R k) ∧
      (∀ k, q k = .ex → R k = R₀ k ∩ ⋂ i, Rf i k)
  | 0, _, _, σ₀, σf, R, _ => by
    cases σ₀
    exact ⟨R, fun _ => R, trivial, fun i => by cases σf i; trivial,
      fun k => k.elim0, fun k => k.elim0⟩
  | _ + 1, _, _, .ex hq A₀ rest₀, σf, R, hPlay => by
    rcases hPlay with ⟨hR0, hRest⟩
    obtain ⟨R₀', Rf', hP₀, hPf, hAll, hEx⟩ :=
      strategy_interPair_play rest₀ (fun i => ((σf i).getEx hq).2) (fun i => R i.succ) hRest
    refine ⟨Fin.cons A₀ R₀', fun i => Fin.cons ((σf i).getEx hq).1 (Rf' i),
      ⟨rfl, hP₀⟩, fun i => (play_getEx hq (σf i) _).2 (hPf i), ?_, ?_⟩
    · intro k hk
      refine Fin.cases (fun h => by rw [hq] at h; cases h) (fun l h => hAll l h) k hk
    · intro k hk
      refine Fin.cases (fun _ => hR0) (fun l h => hEx l h) k hk
  | _ + 1, _, _, .all hq f₀, σf, R, hPlay => by
    obtain ⟨R₀', Rf', hP₀, hPf, hAll, hEx⟩ :=
      strategy_interPair_play (f₀ (R 0)) (fun i => (σf i).getAll hq (R 0))
        (fun i => R i.succ) hPlay
    refine ⟨Fin.cons (R 0) R₀', fun i => Fin.cons (R 0) (Rf' i),
      hP₀, fun i => (play_getAll hq (σf i) (R 0) _).2 (hPf i), ?_, ?_⟩
    · intro k hk
      refine Fin.cases (fun _ => ⟨rfl, fun _ => rfl⟩) (fun l h => hAll l h) k hk
    · intro k hk
      refine Fin.cases (fun h => by rw [hq] at h; cases h) (fun l h => hEx l h) k hk

/-- **Horn intersection lemma for second-order prefixes**: if `B` is closed under intersections on
`.ex` coordinates (for fixed `.all` coordinates) and each `D i` is antitone on `.ex` coordinates,
then `evalPrefix q ar B` together with `∀ i, evalPrefix q ar (B ∧ D i)` implies
`evalPrefix q ar (B ∧ ∀ i, D i)`. -/
theorem evalPrefix_horn_inter {M : Type w} {ι : Type*} {n : ℕ}
    (q : Fin n → SOQuantifier) (ar : Fin n → ℕ)
    (B : RelInterp ar M → Prop) (D : ι → RelInterp ar M → Prop)
    (hB_inter : ∀ (R R₀ : RelInterp ar M) (Rf : ι → RelInterp ar M),
      (∀ k, q k = .all → R₀ k = R k ∧ ∀ i, Rf i k = R k) →
      (∀ k, q k = .ex → R k = R₀ k ∩ ⋂ i, Rf i k) →
      B R₀ → (∀ i, B (Rf i)) → B R)
    (hD_anti : ∀ i (R₁ R₂ : RelInterp ar M),
      (∀ k, q k = .all → R₁ k = R₂ k) →
      (∀ k, q k = .ex → R₁ k ⊆ R₂ k) →
      D i R₂ → D i R₁)
    (hB : evalPrefix q ar B)
    (hBD : ∀ i, evalPrefix q ar (fun R => B R ∧ D i R)) :
    evalPrefix q ar (fun R => B R ∧ ∀ i, D i R) := by
  obtain ⟨σ₀, hσ₀⟩ := strategy_ex_exists.1 hB
  choose σf hσf using fun i => strategy_ex_exists.1 (hBD i)
  refine strategy_ex_exists.2 ⟨σ₀.interPair σf, fun R hPlay => ?_⟩
  obtain ⟨R₀, Rf, hP₀, hPf, hAll, hEx⟩ := strategy_interPair_play σ₀ σf R hPlay
  have hBR : B R :=
    hB_inter R R₀ Rf hAll hEx (hσ₀ R₀ hP₀) (fun i => (hσf i (Rf i) (hPf i)).1)
  refine ⟨hBR, fun i => hD_anti i R (Rf i) (fun k hk => (hAll k hk).2 i |>.symm)
    (fun k hk => ?_) (hσf i (Rf i) (hPf i)).2⟩
  rw [hEx k hk]
  exact Set.inter_subset_right.trans (Set.iInter_subset _ i)

end StrategyInter

/-! ### Part 2: 3-Block Extended Vocabularies, Strict Positivity, and Predicate Substitution -/

section Sigma11Pos

/-- Cast a predicate along an arity equality `a = b`. -/
@[expose]
def castPred {M : Type w} {a b : ℕ} (h : a = b) (S : Set (Fin a → M)) :
    Set (Fin b → M) :=
  {x | x ∘ Fin.cast h ∈ S}

lemma mem_castPred {M : Type w} {a b : ℕ} (h : a = b) (S : Set (Fin a → M)) (x : Fin b → M) :
    x ∈ castPred h S ↔ x ∘ Fin.cast h ∈ S := Iff.rfl

lemma castPred_relInterp {V : Type} {ar : V → ℕ} {M : Type w}
    (R : RelInterp ar M) {a b : V} (h : a = b) {c : ℕ} (hb : ar b = c) :
    castPred hb (R b) = castPred ((congrArg ar h).trans hb) (R a) := by
  subst h; rfl

/-- Arity map combining universal (`U`), monotone existential (`M`), and existential witness (`E`)
second-order relation variables. -/
@[expose]
def appAr3 {nU nM nE : ℕ} (arU : Fin nU → ℕ) (arM : Fin nM → ℕ) (arE : Fin nE → ℕ) :
    Fin (nU + nM + nE) → ℕ :=
  fun i =>
    if hU : i.val < nU then arU ⟨i.val, hU⟩
    else if hM : i.val < nU + nM then arM ⟨i.val - nU, by omega⟩
    else arE ⟨i.val - (nU + nM), by omega⟩

/-- Index of the `j`-th universal parameter symbol in `appAr3`. -/
@[expose]
def idxU (nU nM nE : ℕ) (j : Fin nU) : Fin (nU + nM + nE) := ⟨j.val, by omega⟩
/-- Index of the `j`-th monotone parameter symbol in `appAr3`. -/
@[expose]
def idxM (nU nM nE : ℕ) (j : Fin nM) : Fin (nU + nM + nE) := ⟨nU + j.val, by omega⟩
/-- Index of the `j`-th existential witness symbol in `appAr3`. -/
@[expose]
def idxE (nU nM nE : ℕ) (j : Fin nE) : Fin (nU + nM + nE) := ⟨nU + nM + j.val, by omega⟩

theorem idxU_val (nU nM nE : ℕ) (j : Fin nU) : (idxU nU nM nE j).val = j.val := rfl
theorem idxM_val (nU nM nE : ℕ) (j : Fin nM) : (idxM nU nM nE j).val = nU + j.val := rfl
theorem idxE_val (nU nM nE : ℕ) (j : Fin nE) : (idxE nU nM nE j).val = nU + nM + j.val := rfl

theorem appAr3_idxU {nU nM nE : ℕ} (arU : Fin nU → ℕ) (arM : Fin nM → ℕ)
    (arE : Fin nE → ℕ) (j : Fin nU) :
    appAr3 arU arM arE (idxU nU nM nE j) = arU j := by
  simp only [appAr3, idxU, j.isLt, ↓reduceDIte]

theorem appAr3_idxM {nU nM nE : ℕ} (arU : Fin nU → ℕ) (arM : Fin nM → ℕ)
    (arE : Fin nE → ℕ) (j : Fin nM) :
    appAr3 arU arM arE (idxM nU nM nE j) = arM j := by
  dsimp only [appAr3, idxM]
  split_ifs with hU hM
  · omega
  · congr 1; ext; simp
  · omega

theorem appAr3_idxE {nU nM nE : ℕ} (arU : Fin nU → ℕ) (arM : Fin nM → ℕ)
    (arE : Fin nE → ℕ) (j : Fin nE) :
    appAr3 arU arM arE (idxE nU nM nE j) = arE j := by
  dsimp only [appAr3, idxE]
  split_ifs with hU hM
  · omega
  · omega
  · congr 1; ext; simp

/-- Combined relation interpretation `(U, S, E)` over `appAr3 arU arM arE`. -/
@[expose]
def appInterp3 {nU nM nE : ℕ} {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arE : Fin nE → ℕ}
    {M : Type w} (U : RelInterp arU M) (S : RelInterp arM M) (E : RelInterp arE M) :
    RelInterp (appAr3 arU arM arE) M :=
  fun i =>
    if hU : i.val < nU then castPred (by simp [appAr3, hU]) (U ⟨i.val, hU⟩)
    else if hM : i.val < nU + nM then
      castPred (by simp [appAr3, hU, hM]) (S ⟨i.val - nU, by omega⟩)
    else castPred (by simp [appAr3, hU, hM]) (E ⟨i.val - (nU + nM), by omega⟩)

theorem mem_appInterp3_idxU {nU nM nE : ℕ} {arU : Fin nU → ℕ} {arM : Fin nM → ℕ}
    {arE : Fin nE → ℕ} {M : Type w} (U : RelInterp arU M) (S : RelInterp arM M)
    (E : RelInterp arE M) (j : Fin nU) (xs : Fin (appAr3 arU arM arE (idxU nU nM nE j)) → M) :
    xs ∈ appInterp3 U S E (idxU nU nM nE j) ↔
      xs ∘ Fin.cast (appAr3_idxU arU arM arE j).symm ∈ U j := by
  have hU : (idxU nU nM nE j).val < nU := j.isLt
  simp only [appInterp3, hU, ↓reduceDIte, castPred]
  rfl

theorem mem_appInterp3_idxM {nU nM nE : ℕ} {arU : Fin nU → ℕ} {arM : Fin nM → ℕ}
    {arE : Fin nE → ℕ} {M : Type w} (U : RelInterp arU M) (S : RelInterp arM M)
    (E : RelInterp arE M) (j : Fin nM) (xs : Fin (appAr3 arU arM arE (idxM nU nM nE j)) → M) :
    xs ∈ appInterp3 U S E (idxM nU nM nE j) ↔
      xs ∘ Fin.cast (appAr3_idxM arU arM arE j).symm ∈ S j := by
  have hU : ¬ (idxM nU nM nE j).val < nU := by dsimp [idxM]; omega
  have hM : (idxM nU nM nE j).val < nU + nM := by dsimp [idxM]; omega
  simp only [appInterp3, hU, hM, ↓reduceDIte]
  rw [castPred_relInterp S (by ext; simp [idxM] :
    j = ⟨(idxM nU nM nE j).val - nU, by dsimp [idxM]; omega⟩) _]
  rfl

theorem mem_appInterp3_idxE {nU nM nE : ℕ} {arU : Fin nU → ℕ} {arM : Fin nM → ℕ}
    {arE : Fin nE → ℕ} {M : Type w} (U : RelInterp arU M) (S : RelInterp arM M)
    (E : RelInterp arE M) (j : Fin nE) (xs : Fin (appAr3 arU arM arE (idxE nU nM nE j)) → M) :
    xs ∈ appInterp3 U S E (idxE nU nM nE j) ↔
      xs ∘ Fin.cast (appAr3_idxE arU arM arE j).symm ∈ E j := by
  have hU : ¬ (idxE nU nM nE j).val < nU := by dsimp [idxE]; omega
  have hM : ¬ (idxE nU nM nE j).val < nU + nM := by dsimp [idxE]; omega
  simp only [appInterp3, hU, hM, ↓reduceDIte]
  rw [castPred_relInterp E (by ext; simp [idxE] :
    j = ⟨(idxE nU nM nE j).val - (nU + nM), by dsimp [idxE]; omega⟩) _]
  rfl

/-- Indices corresponding to the middle (`M`) block in `appAr3`. -/
@[expose]
def posMid (nU nM nE : ℕ) (i : Fin (nU + nM + nE)) : Prop :=
  nU ≤ i.val ∧ i.val < nU + nM

theorem posMid_idxU {nU nM nE : ℕ} (j : Fin nU) : ¬ posMid nU nM nE (idxU nU nM nE j) := by
  intro ⟨h, _⟩; exact absurd h (Nat.not_le.mpr j.isLt)

theorem posMid_idxM {nU nM nE : ℕ} (j : Fin nM) : posMid nU nM nE (idxM nU nM nE j) :=
  ⟨Nat.le_add_right nU j.val, by dsimp [idxM]; omega⟩

theorem posMid_idxE {nU nM nE : ℕ} (j : Fin nE) : ¬ posMid nU nM nE (idxE nU nM nE j) := by
  intro ⟨_, h⟩; dsimp [idxE] at h; omega

/-- Strict positivity predicate for relation symbols in `P` within `(addRels L ar).BoundedFormula`.
`pol = true` checks positive occurrences; `pol = false` checks negative occurrences. -/
@[expose]
def IsPosBF {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} (P : Fin n → Prop) :
    {α : Type} → {k : ℕ} → (addRels L ar).BoundedFormula α k → Bool → Prop
  | _, _, .falsum, _ => True
  | _, _, .equal _ _, _ => True
  | _, _, .rel r _, pol =>
    match r with
    | .inl _ => True
    | .inr ⟨⟨i, _⟩⟩ => P i → pol = true
  | _, _, .imp φ ψ, pol => IsPosBF P φ (!pol) ∧ IsPosBF P ψ pol
  | _, _, .all φ, pol => IsPosBF P φ pol

theorem isPosBF_falsum {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} (P : Fin n → Prop)
    {α : Type} {k : ℕ} (pol : Bool) :
    IsPosBF (L := L) (ar := ar) P (⊥ : (addRels L ar).BoundedFormula α k) pol ↔ True := by
  change IsPosBF P .falsum pol ↔ True
  simp [IsPosBF]

theorem isPosBF_equal {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} (P : Fin n → Prop)
    {α : Type} {k : ℕ} (t₁ t₂ : (addRels L ar).Term (α ⊕ Fin k)) (pol : Bool) :
    IsPosBF P (.equal t₁ t₂) pol ↔ True := by simp [IsPosBF]

theorem isPosBF_rel_inl {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} (P : Fin n → Prop)
    {α : Type} {k l : ℕ} (r : L.Relations l)
    (ts : Fin l → (addRels L ar).Term (α ⊕ Fin k)) (pol : Bool) :
    IsPosBF P (.rel (.inl r) ts) pol ↔ True := by simp [IsPosBF]

theorem isPosBF_rel_inr {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} (P : Fin n → Prop)
    {α : Type} {k l : ℕ} (i : Fin n) (hi : ar i = l)
    (ts : Fin l → (addRels L ar).Term (α ⊕ Fin k)) (pol : Bool) :
    IsPosBF P (.rel (.inr ⟨⟨i, hi⟩⟩) ts) pol ↔ (P i → pol = true) := by simp [IsPosBF]

theorem isPosBF_imp {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} (P : Fin n → Prop)
    {α : Type} {k : ℕ} (φ ψ : (addRels L ar).BoundedFormula α k) (pol : Bool) :
    IsPosBF P (φ.imp ψ) pol ↔ IsPosBF P φ (!pol) ∧ IsPosBF P ψ pol := by simp [IsPosBF]

theorem isPosBF_all {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} (P : Fin n → Prop)
    {α : Type} {k : ℕ} (φ : (addRels L ar).BoundedFormula α (k + 1)) (pol : Bool) :
    IsPosBF P (.all φ) pol ↔ IsPosBF P φ pol := by simp [IsPosBF]

theorem isPosBF_not {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} (P : Fin n → Prop)
    {α : Type} {k : ℕ} (φ : (addRels L ar).BoundedFormula α k) (pol : Bool) :
    IsPosBF P (∼ φ) pol ↔ IsPosBF P φ (!pol) := by
  change IsPosBF P (φ.imp .falsum) pol ↔ _
  simp [IsPosBF]

theorem isPosBF_inf {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} (P : Fin n → Prop)
    {α : Type} {k : ℕ} (φ ψ : (addRels L ar).BoundedFormula α k) (pol : Bool) :
    IsPosBF P (φ ⊓ ψ) pol ↔ IsPosBF P φ pol ∧ IsPosBF P ψ pol := by
  change IsPosBF P (∼ (φ.imp (∼ ψ))) pol ↔ _
  rw [isPosBF_not, IsPosBF, isPosBF_not, Bool.not_not]

theorem isPosBF_sup {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} (P : Fin n → Prop)
    {α : Type} {k : ℕ} (φ ψ : (addRels L ar).BoundedFormula α k) (pol : Bool) :
    IsPosBF P (φ ⊔ ψ) pol ↔ IsPosBF P φ pol ∧ IsPosBF P ψ pol := by
  change IsPosBF P ((∼ φ).imp ψ) pol ↔ _
  rw [IsPosBF, isPosBF_not, Bool.not_not]

theorem isPosBF_ex {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} (P : Fin n → Prop)
    {α : Type} {k : ℕ} (φ : (addRels L ar).BoundedFormula α (k + 1)) (pol : Bool) :
    IsPosBF P (∃' φ) pol ↔ IsPosBF P φ pol := by
  change IsPosBF P (∼ (∀' (∼ φ))) pol ↔ _
  rw [isPosBF_not, IsPosBF, isPosBF_not, Bool.not_not]

theorem isPosBF_relabel {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} (P : Fin n → Prop)
    {α β : Type} {m : ℕ} (g : α → β ⊕ Fin m) :
    {k : ℕ} → (φ : (addRels L ar).BoundedFormula α k) → (pol : Bool) →
    IsPosBF P (φ.relabel g) pol ↔ IsPosBF P φ pol
  | _, .falsum, _ => by simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, IsPosBF]
  | _, .equal _ _, _ => by simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, IsPosBF]
  | _, .rel (.inl r₀) _, _ => by
    change IsPosBF P (.rel (.inl r₀) _) _ ↔ _
    simp only [IsPosBF]
  | _, .rel (.inr ⟨⟨i, hi⟩⟩) _, _ => by
    change IsPosBF P (.rel (.inr ⟨⟨i, hi⟩⟩) _) _ ↔ _
    simp only [IsPosBF]
  | _, .imp φ ψ, pol => by
    rw [BoundedFormula.relabel_imp]
    simp only [IsPosBF]
    exact and_congr (isPosBF_relabel P g φ (!pol)) (isPosBF_relabel P g ψ pol)
  | _, .all φ, pol => by
    rw [BoundedFormula.relabel_all]
    simp only [IsPosBF]
    exact isPosBF_relabel P g φ pol

private lemma addRels_term_realize {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} {M : Type w}
    [inst : L.Structure M] (R₁ R₂ : RelInterp ar M) {α : Type} (v : α → M)
    (t : (addRels L ar).Term α) :
    @Term.realize (addRels L ar) M (addRelsStruct M R₁) α v t =
      @Term.realize (addRels L ar) M (addRelsStruct M R₂) α v t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    simp only [Term.realize]
    congr 1; funext i; exact ih i

private theorem isPosBF_mono {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} (P : Fin n → Prop)
    {M : Type w} [L.Structure M] {R₁ R₂ : RelInterp ar M}
    (hSub : ∀ i, P i → R₁ i ⊆ R₂ i) (hEq : ∀ i, ¬ P i → R₁ i = R₂ i) :
    {α : Type} → {k : ℕ} → (φ : (addRels L ar).BoundedFormula α k) → (pol : Bool) →
    IsPosBF P φ pol → ∀ (v : α → M) (xs : Fin k → M),
      if pol then
        (@BoundedFormula.Realize _ M (addRelsStruct M R₁) _ k φ v xs →
          @BoundedFormula.Realize _ M (addRelsStruct M R₂) _ k φ v xs)
      else
        (@BoundedFormula.Realize _ M (addRelsStruct M R₂) _ k φ v xs →
          @BoundedFormula.Realize _ M (addRelsStruct M R₁) _ k φ v xs)
  | _, _, .falsum, pol, _, _, _ => by cases pol <;> exact id
  | _, _, .equal t₁ t₂, pol, _, v, xs => by
    let _ : (addRels L ar).Structure M := @addRelsStruct L n ar M _ R₁
    let _ : (addRels L ar).Structure M := @addRelsStruct L n ar M _ R₂
    have heq1 := addRels_term_realize R₁ R₂ (Sum.elim v xs) t₁
    have heq2 := addRels_term_realize R₁ R₂ (Sum.elim v xs) t₂
    cases pol <;> simp only [BoundedFormula.Realize, ↓reduceIte, Bool.false_eq_true]
    · intro h; rwa [heq1, heq2]
    · intro h; rwa [← heq1, ← heq2]
  | _, _, .rel r args, pol, hPos, v, xs => by
    cases r with
    | inl r₀ =>
      have heqArgs : (fun i => @Term.realize _ M (addRelsStruct M R₁) _ (Sum.elim v xs) (args i)) =
          (fun i => @Term.realize _ M (addRelsStruct M R₂) _ (Sum.elim v xs) (args i)) := by
        funext i; exact addRels_term_realize R₁ R₂ (Sum.elim v xs) (args i)
      cases pol <;> simp only [BoundedFormula.Realize, heqArgs, ↓reduceIte,
        Bool.false_eq_true] <;> exact id
    | inr r' =>
      obtain ⟨⟨i, hi⟩⟩ := r'
      simp only [IsPosBF] at hPos
      have heqAll : (fun j => @Term.realize _ M (addRelsStruct M R₁) _ (Sum.elim v xs) (args j)) =
          (fun j => @Term.realize _ M (addRelsStruct M R₂) _ (Sum.elim v xs) (args j)) := by
        funext j; exact addRels_term_realize R₁ R₂ (Sum.elim v xs) (args j)
      have heqArgs : (fun j => @Term.realize _ M (addRelsStruct M R₁) _ (Sum.elim v xs)
          (args (Fin.cast hi j))) =
          (fun j => @Term.realize _ M (addRelsStruct M R₂) _ (Sum.elim v xs)
          (args (Fin.cast hi j))) := by
        funext j; exact addRels_term_realize R₁ R₂ (Sum.elim v xs) (args (Fin.cast hi j))
      by_cases hPi : P i
      · have hT : pol = true := hPos hPi
        subst hT
        simp only [BoundedFormula.Realize, ↓reduceIte, relMap_addRelsStruct_inr]
        intro h
        rw [← heqAll]
        exact hSub i hPi h
      · have hEqI := hEq i hPi
        cases pol
        · change
            ((fun j => @Term.realize _ M (addRelsStruct M R₂) _ (Sum.elim v xs)
              (args (Fin.cast hi j))) ∈ R₂ i) →
            ((fun j => @Term.realize _ M (addRelsStruct M R₁) _ (Sum.elim v xs)
              (args (Fin.cast hi j))) ∈ R₁ i)
          rw [heqArgs, hEqI]; exact id
        · change
            ((fun j => @Term.realize _ M (addRelsStruct M R₁) _ (Sum.elim v xs)
              (args (Fin.cast hi j))) ∈ R₁ i) →
            ((fun j => @Term.realize _ M (addRelsStruct M R₂) _ (Sum.elim v xs)
              (args (Fin.cast hi j))) ∈ R₂ i)
          rw [heqArgs, hEqI]; exact id
  | _, _, .imp φ ψ, pol, hP, v, xs => by
    obtain ⟨hP1, hP2⟩ := by simpa only [IsPosBF] using hP
    have ih1 := isPosBF_mono P hSub hEq φ (!pol) hP1 v xs
    have ih2 := isPosBF_mono P hSub hEq ψ pol hP2 v xs
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at ih1 ih2 ⊢
      intro hImp h1; exact ih2 (hImp (ih1 h1))
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at ih1 ih2 ⊢
      intro hImp h2; exact ih2 (hImp (ih1 h2))
  | _, _, .all φ, pol, hPos, v, xs => by
    have hPos' : IsPosBF P φ pol := by rw [IsPosBF] at hPos; exact hPos
    have ih := fun y => isPosBF_mono P hSub hEq φ pol hPos' v (Fin.snoc xs y)
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢
      intro hAll y; exact ih y (hAll y)
    · simp only [↓reduceIte] at ih ⊢
      intro hAll y; exact ih y (hAll y)

theorem isPosBF_mono_true {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} (P : Fin n → Prop)
    {M : Type w} [L.Structure M] {R₁ R₂ : RelInterp ar M}
    (hSub : ∀ i, P i → R₁ i ⊆ R₂ i) (hEq : ∀ i, ¬ P i → R₁ i = R₂ i)
    {α : Type} {k : ℕ} (φ : (addRels L ar).BoundedFormula α k) (hPos : IsPosBF P φ true)
    (v : α → M) (xs : Fin k → M) :
    @BoundedFormula.Realize _ M (addRelsStruct M R₁) _ k φ v xs →
      @BoundedFormula.Realize _ M (addRelsStruct M R₂) _ k φ v xs :=
  isPosBF_mono P hSub hEq φ true hPos v xs

/-- Transfer a term between `addRels L ar₁` and `addRels L ar₂` (identical function symbols). -/
@[expose]
def castAddRelsTerm {L : Language.{u, v}} {n₁ n₂ : ℕ} {ar₁ : Fin n₁ → ℕ} {ar₂ : Fin n₂ → ℕ}
    {α : Type} : (addRels L ar₁).Term α → (addRels L ar₂).Term α
  | .var a => .var a
  | .func f ts => .func f (fun i => castAddRelsTerm (ts i))

lemma castAddRelsTerm_realize {L : Language.{u, v}} {n₁ n₂ : ℕ}
    {ar₁ : Fin n₁ → ℕ} {ar₂ : Fin n₂ → ℕ} {M : Type w} [L.Structure M]
    (R₁ : RelInterp ar₁ M) (R₂ : RelInterp ar₂ M) {α : Type} (v : α → M)
    (t : (addRels L ar₁).Term α) :
    @Term.realize (addRels L ar₂) M (addRelsStruct M R₂) α v (castAddRelsTerm t) =
      @Term.realize (addRels L ar₁) M (addRelsStruct M R₁) α v t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    simp only [castAddRelsTerm, Term.realize]
    congr 1; funext i; exact ih i

/-- Polymorphic second-order relation substitution on `(addRels L ar₁).BoundedFormula`. -/
@[expose]
def substBF {L : Language.{u, v}} {α : Type} {n₁ n₂ : ℕ} {ar₁ : Fin n₁ → ℕ}
    {ar₂ : Fin n₂ → ℕ}
    (sub : ∀ {k : ℕ} (i : Fin n₁),
      (Fin (ar₁ i) → (addRels L ar₂).Term (α ⊕ Fin k)) →
      (addRels L ar₂).BoundedFormula α k) :
    {k : ℕ} → (addRels L ar₁).BoundedFormula α k → (addRels L ar₂).BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (castAddRelsTerm t₁) (castAddRelsTerm t₂)
  | _, .rel (.inl r) args => .rel (.inl r) (fun j => castAddRelsTerm (args j))
  | _, .rel (.inr ⟨⟨i, hi⟩⟩) args => sub i (fun j => castAddRelsTerm (args (Fin.cast hi j)))
  | _, .imp φ ψ => (substBF sub φ).imp (substBF sub ψ)
  | _, .all φ => (substBF sub φ).all

theorem substBF_realize {L : Language.{u, v}} {α : Type} {n₁ n₂ : ℕ} {ar₁ : Fin n₁ → ℕ}
    {ar₂ : Fin n₂ → ℕ} {M : Type w} [L.Structure M] (R₁ : RelInterp ar₁ M) (R₂ : RelInterp ar₂ M)
    (v : α → M)
    (sub : ∀ {k : ℕ} (i : Fin n₁),
      (Fin (ar₁ i) → (addRels L ar₂).Term (α ⊕ Fin k)) →
      (addRels L ar₂).BoundedFormula α k)
    (hSub : ∀ {k : ℕ} (xs : Fin k → M) (i : Fin n₁)
      (ts : Fin (ar₁ i) → (addRels L ar₂).Term (α ⊕ Fin k)),
      @BoundedFormula.Realize _ M (addRelsStruct M R₂) _ k (sub i ts) v xs ↔
        (fun j => @Term.realize _ M (addRelsStruct M R₂) _ (Sum.elim v xs) (ts j)) ∈ R₁ i) :
    {k : ℕ} → (φ : (addRels L ar₁).BoundedFormula α k) → (xs : Fin k → M) →
      @BoundedFormula.Realize _ M (addRelsStruct M R₂) _ k (substBF sub φ) v xs ↔
        @BoundedFormula.Realize _ M (addRelsStruct M R₁) _ k φ v xs
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
    let _ : (addRels L ar₁).Structure M := @addRelsStruct L n₁ ar₁ M _ R₁
    let _ : (addRels L ar₂).Structure M := @addRelsStruct L n₂ ar₂ M _ R₂
    simp only [substBF, BoundedFormula.Realize, castAddRelsTerm_realize R₁ R₂]
  | _, .rel (.inl r) args, xs => by
    simp only [substBF, BoundedFormula.Realize, relMap_addRelsStruct_inl]
    have hArgs : (fun i => @Term.realize (addRels L ar₂) M (addRelsStruct M R₂) _
        (Sum.elim v xs) (castAddRelsTerm (args i))) =
        (fun i => @Term.realize (addRels L ar₁) M (addRelsStruct M R₁) _
        (Sum.elim v xs) (args i)) := by
      funext i; exact castAddRelsTerm_realize R₁ R₂ _ (args i)
    exact iff_of_eq (congrArg (Structure.RelMap r) hArgs)
  | _, .rel (.inr ⟨⟨i, hi⟩⟩) args, xs => by
    rw [substBF, hSub xs i]
    simp only [BoundedFormula.Realize]
    refine iff_of_eq (congrArg (· ∈ R₁ i) ?_)
    funext j
    dsimp only [Function.comp_apply]
    exact castAddRelsTerm_realize R₁ R₂ _ (args (Fin.cast hi j))
  | _, .imp φ ψ, xs => by
    simp only [substBF, BoundedFormula.Realize]
    exact imp_congr (substBF_realize R₁ R₂ v sub hSub φ xs)
      (substBF_realize R₁ R₂ v sub hSub ψ xs)
  | _, .all φ, xs => by
    simp only [substBF, BoundedFormula.Realize]
    exact forall_congr' fun y => substBF_realize R₁ R₂ v sub hSub φ (Fin.snoc xs y)

theorem isPosBF_substBF {L : Language.{u, v}} {α : Type} {n₁ n₂ : ℕ}
    {ar₁ : Fin n₁ → ℕ} {ar₂ : Fin n₂ → ℕ} (P₁ : Fin n₁ → Prop) (P₂ : Fin n₂ → Prop)
    (sub : ∀ {k : ℕ} (i : Fin n₁),
      (Fin (ar₁ i) → (addRels L ar₂).Term (α ⊕ Fin k)) →
      (addRels L ar₂).BoundedFormula α k)
    (hPos : ∀ {k : ℕ} (i : Fin n₁) (ts : Fin (ar₁ i) → (addRels L ar₂).Term (α ⊕ Fin k))
      (pol : Bool), (P₁ i → pol = true) → IsPosBF P₂ (sub i ts) pol) :
    {k : ℕ} → (φ : (addRels L ar₁).BoundedFormula α k) → (pol : Bool) →
      IsPosBF P₁ φ pol → IsPosBF P₂ (substBF sub φ) pol
  | _, .falsum, _, _ => by rw [substBF, IsPosBF]; trivial
  | _, .equal _ _, _, _ => by rw [substBF, IsPosBF]; trivial
  | _, .rel (.inl _) _, _, _ => by rw [substBF, IsPosBF]; trivial
  | _, .rel (.inr ⟨⟨i, _⟩⟩) _, pol, h => by
    simp only [substBF]
    exact hPos i _ pol (by simpa [IsPosBF] using h)
  | _, .imp φ ψ, pol, h => by
    simp only [IsPosBF] at h
    simp only [substBF, IsPosBF]
    exact ⟨isPosBF_substBF P₁ P₂ sub hPos φ (!pol) h.1,
      isPosBF_substBF P₁ P₂ sub hPos ψ pol h.2⟩
  | _, .all φ, pol, h => by
    simp only [IsPosBF] at h
    simp only [substBF, IsPosBF]
    exact isPosBF_substBF P₁ P₂ sub hPos φ pol h

/-- Universal quantifier block on `BoundedFormula`. -/
@[expose]
def bfAlls {L : Language.{u, v}} {α : Type} :
    {k : ℕ} → (n : ℕ) → L.BoundedFormula α (k + n) → L.BoundedFormula α k
  | _, 0, φ => φ
  | _, _ + 1, φ => bfAlls _ φ.all

/-- Existential quantifier block on `BoundedFormula`. -/
@[expose]
def bfExs {L : Language.{u, v}} {α : Type} :
    {k : ℕ} → (n : ℕ) → L.BoundedFormula α (k + n) → L.BoundedFormula α k
  | _, 0, φ => φ
  | _, _ + 1, φ => bfExs _ (∃' φ)

/-- Finite conjunction on `BoundedFormula`. -/
@[expose]
def bfBigConj {L : Language.{u, v}} {α : Type} {k : ℕ} :
    List (L.BoundedFormula α k) → L.BoundedFormula α k
  | [] => ⊤
  | φ :: fs => φ ⊓ bfBigConj fs

/-- Finite disjunction on `BoundedFormula`. -/
@[expose]
def bfBigDisj {L : Language.{u, v}} {α : Type} {k : ℕ} :
    List (L.BoundedFormula α k) → L.BoundedFormula α k
  | [] => ⊥
  | φ :: fs => φ ⊔ bfBigDisj fs

private lemma fin_append_snoc_apply {M : Type*} {k n : ℕ}
    (xs : Fin k → M) (ys : Fin n → M) (y : M) (i : Fin (k + (n + 1))) :
    Fin.append xs (Fin.snoc ys y) i = Fin.snoc (α := fun _ => M) (Fin.append xs ys) y i := by
  cases i using Fin.addCases with
  | left a =>
    rw [Fin.append_left,
      show (Fin.castAdd (n + 1) a) = (Fin.castAdd n a).castSucc from by ext; simp,
      Fin.snoc_castSucc (α := fun _ => M), Fin.append_left]
  | right b =>
    rw [Fin.append_right]
    cases b using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last,
        show Fin.natAdd k (Fin.last n) = Fin.last (k + n) from by ext; simp,
        Fin.snoc_last]
    | cast b' =>
      rw [Fin.snoc_castSucc (α := fun _ => M),
        show Fin.natAdd k b'.castSucc = (Fin.natAdd k b').castSucc from by ext; simp,
        Fin.snoc_castSucc (α := fun _ => M), Fin.append_right]

private lemma fin_append_init_snoc_apply {M : Type*} {k n : ℕ}
    (xs : Fin k → M) (ys : Fin (n + 1) → M) (i : Fin (k + (n + 1))) :
    Fin.snoc (α := fun _ => M) (Fin.append xs (Fin.init ys)) (ys (Fin.last n)) i =
      Fin.append xs ys i := by
  cases i using Fin.addCases with
  | left a =>
    rw [Fin.append_left,
      show (Fin.castAdd (n + 1) a) = (Fin.castAdd n a).castSucc from by ext; simp,
      Fin.snoc_castSucc (α := fun _ => M), Fin.append_left]
  | right b =>
    rw [Fin.append_right]
    cases b using Fin.lastCases with
    | last =>
      rw [show Fin.natAdd k (Fin.last n) = Fin.last (k + n) from by ext; simp,
        Fin.snoc_last]
    | cast b' =>
      rw [show Fin.natAdd k b'.castSucc = (Fin.natAdd k b').castSucc from by ext; simp,
        Fin.snoc_castSucc (α := fun _ => M), Fin.append_right]
      rfl

theorem bfAlls_realize {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type}
    (v : α → M) : {k n : ℕ} → (φ : L.BoundedFormula α (k + n)) → (xs : Fin k → M) →
    (bfAlls n φ).Realize v xs ↔ ∀ ys : Fin n → M, φ.Realize v (Fin.append xs ys)
  | k, 0, φ, xs => by
    dsimp only [bfAlls]
    have h0 : ∀ ys : Fin 0 → M, Fin.append xs ys = xs := fun ys => funext fun i => by
      rw [show i = Fin.castAdd 0 i from by ext; rfl, Fin.append_left]
      exact congrArg xs (by ext; simp)
    refine ⟨fun h ys => by rwa [h0 ys], fun h => by have := h Fin.elim0; rwa [h0 _] at this⟩
  | _, _ + 1, φ, xs => by
    rw [bfAlls, bfAlls_realize v φ.all xs]
    constructor
    · intro h ys
      have h' := (BoundedFormula.realize_all.mp (h (Fin.init ys))) (ys (Fin.last _))
      convert h' using 1
      exact (funext (fin_append_init_snoc_apply xs ys)).symm
    · intro h ys y
      have hz := h (Fin.snoc ys y)
      convert hz using 1
      exact (funext (fin_append_snoc_apply xs ys y)).symm

theorem bfExs_realize {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type}
    (v : α → M) : {k n : ℕ} → (φ : L.BoundedFormula α (k + n)) → (xs : Fin k → M) →
    (bfExs n φ).Realize v xs ↔ ∃ ys : Fin n → M, φ.Realize v (Fin.append xs ys)
  | k, 0, φ, xs => by
    dsimp only [bfExs]
    have h0 : ∀ ys : Fin 0 → M, Fin.append xs ys = xs := fun ys => funext fun i => by
      rw [show i = Fin.castAdd 0 i from by ext; rfl, Fin.append_left]
      exact congrArg xs (by ext; simp)
    refine ⟨fun h => ⟨Fin.elim0, by rwa [h0 _]⟩, fun ⟨ys, h⟩ => by rwa [h0 ys] at h⟩
  | _, _ + 1, φ, xs => by
    rw [bfExs, bfExs_realize v (∃' φ) xs]
    constructor
    · rintro ⟨ys, hys⟩
      obtain ⟨z, hz⟩ := BoundedFormula.realize_ex.mp hys
      refine ⟨Fin.snoc ys z, ?_⟩
      convert hz using 1
      exact funext (fin_append_snoc_apply xs ys z)
    · rintro ⟨ys, hys⟩
      refine ⟨Fin.init ys, BoundedFormula.realize_ex.mpr ⟨ys (Fin.last _), ?_⟩⟩
      convert hys using 1
      exact funext (fin_append_init_snoc_apply xs ys)

theorem bfBigConj_realize {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type}
    {k : ℕ} (v : α → M) (xs : Fin k → M) (fs : List (L.BoundedFormula α k)) :
    (bfBigConj fs).Realize v xs ↔ ∀ φ ∈ fs, φ.Realize v xs := by
  induction fs with
  | nil => simp [bfBigConj]
  | cons φ fs ih => simp [bfBigConj, ih]

theorem bfBigDisj_realize {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type}
    {k : ℕ} (v : α → M) (xs : Fin k → M) (fs : List (L.BoundedFormula α k)) :
    (bfBigDisj fs).Realize v xs ↔ ∃ φ ∈ fs, φ.Realize v xs := by
  induction fs with
  | nil => simp [bfBigDisj]
  | cons φ fs ih => simp [bfBigDisj, ih]

theorem isPosBF_bfAlls {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} (P : Fin n → Prop)
    {α : Type} : {k m : ℕ} → (φ : (addRels L ar).BoundedFormula α (k + m)) → (pol : Bool) →
    IsPosBF P φ pol → IsPosBF P (bfAlls m φ) pol
  | _, 0, _, _, h => h
  | _, _ + 1, φ, pol, h => by
    rw [bfAlls]
    exact isPosBF_bfAlls P φ.all pol (by rw [IsPosBF]; exact h)

theorem isPosBF_bfExs {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} (P : Fin n → Prop)
    {α : Type} : {k m : ℕ} → (φ : (addRels L ar).BoundedFormula α (k + m)) → (pol : Bool) →
    IsPosBF P φ pol → IsPosBF P (bfExs m φ) pol
  | _, 0, _, _, h => h
  | _, _ + 1, φ, pol, h => isPosBF_bfExs P (∃' φ) pol ((isPosBF_ex P φ pol).2 h)

theorem isPosBF_bfBigConj {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ}
    (P : Fin n → Prop) {α : Type} {k : ℕ} (fs : List ((addRels L ar).BoundedFormula α k))
    (pol : Bool) (h : ∀ φ ∈ fs, IsPosBF P φ pol) :
    IsPosBF P (bfBigConj fs) pol := by
  induction fs with
  | nil =>
    change IsPosBF P (∼ (⊥ : (addRels L ar).BoundedFormula α k)) pol
    rw [isPosBF_not, show (⊥ : (addRels L ar).BoundedFormula α k) = .falsum from rfl, IsPosBF]
    trivial
  | cons φ fs ih =>
    rw [bfBigConj, isPosBF_inf]
    exact ⟨h φ (List.mem_cons_self ..), ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩

theorem isPosBF_bfBigDisj {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ}
    (P : Fin n → Prop) {α : Type} {k : ℕ} (fs : List ((addRels L ar).BoundedFormula α k))
    (pol : Bool) (h : ∀ φ ∈ fs, IsPosBF P φ pol) :
    IsPosBF P (bfBigDisj fs) pol := by
  induction fs with
  | nil =>
    rw [bfBigDisj, show (⊥ : (addRels L ar).BoundedFormula α k) = .falsum from rfl, IsPosBF]
    trivial
  | cons φ fs ih =>
    rw [bfBigDisj, isPosBF_sup]
    exact ⟨h φ (List.mem_cons_self ..), ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩

/-- A `Σ¹₁` formula `∃ E, φ` over `L` with universal parameters `arU`, positive monotone
parameters `arM`, and existential witnesses `arEx`. -/
structure Sigma11PosFormula (L : Language.{u, v}) (free : ℕ) {nU nM : ℕ}
    (arU : Fin nU → ℕ) (arM : Fin nM → ℕ) : Type (max u v) where
  /-- Number of existential second-order witness relations. -/
  numEx : ℕ
  /-- Arities of the existential second-order witness relations. -/
  arEx : Fin numEx → ℕ
  /-- First-order matrix over `L` extended by `U`, `M`, and `E`. -/
  matrix : (addRels L (appAr3 arU arM arEx)).Formula (Fin free)
  /-- Proof that every occurrence of the monotone block `M` is positive. -/
  posInM : IsPosBF (posMid nU nM numEx) matrix true

namespace Sigma11PosFormula

/-- Semantics of a positive `Σ¹₁` formula under parameter interpretations `U` and `S`. -/
@[expose]
def Realize {L : Language.{u, v}} {free nU nM : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ}
    {M : Type w} [L.Structure M]
    (Ψ : Sigma11PosFormula L free arU arM) (U : RelInterp arU M) (S : RelInterp arM M)
    (a : Fin free → M) : Prop :=
  ∃ E : RelInterp Ψ.arEx M,
    @Formula.Realize _ M (addRelsStruct M (appInterp3 U S E)) _ Ψ.matrix a

theorem realize_def {L : Language.{u, v}} {free nU nM : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ}
    {M : Type w} [L.Structure M]
    (Ψ : Sigma11PosFormula L free arU arM) (U : RelInterp arU M) (S : RelInterp arM M)
    (a : Fin free → M) :
    Ψ.Realize U S a ↔ ∃ E : RelInterp Ψ.arEx M,
      @Formula.Realize _ M (addRelsStruct M (appInterp3 U S E)) _ Ψ.matrix a :=
  Iff.rfl

theorem mono_S {L : Language.{u, v}} {free nU nM : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ}
    {M : Type w} [L.Structure M]
    (Ψ : Sigma11PosFormula L free arU arM) (U : RelInterp arU M)
    {S₁ S₂ : RelInterp arM M} (hS : S₁ ≤ S₂) (a : Fin free → M) :
    Ψ.Realize U S₁ a → Ψ.Realize U S₂ a := by
  rintro ⟨E, hE⟩
  refine ⟨E, isPosBF_mono_true (posMid nU nM Ψ.numEx) (fun i hi x hx => ?_)
    (fun i hi => ?_) Ψ.matrix Ψ.posInM a Fin.elim0 hE⟩
  · rcases hi with ⟨hi1, hi2⟩
    have hU : ¬ i.val < nU := by omega
    dsimp only [appInterp3] at hx ⊢
    simp only [hU, hi2, ↓reduceDIte] at hx ⊢
    exact hS ⟨i.val - nU, by omega⟩ hx
  · by_cases hU : i.val < nU
    · simp [appInterp3, hU]
    · have hM : ¬ i.val < nU + nM := fun h => hi ⟨Nat.le_of_not_lt hU, h⟩
      simp [appInterp3, hU, hM]

end Sigma11PosFormula

/-- Atomic `BoundedFormula` referencing the `j`-th universal parameter relation in `appAr3`. -/
@[expose]
def relU {L : Language.{u, v}} {α : Type} {k nU nM nE : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arE : Fin nE → ℕ}
    (j : Fin nU) (args : Fin (arU j) → (addRels L (appAr3 arU arM arE)).Term (α ⊕ Fin k)) :
    (addRels L (appAr3 arU arM arE)).BoundedFormula α k :=
  .rel (.inr ⟨⟨idxU nU nM nE j, appAr3_idxU arU arM arE j⟩⟩) args

/-- Atomic `BoundedFormula` referencing the `j`-th monotone parameter relation in `appAr3`. -/
@[expose]
def relM {L : Language.{u, v}} {α : Type} {k nU nM nE : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arE : Fin nE → ℕ}
    (j : Fin nM) (args : Fin (arM j) → (addRels L (appAr3 arU arM arE)).Term (α ⊕ Fin k)) :
    (addRels L (appAr3 arU arM arE)).BoundedFormula α k :=
  .rel (.inr ⟨⟨idxM nU nM nE j, appAr3_idxM arU arM arE j⟩⟩) args

/-- Atomic `BoundedFormula` referencing the `j`-th existential witness relation in `appAr3`. -/
@[expose]
def relE {L : Language.{u, v}} {α : Type} {k nU nM nE : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arE : Fin nE → ℕ}
    (j : Fin nE) (args : Fin (arE j) → (addRels L (appAr3 arU arM arE)).Term (α ⊕ Fin k)) :
    (addRels L (appAr3 arU arM arE)).BoundedFormula α k :=
  .rel (.inr ⟨⟨idxE nU nM nE j, appAr3_idxE arU arM arE j⟩⟩) args

theorem relU_realize {L : Language.{u, v}} {α : Type} {k nU nM nE : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arE : Fin nE → ℕ} {M : Type w} [L.Structure M]
    (U : RelInterp arU M) (S : RelInterp arM M) (E : RelInterp arE M)
    (j : Fin nU) (args : Fin (arU j) → (addRels L (appAr3 arU arM arE)).Term (α ⊕ Fin k))
    (v : α → M) (xs : Fin k → M) :
    @BoundedFormula.Realize _ M (addRelsStruct M (appInterp3 U S E)) _ k
        (relU j args) v xs ↔
      (fun l => @Term.realize _ M (addRelsStruct M (appInterp3 U S E)) _
        (Sum.elim v xs) (args l)) ∈ U j := by
  change (fun l => @Term.realize _ M (addRelsStruct M (appInterp3 U S E)) _
    (Sum.elim v xs) (args (Fin.cast (appAr3_idxU arU arM arE j) l))) ∈
      appInterp3 U S E (idxU nU nM nE j) ↔ _
  rw [mem_appInterp3_idxU]
  rfl

theorem relM_realize {L : Language.{u, v}} {α : Type} {k nU nM nE : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arE : Fin nE → ℕ} {M : Type w} [L.Structure M]
    (U : RelInterp arU M) (S : RelInterp arM M) (E : RelInterp arE M)
    (j : Fin nM) (args : Fin (arM j) → (addRels L (appAr3 arU arM arE)).Term (α ⊕ Fin k))
    (v : α → M) (xs : Fin k → M) :
    @BoundedFormula.Realize _ M (addRelsStruct M (appInterp3 U S E)) _ k
        (relM j args) v xs ↔
      (fun l => @Term.realize _ M (addRelsStruct M (appInterp3 U S E)) _
        (Sum.elim v xs) (args l)) ∈ S j := by
  change (fun l => @Term.realize _ M (addRelsStruct M (appInterp3 U S E)) _
    (Sum.elim v xs) (args (Fin.cast (appAr3_idxM arU arM arE j) l))) ∈
      appInterp3 U S E (idxM nU nM nE j) ↔ _
  rw [mem_appInterp3_idxM]
  rfl

theorem relE_realize {L : Language.{u, v}} {α : Type} {k nU nM nE : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arE : Fin nE → ℕ} {M : Type w} [L.Structure M]
    (U : RelInterp arU M) (S : RelInterp arM M) (E : RelInterp arE M)
    (j : Fin nE) (args : Fin (arE j) → (addRels L (appAr3 arU arM arE)).Term (α ⊕ Fin k))
    (v : α → M) (xs : Fin k → M) :
    @BoundedFormula.Realize _ M (addRelsStruct M (appInterp3 U S E)) _ k
        (relE j args) v xs ↔
      (fun l => @Term.realize _ M (addRelsStruct M (appInterp3 U S E)) _
        (Sum.elim v xs) (args l)) ∈ E j := by
  change (fun l => @Term.realize _ M (addRelsStruct M (appInterp3 U S E)) _
    (Sum.elim v xs) (args (Fin.cast (appAr3_idxE arU arM arE j) l))) ∈
      appInterp3 U S E (idxE nU nM nE j) ↔ _
  rw [mem_appInterp3_idxE]
  rfl

theorem isPosBF_relU {L : Language.{u, v}} {α : Type} {k nU nM nE : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arE : Fin nE → ℕ} (j : Fin nU)
    (args : Fin (arU j) → (addRels L (appAr3 arU arM arE)).Term (α ⊕ Fin k)) (pol : Bool) :
    IsPosBF (posMid nU nM nE) (relU j args) pol := by
  unfold relU IsPosBF
  exact fun h => absurd h (posMid_idxU j)

theorem isPosBF_relM {L : Language.{u, v}} {α : Type} {k nU nM nE : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arE : Fin nE → ℕ} (j : Fin nM)
    (args : Fin (arM j) → (addRels L (appAr3 arU arM arE)).Term (α ⊕ Fin k)) :
    IsPosBF (posMid nU nM nE) (relM j args) true := by
  unfold relM IsPosBF
  exact fun _ => rfl

theorem isPosBF_relE {L : Language.{u, v}} {α : Type} {k nU nM nE : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arE : Fin nE → ℕ} (j : Fin nE)
    (args : Fin (arE j) → (addRels L (appAr3 arU arM arE)).Term (α ⊕ Fin k)) (pol : Bool) :
    IsPosBF (posMid nU nM nE) (relE j args) pol := by
  unfold relE IsPosBF
  exact fun h => absurd h (posMid_idxE j)

end Sigma11Pos

/-! ### Part 3: Least Fixed Points via Strict Partial Orders and Prefix Elimination -/

section FixedPointSPO

private noncomputable def iterateStage {D : Type*} (F : Set D →o Set D) : ℕ → Set D
  | 0 => ∅
  | n + 1 => F (iterateStage F n)

private lemma iterateStage_succ {D : Type*} (F : Set D →o Set D) :
    ∀ n : ℕ, iterateStage F n ⊆ iterateStage F (n + 1)
  | 0 => Set.empty_subset _
  | n + 1 => F.mono (iterateStage_succ F n)

private lemma iterateStage_mono {D : Type*} (F : Set D →o Set D) :
    Monotone (iterateStage F) :=
  monotone_nat_of_le_succ (iterateStage_succ F)

private lemma iterateStage_subset_lfp {D : Type*} (F : Set D →o Set D) :
    ∀ n : ℕ, iterateStage F n ⊆ OrderHom.lfp F
  | 0 => Set.empty_subset _
  | n + 1 => by
    rw [iterateStage, ← F.map_lfp]
    exact F.mono (iterateStage_subset_lfp F n)

private theorem exists_stage_eq_lfp {D : Type*} [Finite D] (F : Set D →o Set D) :
    ∃ n : ℕ, iterateStage F n = OrderHom.lfp F := by
  classical
  let _ := Fintype.ofFinite D
  have hNotStrict : ¬ ∀ n ≤ Fintype.card D, iterateStage F n ≠ iterateStage F (n + 1) := by
    intro hStrict
    have hCard : ∀ n ≤ Fintype.card D + 1,
        n ≤ (Finset.univ.filter (fun x => x ∈ iterateStage F n)).card := by
      intro n hn
      induction n with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hm := ih (by omega)
        have hSub : iterateStage F m ⊂ iterateStage F (m + 1) :=
          lt_of_le_of_ne (iterateStage_succ F m) (hStrict m (by omega))
        have hFilt : (Finset.univ.filter (fun x => x ∈ iterateStage F m)) ⊂
            (Finset.univ.filter (fun x => x ∈ iterateStage F (m + 1))) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => ?_, fun hEq => hSub.ne (Set.ext fun x => ?_)⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hSub.le hx
          · have := Finset.ext_iff.mp hEq x
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
        have hLt := Finset.card_lt_card hFilt
        omega
    have hTop := hCard (Fintype.card D + 1) le_rfl
    have hLe : (Finset.univ.filter (fun x => x ∈ iterateStage F (Fintype.card D + 1))).card ≤
        Fintype.card D :=
      (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_univ)
    omega
  push Not at hNotStrict
  obtain ⟨n, _, hEq⟩ := hNotStrict
  refine ⟨n, Set.Subset.antisymm (iterateStage_subset_lfp F n) (OrderHom.lfp_le F ?_)⟩
  change iterateStage F (n + 1) ⊆ iterateStage F n
  rw [← hEq]

/-- On a finite carrier `D`, a monotone property `B` holds at `OrderHom.lfp F` if and only if
there exist a subset `T` and a strict partial order `Lt` on `D` making `T` inductive under `F`
and satisfying `B T`. -/
theorem mem_lfp_iff_exists_spo {D : Type*} [Finite D] (F : Set D →o Set D)
    (B : Set D → Prop) (hB : Monotone B) :
    B (OrderHom.lfp F) ↔
      ∃ (T : Set D) (Lt : D → D → Prop),
        (∀ u v w, Lt u v → Lt v w → Lt u w) ∧ Std.Irrefl Lt ∧
        (∀ z ∈ T, z ∈ F (T ∩ {u | Lt u z})) ∧ B T := by
  classical
  constructor
  · intro hBLfp
    let Lt : D → D → Prop := fun u v => ∃ n : ℕ, u ∈ iterateStage F n ∧ v ∉ iterateStage F n
    refine ⟨OrderHom.lfp F, Lt, ?_, ⟨fun x ⟨_, h1, h2⟩ => h2 h1⟩, fun z hz => ?_, hBLfp⟩
    · rintro u v w ⟨n, hu, hv⟩ ⟨m, hv', hw⟩
      rcases le_or_gt m n with hmn | hnm
      · exact absurd (iterateStage_mono F hmn hv') hv
      · exact ⟨m, iterateStage_mono F hnm.le hu, hw⟩
    · obtain ⟨N, hN⟩ := exists_stage_eq_lfp F
      have hzEx : ∃ n : ℕ, z ∈ iterateStage F n := ⟨N, hN ▸ hz⟩
      let m := Nat.find hzEx
      have hmSpec : z ∈ iterateStage F m := Nat.find_spec hzEx
      cases hm : m with
      | zero => rw [hm, iterateStage] at hmSpec; exact hmSpec.elim
      | succ k =>
        rw [hm, iterateStage] at hmSpec
        have hzNot : z ∉ iterateStage F k := Nat.find_min hzEx (by omega : k < Nat.find hzEx)
        have hSubK : iterateStage F k ⊆ OrderHom.lfp F ∩ {u | Lt u z} :=
          fun u hu => ⟨iterateStage_subset_lfp F k hu, k, hu, hzNot⟩
        exact F.mono hSubK hmSpec
  · rintro ⟨T, Lt, hTrans, hIrrefl, hStep, hBT⟩
    let _ : IsTrans D Lt := ⟨hTrans⟩
    have wf : WellFounded Lt := Finite.wellFounded_of_trans_of_irrefl Lt
    have hSub : T ⊆ OrderHom.lfp F := by
      intro z
      induction z using wf.induction with
      | _ z ih =>
        intro hz
        have hSubZ : T ∩ {u | Lt u z} ⊆ OrderHom.lfp F :=
          fun u ⟨huT, huLt⟩ => ih u huLt huT
        rw [← F.map_lfp]
        exact F.mono hSubZ (hStep z hz)
    exact hB hSub hBT

end FixedPointSPO

section PrefixElim

theorem evalPrefix_mono {M : Type w} :
    {n : ℕ} → (q : Fin n → SOQuantifier) → (ar : Fin n → ℕ) →
    {P₁ P₂ : RelInterp ar M → Prop} → (∀ R, P₁ R → P₂ R) →
    evalPrefix q ar P₁ → evalPrefix q ar P₂
  | 0, _, _, _, _, hImpl, h => hImpl _ h
  | _ + 1, q, ar, P₁, P₂, hImpl, h => by
    simp only [evalPrefix] at h ⊢
    cases h0 : q 0 with
    | ex =>
      simp only [h0] at h ⊢
      obtain ⟨R, hR⟩ := h
      exact ⟨R, evalPrefix_mono (fun i => q i.succ) (fun i => ar i.succ)
        (fun Rs => hImpl _) hR⟩
    | all =>
      simp only [h0] at h ⊢
      intro R
      exact evalPrefix_mono (fun i => q i.succ) (fun i => ar i.succ)
        (fun Rs => hImpl _) (h R)

/-- Extended Horn clause separating universal parameter relations (`arU`), monotone parameter
relations (`arM`), and remaining quantified relations (`arQ`). -/
structure ExtClause (L : Language.{u, v}) {nU nM nQ : ℕ}
    (arU : Fin nU → ℕ) (arM : Fin nM → ℕ) (arQ : Fin nQ → ℕ) (free : ℕ) :
    Type (max u v) where
  /-- Number of universally quantified first-order variables in the clause. -/
  width : ℕ
  /-- Literals over universally quantified parameter relations `U`. -/
  uLits : List (RelationLit L arU (Fin free ⊕ Fin width))
  /-- Literals over universal relations still remaining in the prefix `Q`. -/
  qULits : List (RelationLit L arQ (Fin free ⊕ Fin width))
  /-- Base-vocabulary first-order literals. -/
  lits : List (Literal L (Fin free ⊕ Fin width))
  /-- Body atoms over monotone parameter relations `M`. -/
  mBody : List (RevisedAtom L arM (Fin free ⊕ Fin width))
  /-- Body atoms over existential relations still remaining in the prefix `Q`. -/
  qBody : List (RevisedAtom L arQ (Fin free ⊕ Fin width))
  /-- Head atom over an existential relation in `Q`, or `none` for `⊥`. -/
  head : Option (RelAtom L arQ (Fin free ⊕ Fin width))

namespace ExtClause

/-- Semantics of an `ExtClause` under parameter interpretations `U`, `S` and prefix
relations `Q`. -/
@[expose]
def Holds {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin nQ → ℕ} {free : ℕ}
    {M : Type w} [L.Structure M] (C : ExtClause L arU arM arQ free)
    (U : RelInterp arU M) (S : RelInterp arM M) (Q : RelInterp arQ M) (a : Fin free → M) : Prop :=
  ∀ x : Fin C.width → M,
    (∀ α ∈ C.mBody, α.Holds S (Sum.elim a x)) →
    (∀ α ∈ C.qBody, α.Holds Q (Sum.elim a x)) →
    (∀ l ∈ C.lits, l.Realize (Sum.elim a x)) →
    (∀ u ∈ C.uLits, u.Holds U (Sum.elim a x)) →
    (∀ u ∈ C.qULits, u.Holds Q (Sum.elim a x)) →
    C.head.elim False fun h => h.Holds Q (Sum.elim a x)

theorem holds_def {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin nQ → ℕ} {free : ℕ}
    {M : Type w} [L.Structure M] (C : ExtClause L arU arM arQ free)
    (U : RelInterp arU M) (S : RelInterp arM M) (Q : RelInterp arQ M) (a : Fin free → M) :
    C.Holds U S Q a ↔ ∀ x : Fin C.width → M,
      (∀ α ∈ C.mBody, α.Holds S (Sum.elim a x)) →
      (∀ α ∈ C.qBody, α.Holds Q (Sum.elim a x)) →
      (∀ l ∈ C.lits, l.Realize (Sum.elim a x)) →
      (∀ u ∈ C.uLits, u.Holds U (Sum.elim a x)) →
      (∀ u ∈ C.qULits, u.Holds Q (Sum.elim a x)) →
      C.head.elim False fun h => h.Holds Q (Sum.elim a x) := by rfl

/-- Syntactic quantifier-partition validity for `ExtClause` relative to prefix `q`. -/
@[expose]
def Valid {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin nQ → ℕ} {free : ℕ}
    (q : Fin nQ → SOQuantifier) (C : ExtClause L arU arM arQ free) : Prop :=
  (∀ u ∈ C.qULits, q u.rel = .all) ∧
  (∀ α ∈ C.qBody, q α.rel = .ex) ∧
  (∀ h, C.head = some h → q h.rel = .ex)

theorem valid_def {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin nQ → ℕ} {free : ℕ}
    (q : Fin nQ → SOQuantifier) (C : ExtClause L arU arM arQ free) :
    C.Valid q ↔
      (∀ u ∈ C.qULits, q u.rel = .all) ∧
      (∀ α ∈ C.qBody, q α.rel = .ex) ∧
      (∀ h, C.head = some h → q h.rel = .ex) := by rfl

lemma Holds.anti_S {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin nQ → ℕ} {free : ℕ}
    {M : Type w} [L.Structure M] (C : ExtClause L arU arM arQ free)
    (U : RelInterp arU M) {S₁ S₂ : RelInterp arM M} (hS : S₁ ≤ S₂)
    (Q : RelInterp arQ M) (a : Fin free → M) :
    C.Holds U S₂ Q a → C.Holds U S₁ Q a := by
  rw [C.holds_def, C.holds_def]
  exact fun h x hm hq hl hu hqu => h x (fun α hα => (hm α hα).mono hS) hq hl hu hqu

/-- Embed an `EHORNClause` as an `ExtClause` with empty parameter blocks `U` and `M`. -/
@[expose]
def ofEHORNClause {L : Language.{u, v}} {nQ : ℕ} {arQ : Fin nQ → ℕ} {free : ℕ}
    (C : EHORNClause L arQ free) : ExtClause L Fin.elim0 Fin.elim0 arQ free where
  width := C.width
  uLits := []
  qULits := C.uLits
  lits := C.lits
  mBody := []
  qBody := C.body
  head := C.head

theorem ofEHORNClause_valid {L : Language.{u, v}} {nQ : ℕ} {arQ : Fin nQ → ℕ} {free : ℕ}
    {q : Fin nQ → SOQuantifier} {C : EHORNClause L arQ free} (h : C.IsEHORNR q) :
    (ofEHORNClause C).Valid q :=
  ⟨h.2.1, h.1, h.2.2⟩

theorem ofEHORNClause_holds {L : Language.{u, v}} {nQ : ℕ} {arQ : Fin nQ → ℕ} {free : ℕ}
    {M : Type w} [L.Structure M] (C : EHORNClause L arQ free)
    (Q : RelInterp arQ M) (a : Fin free → M) :
    (ofEHORNClause C).Holds (fun i => i.elim0) (fun i => i.elim0) Q a ↔ C.Holds Q a := by
  rw [holds_def, C.holds_def]
  dsimp only [ofEHORNClause]
  refine forall_congr' fun x => ?_
  constructor
  · intro h hB hL hU
    exact h (fun _ hm => (List.not_mem_nil hm).elim) hB hL
      (fun _ hu => (List.not_mem_nil hu).elim) hU
  · intro h _ hB hL _ hU
    exact h hB hL hU

/-- Weaken an `ExtClause` by adjoining `k` unused free first-order variables. -/
@[expose]
def liftFree {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin nQ → ℕ} {free : ℕ} (k : ℕ)
    (C : ExtClause L arU arM arQ free) : ExtClause L arU arM arQ (free + k) where
  width := C.width
  uLits := C.uLits.map (RelationLit.relabel (Sum.map (Fin.castAdd k) id))
  qULits := C.qULits.map (RelationLit.relabel (Sum.map (Fin.castAdd k) id))
  lits := C.lits.map (Literal.relabel (Sum.map (Fin.castAdd k) id))
  mBody := C.mBody.map (RevisedAtom.relabel (Sum.map (Fin.castAdd k) id))
  qBody := C.qBody.map (RevisedAtom.relabel (Sum.map (Fin.castAdd k) id))
  head := C.head.map (RelAtom.relabel (Sum.map (Fin.castAdd k) id))

theorem liftFree_head {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin nQ → ℕ} {free : ℕ} (k : ℕ)
    (C : ExtClause L arU arM arQ free) :
    (C.liftFree k).head = C.head.map (RelAtom.relabel (Sum.map (Fin.castAdd k) id)) := rfl

theorem liftFree_valid {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin nQ → ℕ} {free : ℕ} (k : ℕ)
    {q : Fin nQ → SOQuantifier} {C : ExtClause L arU arM arQ free} (h : C.Valid q) :
    (C.liftFree k).Valid q := by
  refine ⟨fun u hu => ?_, fun α hα => ?_, fun hd hhd => ?_⟩
  · obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
    exact h.1 u' hu'
  · obtain ⟨α', hα', rfl⟩ := List.mem_map.mp hα
    exact h.2.1 α' hα'
  · cases hc : C.head with
    | none => simp [liftFree, hc] at hhd
    | some hd' =>
      dsimp only [liftFree] at hd hhd
      rw [hc, Option.map_some, Option.some.injEq] at hhd
      subst hhd
      exact h.2.2 hd' hc

theorem liftFree_holds {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin nQ → ℕ} {free : ℕ} (k : ℕ)
    {M : Type w} [L.Structure M] (C : ExtClause L arU arM arQ free)
    (U : RelInterp arU M) (S : RelInterp arM M) (Q : RelInterp arQ M)
    (a : Fin free → M) (z : Fin k → M) :
    (C.liftFree k).Holds U S Q (Fin.append a z) ↔ C.Holds U S Q a := by
  have hComp : ∀ x : Fin C.width → M,
      Sum.elim (Fin.append a z) x ∘ Sum.map (Fin.castAdd k) id = Sum.elim a x := by
    intro x; funext s; cases s with
    | inl i => simp [Fin.append_left]
    | inr j => rfl
  unfold Holds liftFree
  refine forall_congr' fun x => ?_
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    RevisedAtom.holds_relabel, Literal.realize_relabel, RelationLit.holds_relabel, hComp]
  cases C.head with
  | none => exact Iff.rfl
  | some hd => simp [RelAtom.holds_relabel, hComp]

end ExtClause

/-- Evaluate a list of `ExtClause`s under second-order prefix `q` and parameters `U`, `S`. -/
@[expose]
def evalExt {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {free : ℕ}
    (q : Fin nQ → SOQuantifier) (arQ : Fin nQ → ℕ)
    (cs : List (ExtClause L arU arM arQ free))
    {M : Type w} [L.Structure M] (U : RelInterp arU M) (S : RelInterp arM M)
    (a : Fin free → M) : Prop :=
  evalPrefix q arQ fun Q => ∀ C ∈ cs, C.Holds U S Q a

theorem evalExt_anti_S {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {free : ℕ}
    (q : Fin nQ → SOQuantifier) (arQ : Fin nQ → ℕ)
    (cs : List (ExtClause L arU arM arQ free))
    {M : Type w} [L.Structure M] (U : RelInterp arU M)
    {S₁ S₂ : RelInterp arM M} (hS : S₁ ≤ S₂) (a : Fin free → M) :
    evalExt q arQ cs U S₂ a → evalExt q arQ cs U S₁ a :=
  evalPrefix_mono q arQ fun Q h C hC =>
    ExtClause.Holds.anti_S C U hS Q a (h C hC)

/-! #### Zero-prefix elimination (`nQ = 0`) -/

private lemma addRelsInl_onTerm_realize {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ}
    {M : Type w} [L.Structure M] (R : RelInterp ar M) {α : Type} (v : α → M) (t : L.Term α) :
    @Term.realize (addRels L ar) M (addRelsStruct M R) α v ((addRelsInl L ar).onTerm t) =
      t.realize v := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    simp only [LHom.onTerm, addRelsInl_onFunction, Term.realize]
    congr 1; funext i; exact ih i

/-- Lift a revised-atom term into `addRels L ar` with bound block `(0 + width) + bound`. -/
@[expose]
def liftRevTerm {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ}
    {free width bound : ℕ} (t : L.Term ((Fin free ⊕ Fin width) ⊕ Fin bound)) :
    (addRels L ar).Term (Fin free ⊕ Fin ((0 + width) + bound)) :=
  ((addRelsInl L ar).onTerm t).relabel fun
    | .inl (.inl i) => .inl i
    | .inl (.inr j) => .inr (Fin.castAdd bound (Fin.cast (Nat.zero_add width).symm j))
    | .inr b => .inr (Fin.natAdd (0 + width) b)

lemma liftRevTerm_realize {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ}
    {free width bound : ℕ} {M : Type w} [L.Structure M] (R : RelInterp ar M)
    (a : Fin free → M) (x : Fin width → M) (y : Fin bound → M)
    (t : L.Term ((Fin free ⊕ Fin width) ⊕ Fin bound)) :
    @Term.realize (addRels L ar) M (addRelsStruct M R) _
        (Sum.elim a (Fin.append (Fin.append Fin.elim0 x) y)) (liftRevTerm t) =
      t.realize (Sum.elim (Sum.elim a x) y) := by
  let _ : (addRels L ar).Structure M := addRelsStruct M R
  rw [liftRevTerm, Term.realize_relabel, addRelsInl_onTerm_realize]
  refine congrArg (fun f => t.realize f) ?_
  funext s
  rcases s with (i | j) | b
  · rfl
  · simp only [Function.comp_apply, Sum.elim_inr]
    rw [Fin.append_left,
      show Fin.cast (Nat.zero_add width).symm j = Fin.natAdd 0 j from by ext; simp,
      Fin.append_right]
    rfl
  · simp only [Function.comp_apply, Sum.elim_inr]
    rw [Fin.append_right]

/-- Lift a clause-body term into `addRels L ar` with bound block `0 + width`. -/
@[expose]
def liftWidthTerm {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ}
    {free width : ℕ} (t : L.Term (Fin free ⊕ Fin width)) :
    (addRels L ar).Term (Fin free ⊕ Fin (0 + width)) :=
  ((addRelsInl L ar).onTerm t).relabel (Sum.map id (Fin.cast (Nat.zero_add width).symm))

lemma liftWidthTerm_realize {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ}
    {free width : ℕ} {M : Type w} [L.Structure M] (R : RelInterp ar M)
    (a : Fin free → M) (x : Fin width → M) (t : L.Term (Fin free ⊕ Fin width)) :
    @Term.realize (addRels L ar) M (addRelsStruct M R) _
        (Sum.elim a (Fin.append Fin.elim0 x)) (liftWidthTerm t) =
      t.realize (Sum.elim a x) := by
  let _ : (addRels L ar).Structure M := addRelsStruct M R
  rw [liftWidthTerm, Term.realize_relabel, addRelsInl_onTerm_realize]
  refine congrArg (fun f => t.realize f) ?_
  funext s
  cases s with
  | inl i => rfl
  | inr j =>
    simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr]
    rw [show Fin.cast (Nat.zero_add width).symm j = Fin.natAdd 0 j from by ext; simp,
      Fin.append_right]

/-- Translate a base-language `Literal` into an extended `BoundedFormula`. -/
@[expose]
def litToBF {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} {free width : ℕ}
    (l : Literal L (Fin free ⊕ Fin width)) :
    (addRels L ar).BoundedFormula (Fin free) (0 + width) :=
  let atomBF := match l.atom with
    | .equal t₁ t₂ => .equal (liftWidthTerm t₁) (liftWidthTerm t₂)
    | .rel r args => .rel (.inl r) (fun j => liftWidthTerm (args j))
  if l.pos then atomBF else ∼ atomBF

lemma litToBF_realize {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} {free width : ℕ}
    {M : Type w} [L.Structure M] (R : RelInterp ar M) (a : Fin free → M) (x : Fin width → M)
    (l : Literal L (Fin free ⊕ Fin width)) :
    @BoundedFormula.Realize _ M (addRelsStruct M R) _ (0 + width)
        (litToBF l) a (Fin.append Fin.elim0 x) ↔
      l.Realize (Sum.elim a x) := by
  let _ : (addRels L ar).Structure M := addRelsStruct M R
  rcases l with ⟨pos, atom⟩
  dsimp only [litToBF]
  rw [Literal.realize_mk]
  cases atom with
  | equal t₁ t₂ =>
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, AtomFormula.realize_equal,
        BoundedFormula.realize_not, BoundedFormula.Realize, liftWidthTerm_realize R a x]
    · simp only [↓reduceIte, AtomFormula.realize_equal, BoundedFormula.Realize,
        liftWidthTerm_realize R a x]
  | rel r args =>
    have hArgs : (fun j => @Term.realize (addRels L ar) M (addRelsStruct M R) _
        (Sum.elim a (Fin.append Fin.elim0 x)) (liftWidthTerm (args j))) =
        fun j => (args j).realize (Sum.elim a x) := by
      funext j; exact liftWidthTerm_realize R a x (args j)
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_not,
        BoundedFormula.Realize]
      exact not_congr (iff_of_eq (congrArg (Structure.RelMap r) hArgs))
    · simp only [↓reduceIte, BoundedFormula.Realize]
      exact iff_of_eq (congrArg (Structure.RelMap r) hArgs)

lemma isPosBF_litToBF {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} (P : Fin n → Prop)
    {free width : ℕ} (l : Literal L (Fin free ⊕ Fin width)) (pol : Bool) :
    IsPosBF (ar := ar) P (litToBF l) pol := by
  dsimp only [litToBF]
  cases l.atom <;> cases l.pos <;> simp [IsPosBF, isPosBF_not]

/-- Encode the negation of a zero-prefix `ExtClause` as a first-order formula positive in `M`. -/
@[expose]
def zeroClauseToBF {L : Language.{u, v}} {nU nM : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin 0 → ℕ} {free : ℕ}
    (C : ExtClause L arU arM arQ free) :
    (addRels L (appAr3 arU arM Fin.elim0)).Formula (Fin free) :=
  let mBodyBF := bfBigConj (C.mBody.map fun α =>
    bfAlls α.bound (relM α.rel fun j => liftRevTerm (α.args j)))
  let litsBF := bfBigConj (C.lits.map litToBF)
  let uLitsBF := bfBigConj (C.uLits.map fun u =>
    let phi := relU u.rel fun j => liftWidthTerm (u.args j)
    if u.pos then phi else ∼ phi)
  bfExs C.width (mBodyBF ⊓ litsBF ⊓ uLitsBF)

theorem zeroClauseToBF_realize {L : Language.{u, v}} {nU nM : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin 0 → ℕ} {free : ℕ}
    {M : Type w} [L.Structure M] (U : RelInterp arU M) (S : RelInterp arM M)
    (a : Fin free → M) (C : ExtClause L arU arM arQ free) :
    @Formula.Realize _ M (addRelsStruct M
        (appInterp3 U S (fun i => i.elim0 : RelInterp Fin.elim0 M))) _
        (zeroClauseToBF C) a ↔
      ¬ C.Holds U S (fun i => i.elim0) a := by
  let E0 : RelInterp (Fin.elim0 : Fin 0 → ℕ) M := fun i => i.elim0
  let _ : (addRels L (appAr3 arU arM Fin.elim0)).Structure M :=
    addRelsStruct M (appInterp3 U S E0)
  change @BoundedFormula.Realize _ M (addRelsStruct M (appInterp3 U S E0)) _ 0
      (zeroClauseToBF C) a Fin.elim0 ↔ _
  rw [zeroClauseToBF, bfExs_realize]
  have hEquiv : (∃ x : Fin C.width → M,
      ((∀ α ∈ C.mBody, α.Holds S (Sum.elim a x)) ∧
      (∀ l ∈ C.lits, l.Realize (Sum.elim a x))) ∧
      (∀ u ∈ C.uLits, u.Holds U (Sum.elim a x))) ↔ ¬ C.Holds U S (fun i => i.elim0) a := by
    constructor
    · rintro ⟨x, ⟨hm, hl⟩, hu⟩ hC
      have hHead := hC x hm (fun α _ => α.rel.elim0) hl hu (fun u _ => u.rel.elim0)
      cases hhd : C.head with
      | none => rw [hhd] at hHead; exact hHead
      | some hd => exact hd.rel.elim0
    · intro hNC
      unfold ExtClause.Holds at hNC
      push Not at hNC
      obtain ⟨x, hm, _, hl, hu, _⟩ := hNC
      exact ⟨x, ⟨hm, hl⟩, hu⟩
  rw [← hEquiv]
  refine exists_congr fun x => ?_
  simp only [BoundedFormula.realize_inf, bfBigConj_realize, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine and_congr (and_congr ?_ ?_) ?_
  · refine forall₂_congr fun α _ => ?_
    rw [bfAlls_realize]
    refine forall_congr' fun y => ?_
    rw [relM_realize]
    refine iff_of_eq (congrArg (· ∈ S α.rel) ?_)
    funext j
    exact liftRevTerm_realize (appInterp3 U S E0) a x y (α.args j)
  · exact forall₂_congr fun l _ => litToBF_realize (appInterp3 U S E0) a x l
  · refine forall₂_congr fun u _ => ?_
    rw [RelationLit.holds_def]
    have hArgs : (fun j => @Term.realize _ M
        (addRelsStruct M (appInterp3 U S E0)) _
        (Sum.elim a (Fin.append Fin.elim0 x)) (liftWidthTerm (u.args j))) =
        fun j => (u.args j).realize (Sum.elim a x) := by
      funext j; exact liftWidthTerm_realize (appInterp3 U S E0) a x (u.args j)
    cases hpos : u.pos
    · simp only [Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_not, relU_realize, hArgs]
    · simp only [↓reduceIte, relU_realize, hArgs]

theorem isPosBF_zeroClauseToBF {L : Language.{u, v}} {nU nM : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin 0 → ℕ} {free : ℕ}
    (C : ExtClause L arU arM arQ free) :
    IsPosBF (posMid nU nM 0) (zeroClauseToBF C) true := by
  refine isPosBF_bfExs _ _ _ ?_
  rw [isPosBF_inf, isPosBF_inf]
  refine ⟨⟨isPosBF_bfBigConj _ _ _ fun _ h => ?_,
      isPosBF_bfBigConj _ _ _ fun _ h => ?_⟩,
      isPosBF_bfBigConj _ _ _ fun _ h => ?_⟩
  · obtain ⟨α, _, rfl⟩ := List.mem_map.mp h
    exact isPosBF_bfAlls _ _ _ (isPosBF_relM _ _)
  · obtain ⟨l, _, rfl⟩ := List.mem_map.mp h
    exact isPosBF_litToBF _ l true
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
    cases u.pos <;> simp [isPosBF_not, isPosBF_relU]

/-- Eliminate an empty second-order prefix (`nQ = 0`) into a `Sigma11PosFormula`. -/
@[expose]
def elimPrefixZero {L : Language.{u, v}} {nU nM : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin 0 → ℕ} {free : ℕ}
    (cs : List (ExtClause L arU arM arQ free)) :
    Sigma11PosFormula L free arU arM where
  numEx := 0
  arEx := Fin.elim0
  matrix := bfBigDisj (cs.map zeroClauseToBF)
  posInM := isPosBF_bfBigDisj _ _ _ fun _ h => by
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp h
    exact isPosBF_zeroClauseToBF C

theorem elimPrefixZero_sound {L : Language.{u, v}} {nU nM : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin 0 → ℕ} {free : ℕ}
    (cs : List (ExtClause L arU arM arQ free)) {M : Type w} [L.Structure M]
    (U : RelInterp arU M) (S : RelInterp arM M) (a : Fin free → M)
    (q : Fin 0 → SOQuantifier) :
    (elimPrefixZero cs).Realize U S a ↔ ¬ evalExt q arQ cs U S a := by
  dsimp only [Sigma11PosFormula.Realize, elimPrefixZero, evalExt]
  rw [evalPrefix_zero]
  let E0 : RelInterp (Fin.elim0 : Fin 0 → ℕ) M := fun i => i.elim0
  constructor
  · rintro ⟨E, h⟩ hAll
    have hE : E = E0 := funext fun i => i.elim0
    subst hE
    let _ : (addRels L (appAr3 arU arM Fin.elim0)).Structure M :=
      addRelsStruct M (appInterp3 U S E0)
    change @BoundedFormula.Realize _ M (addRelsStruct M (appInterp3 U S E0)) _ 0
        (bfBigDisj (cs.map zeroClauseToBF)) a Fin.elim0 at h
    rw [bfBigDisj_realize] at h
    obtain ⟨φ, hφ, hReal⟩ := h
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hφ
    have hHold : C.Holds U S (fun i => i.elim0) a := by
      convert hAll C hC
    exact (zeroClauseToBF_realize U S a C).1 hReal hHold
  · intro hNot
    refine ⟨E0, ?_⟩
    let _ : (addRels L (appAr3 arU arM Fin.elim0)).Structure M :=
      addRelsStruct M (appInterp3 U S E0)
    change @BoundedFormula.Realize _ M (addRelsStruct M (appInterp3 U S E0)) _ 0
        (bfBigDisj (cs.map zeroClauseToBF)) a Fin.elim0
    rw [bfBigDisj_realize]
    have hNot' : ¬ ∀ C ∈ cs, C.Holds U S (fun i => i.elim0) a := by
      intro hAll; apply hNot
      intro C hC; convert hAll C hC
    push Not at hNot'
    obtain ⟨C, hC, hNC⟩ := hNot'
    exact ⟨zeroClauseToBF C, List.mem_map.mpr ⟨C, hC, rfl⟩,
      (zeroClauseToBF_realize U S a C).2 hNC⟩

end PrefixElim

end Papers.arxiv_2209_04837
