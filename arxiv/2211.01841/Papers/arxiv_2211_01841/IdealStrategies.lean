module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémie Koenig, "Grounding Game Semantics
   in Categorical Algebra", arXiv:2211.01841, https://arxiv.org/abs/2211.01841, DOI:
   https://doi.org/10.4204/EPTCS.372.26. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01841.Costrategies
public import Papers.arxiv_2211_01841.CotermEquiv
public import Papers.arxiv_2211_01841.IdealCompletion
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Powerset

/-!
# Strategies as Ideal Completions (Theorem `\ref{thm:idealstrat}`)

This module formalizes the second half of Section 3.5 (`main.tex:1433-1485`) of Jérémie Koenig,
*"Grounding Game Semantics in Categorical Algebra"* (`arXiv:2211.01841`), including both:

1. **Counterexample and necessity of finitary arities**: Theorem `\ref{thm:idealstrat}` is stated in
   `main.tex:1433-1438` for an arbitrary effect signature $E$, while Section 2.2 (`main.tex:419`)
   allows infinite arities (such as $\mathsf{readnat} : \mathbb{N}$). We prove via order-theoretic
   compactness that $\bar{S}_E(X) \not\cong \mathcal{I} E^*(X_\bot)$ whenever $E$ has an operation
   of infinite arity (for every set $X$, even $X = \varnothing$), with concrete counterexamples
   on `readnatSig`.
2. **Sharp repair and exact characterization**: assuming `[∀ m : E.A, Finite (E.B m)]` (every
   operation of $E$ has finite arity), $\mathcal{I} E^*(X_\bot)$ carries the coinciding initial
   algebra and terminal coalgebra of $Y \mapsto \hat{E} Y \oplus X_\bot$, yielding
   $\bar{S}_E(X) \cong \mathcal{I} E^*(X_\bot)$ both in $\mathbf{DCPO}_{\bot!}$ and as partial
   orders, and establishing the exact equivalence:
   $$\mathrm{Nonempty}\,(\bar{S}_E(X) \simeq_o \mathcal{I} E^*(X_\bot)) \iff
     \forall m \in E,\; \mathrm{Finite}\,(\mathsf{ar}(m)).$$

## Main definitions

* `Papers.arxiv_2211_01841.IdealTerm`: ideal completion $\mathcal{I} E^*(X_\bot)$ backed by
  `Order.Ideal (PartialTerm E (Flat X))`.
* `Papers.arxiv_2211_01841.IsCompactElement`: order-theoretic compactness in a partial order.
* `Papers.arxiv_2211_01841.idealTermAlg`, `Papers.arxiv_2211_01841.idealTermCoalg`,
  `Papers.arxiv_2211_01841.idealTermIso`: the algebra $[\hat{c}^E_X, \hat{\eta}^E_X]$ and
  coalgebra $\hat{d}^E_X$ on $\mathcal{I} E^*(X_\bot)$ for finitary $E$ (`main.tex:1444-1472`).
* `Papers.arxiv_2211_01841.costrategyOrderIsoIdealTerm`: repaired Theorem `\ref{thm:idealstrat}`
  for finitary signatures (`main.tex:1433-1438`).
* `Papers.arxiv_2211_01841.idealTermEquivCoterm`: bijection
  $\mathcal{I} E^*(X_\bot) \simeq E^\infty(X_\bot)$ for finitary $E$ (`main.tex:1475-1477`).

## Main results

* `Papers.arxiv_2211_01841.isEmpty_orderIso_costrategy_idealTerm_of_infinite_arity`:
  general disproof of $\bar{S}_E(X) \cong \mathcal{I} E^*(X_\bot)$ whenever some $m \in E$ has
  infinite arity.
* `Papers.arxiv_2211_01841.not_nonempty_orderIso_readnat_punit`,
  `Papers.arxiv_2211_01841.not_nonempty_orderIso_readnat_pempty`: concrete refutations on
  `readnatSig` (`main.tex:419-424`).
* `Papers.arxiv_2211_01841.idealTermAlg_isInitial`,
  `Papers.arxiv_2211_01841.idealTermCoalg_isTerminal`: initiality and terminality of
  $\mathcal{I} E^*(X_\bot)$ for finitary $E$.
* `Papers.arxiv_2211_01841.nonempty_orderIso_costrategy_idealTerm_iff`: exact necessary and
  sufficient finitary-arity characterization of Theorem `\ref{thm:idealstrat}`.
-/

public section

universe u

open CategoryTheory

namespace Papers.arxiv_2211_01841

/-- Ideal completion $\mathcal{I} E^*(X_\bot)$ of partial terms over $E$ and $X_\bot$. -/
abbrev IdealTerm (E : EffectSignature.{u}) (X : Type u) : Type u :=
  IdealCompletion (PartialTerm E (Flat X))

/-- Pointed dcpo object $\mathcal{I} E^*(X_\bot)$ in $\mathbf{DCPO}_{\bot!}$. -/
noncomputable abbrev IdealTerm.toPointedDCPO (E : EffectSignature.{u}) (X : Type u) :
    PointedDCPO.{u} :=
  PointedDCPO.of (IdealTerm E X)

/-! ### Part A: Compactness and Disproof of Infinite-Arity Theorem `\ref{thm:idealstrat}` -/

/-- Order-theoretic compactness in a partial order: an element $c$ is compact if whenever $c$
lies below the supremum of a nonempty directed set $D$, it already lies below some $d \in D$. -/
@[expose]
def IsCompactElement {α : Type u} [PartialOrder α] (c : α) : Prop :=
  ∀ D : Set α, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ s, IsLUB D s → c ≤ s → ∃ d ∈ D, c ≤ d

/-- Order isomorphisms preserve compactness. -/
theorem IsCompactElement.map_orderIso {α β : Type u} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) {c : α} (hc : IsCompactElement c) : IsCompactElement (e c) := by
  intro D hne hD s hs hcs
  have hne' : (e.symm '' D).Nonempty := hne.image _
  have hD' : DirectedOn (· ≤ ·) (e.symm '' D) := hD.mono_comp e.symm.monotone
  have hs' : IsLUB (e.symm '' D) (e.symm s) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨d, hd, rfl⟩
      exact e.symm.monotone (hs.1 hd)
    · intro a ha
      rw [← e.le_iff_le, e.apply_symm_apply]
      apply hs.2
      intro d hd
      rw [← e.symm.le_iff_le, e.symm_apply_apply]
      exact ha ⟨d, hd, rfl⟩
  have hc' : c ≤ e.symm s := by
    rw [← e.le_iff_le, e.apply_symm_apply]
    exact hcs
  obtain ⟨_, ⟨d, hd, rfl⟩, hcd⟩ := hc (e.symm '' D) hne' hD' (e.symm s) hs' hc'
  refine ⟨d, hd, ?_⟩
  rw [← e.symm.le_iff_le, e.symm_apply_apply]
  exact hcd

/-- Every compact costrategy is a finite set of coplays. -/
theorem Costrategy.finite_of_isCompact {E : EffectSignature.{u}} {X : Type u}
    {σ : Costrategy E X} (hσ : IsCompactElement σ) : (σ : Set (Coplay E X)).Finite := by
  let D : Set (Costrategy E X) := {τ | τ ≤ σ ∧ (τ : Set (Coplay E X)).Finite}
  have hne : D.Nonempty := ⟨⊥, bot_le, Set.finite_empty⟩
  have hD : DirectedOn (· ≤ ·) D := by
    intro τ₁ h₁ τ₂ h₂
    let τ₁₂ : Costrategy E X :=
      { carrier := τ₁.carrier ∪ τ₂.carrier
        down_closed := fun _ _ hle ht ↦ ht.elim (fun h ↦ Or.inl (τ₁.down_closed hle h))
          (fun h ↦ Or.inr (τ₂.down_closed hle h))
        coherent := fun _ _ hs₁ hs₂ ↦
          σ.coherent (hs₁.elim (fun h ↦ h₁.1 h) (fun h ↦ h₂.1 h))
            (hs₂.elim (fun h ↦ h₁.1 h) (fun h ↦ h₂.1 h)) }
    have hτ₁₂ : τ₁₂ ∈ D :=
      ⟨fun _ h ↦ h.elim (fun h' ↦ h₁.1 h') (fun h' ↦ h₂.1 h'), h₁.2.union h₂.2⟩
    exact ⟨τ₁₂, hτ₁₂, fun _ h ↦ Or.inl h, fun _ h ↦ Or.inr h⟩
  have hlub : IsLUB D σ := by
    refine ⟨fun _ hτ ↦ hτ.1, fun ρ hρ s hs ↦ ?_⟩
    let σs : Costrategy E X :=
      { carrier := Set.Iic s
        down_closed := fun _ _ hle ht ↦ hle.trans ht
        coherent := fun _ _ h₁ h₂ ↦ σ.coherent (σ.down_closed h₁ hs) (σ.down_closed h₂ hs) }
    have hσsD : σs ∈ D := ⟨fun _ ht ↦ σ.down_closed ht hs, Coplay.finite_Iic s⟩
    exact hρ hσsD (le_refl s)
  obtain ⟨τ, hτD, hστ⟩ := hσ D hne hD σ hlub le_rfl
  exact hτD.2.subset hστ

/-- Every compact costrategy has only finitely many costrategies below it. -/
theorem Costrategy.finite_Iic_of_isCompact {E : EffectSignature.{u}} {X : Type u}
    {σ : Costrategy E X} (hσ : IsCompactElement σ) : (Set.Iic σ).Finite := by
  have hpow : (Set.powerset (σ : Set (Coplay E X))).Finite :=
    (Costrategy.finite_of_isCompact hσ).powerset
  refine hpow.preimage (f := fun τ : Costrategy E X ↦ (τ : Set (Coplay E X))) ?_
  intro τ₁ _ τ₂ _ hEq
  exact Costrategy.ext hEq

/-- Every principal ideal ${\downarrow} p \in \mathcal{I} P$ is compact. -/
theorem IdealCompletion.isCompact_principal {P : Type u} [PartialOrder P] (p : P) :
    IsCompactElement (IdealCompletion.principal p) := by
  intro D hne hD I hI hpI
  have hIeq : I = IdealCompletion.directedUnion hne hD :=
    hI.unique (IdealCompletion.isLUB_directedUnion hne hD)
  subst hIeq
  have hmem : p ∈ IdealCompletion.directedUnion hne hD :=
    IdealCompletion.principal_le_iff.mp hpI
  obtain ⟨J, hJD, hpJ⟩ := (IdealCompletion.mem_directedUnion_iff hne hD p).mp hmem
  exact ⟨J, hJD, IdealCompletion.principal_le_iff.mpr hpJ⟩

/-- Disproof of literal Theorem `\ref{thm:idealstrat}` (`main.tex:1433-1438`) for any effect
signature $E$ having an operation $m \in E$ of infinite arity, valid for every set $X$
(including $X = \varnothing$). -/
theorem isEmpty_orderIso_costrategy_idealTerm_of_infinite_arity
    {E : EffectSignature.{u}} {X : Type u} (m : E.A) [Infinite (E.B m)] :
    IsEmpty (Costrategy E X ≃o Order.Ideal (PartialTerm E (Flat X))) := by
  refine ⟨fun e ↦ ?_⟩
  let e' : Costrategy E X ≃o IdealTerm E X :=
    e.trans (IdealCompletion.equivOrderIdeal (PartialTerm E (Flat X))).symm
  let b₀ : PartialTerm E (Flat X) := PartialTerm.op m fun _ ↦ ⊥
  let tAll : PartialTerm E (Flat X) := PartialTerm.op m fun _ ↦ b₀
  let tBranch : E.B m → PartialTerm E (Flat X) := fun n₀ ↦ by
    classical
    exact PartialTerm.op m fun n ↦ if n = n₀ then b₀ else ⊥
  have htLe : ∀ n₀, tBranch n₀ ≤ tAll := by
    intro n₀
    apply PartialTerm.TermLe.op
    intro n
    classical
    change (if n = n₀ then b₀ else ⊥) ≤ b₀
    split_ifs
    · exact le_rfl
    · exact bot_le
  have htInj : Function.Injective tBranch := by
    intro n₁ n₂ hEq
    have htail := PartialTerm.op_inj_tail hEq n₁
    classical
    change (if n₁ = n₁ then b₀ else ⊥) = (if n₁ = n₂ then b₀ else ⊥) at htail
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at htail
    by_cases h : n₁ = n₂
    · exact h
    · rw [ite_eq_right_iff.mpr (fun h' ↦ (h h').elim)] at htail
      exact (PartialTerm.op_ne_bot m _ htail).elim
  have hPrinInj : Function.Injective (fun n₀ : E.B m ↦ IdealCompletion.principal (tBranch n₀)) := by
    intro n₁ n₂ hEq
    have h1 : tBranch n₁ ≤ tBranch n₂ :=
      IdealCompletion.principal_le_iff.mp (hEq.le)
    have h2 : tBranch n₂ ≤ tBranch n₁ :=
      IdealCompletion.principal_le_iff.mp (hEq.symm.le)
    exact htInj (h1.antisymm h2)
  have hInf : (Set.Iic (IdealCompletion.principal tAll)).Infinite :=
    Set.infinite_of_injective_forall_mem hPrinInj fun n₀ ↦
      IdealCompletion.principal_mono (htLe n₀)
  have hcCompact : IsCompactElement (e'.symm (IdealCompletion.principal tAll)) :=
    (IdealCompletion.isCompact_principal tAll).map_orderIso e'.symm
  have hFinC : (Set.Iic (e'.symm (IdealCompletion.principal tAll))).Finite :=
    Costrategy.finite_Iic_of_isCompact hcCompact
  have hImgEq : e' '' Set.Iic (e'.symm (IdealCompletion.principal tAll)) =
      Set.Iic (IdealCompletion.principal tAll) := by
    ext I
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      have h := e'.monotone hσ
      rwa [e'.apply_symm_apply] at h
    · intro hI
      refine ⟨e'.symm I, ?_, e'.apply_symm_apply I⟩
      exact e'.symm.monotone hI
  have hFin : (Set.Iic (IdealCompletion.principal tAll)).Finite :=
    hImgEq ▸ hFinC.image e'
  exact hInf hFin

/-- Concrete counterexample to literal Theorem `\ref{thm:idealstrat}` on `readnatSig`
(`main.tex:419-424`) with $X = \mathbf{1}$. -/
theorem not_nonempty_orderIso_readnat_punit :
    ¬ Nonempty (Costrategy readnatSig.{u} PUnit.{u + 1} ≃o
      Order.Ideal (PartialTerm readnatSig.{u} (Flat PUnit.{u + 1}))) :=
  fun ⟨e⟩ ↦ (@isEmpty_orderIso_costrategy_idealTerm_of_infinite_arity
    readnatSig.{u} PUnit.{u + 1} PUnit.unit (inferInstanceAs (Infinite (ULift ℕ)))).false e

/-- Concrete counterexample to literal Theorem `\ref{thm:idealstrat}` on `readnatSig`
(`main.tex:419-424`) with $X = \varnothing$. -/
theorem not_nonempty_orderIso_readnat_pempty :
    ¬ Nonempty (Costrategy readnatSig.{u} PEmpty.{u + 1} ≃o
      Order.Ideal (PartialTerm readnatSig.{u} (Flat PEmpty.{u + 1}))) :=
  fun ⟨e⟩ ↦ (@isEmpty_orderIso_costrategy_idealTerm_of_infinite_arity
    readnatSig.{u} PEmpty.{u + 1} PUnit.unit (inferInstanceAs (Infinite (ULift ℕ)))).false e

/-! ### Part B: Sharp Finitary Repair of Theorem `\ref{thm:idealstrat}` (`main.tex:1433-1473`) -/

private lemma directedOn_exists_upper_bound_finset {P : Type u} [PartialOrder P]
    {S : Set P} (hne : S.Nonempty) (hS : DirectedOn (· ≤ ·) S)
    {ι : Type u} (s : Finset ι) (w : ι → P) (hw : ∀ i ∈ s, w i ∈ S) :
    ∃ u ∈ S, ∀ i ∈ s, w i ≤ u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, hu, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a s ha ih =>
    obtain ⟨u₁, hu₁S, hu₁⟩ := ih fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have haS : w a ∈ S := hw a (Finset.mem_insert_self a s)
    obtain ⟨u, huS, h1, h2⟩ := hS (w a) haS u₁ hu₁S
    refine ⟨u, huS, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact h1
    · exact (hu₁ i his).trans h2

namespace IdealTerm

variable {E : EffectSignature.{u}} {X : Type u}

/-- Return ideal ${\downarrow} \underline{x} \in \mathcal{I} E^*(X_\bot)$ (`main.tex:1455`). -/
@[expose]
def singleRet (x : X) : IdealTerm E X :=
  IdealCompletion.principal (PartialTerm.ret (Lifted.up ⟨x⟩))

lemma mem_singleRet_iff {x : X} {t : PartialTerm E (Flat X)} :
    t ∈ singleRet (E := E) x ↔ t ≤ PartialTerm.ret (Lifted.up ⟨x⟩) :=
  Iff.rfl

lemma ret_mem_singleRet (x : X) :
    PartialTerm.ret (E := E) (Lifted.up ⟨x⟩) ∈ singleRet (E := E) x :=
  mem_singleRet_iff.mpr le_rfl

lemma mem_bot_iff {t : PartialTerm E (Flat X)} :
    t ∈ (⊥ : IdealTerm E X) ↔ t ≤ (⊥ : PartialTerm E (Flat X)) :=
  Iff.rfl

/-- Operation ideal $\hat{c}^E_X(\underline{m}\langle I_n \rangle) \in \mathcal{I} E^*(X_\bot)$
(`main.tex:1450-1454`). -/
@[expose]
def mkOp (m : E.A) (f : E.B m → IdealTerm E X) : IdealTerm E X where
  toIdeal :=
    { carrier := {t | t = ⊥ ∨ ∃ k : E.B m → PartialTerm E (Flat X),
        t = PartialTerm.op m k ∧ ∀ n, k n ∈ f n}
      lower' := fun t s hle ht ↦ by
        rcases ht with rfl | ⟨k, rfl, hk⟩
        · exact Or.inl (le_bot_iff.mp hle)
        · rcases s with ⟨u⟩
          cases hle with
          | bot _ => exact Or.inl rfl
          | op hk' => exact Or.inr ⟨fun n ↦ ⟨_⟩, rfl, fun n ↦ (f n).toIdeal.lower (hk' n) (hk n)⟩
      nonempty' := ⟨⊥, Or.inl rfl⟩
      directed' := fun t₁ ht₁ t₂ ht₂ ↦ by
        rcases ht₁ with rfl | ⟨k₁, rfl, hk₁⟩
        · exact ⟨t₂, ht₂, bot_le, le_rfl⟩
        · rcases ht₂ with rfl | ⟨k₂, rfl, hk₂⟩
          · exact ⟨PartialTerm.op m k₁, Or.inr ⟨k₁, rfl, hk₁⟩, le_rfl, bot_le⟩
          · have hEx : ∀ n, ∃ u ∈ f n, k₁ n ≤ u ∧ k₂ n ≤ u :=
              fun n ↦ (f n).toIdeal.directed (k₁ n) (hk₁ n) (k₂ n) (hk₂ n)
            let g : E.B m → PartialTerm E (Flat X) := fun n ↦ Classical.choose (hEx n)
            have hg : ∀ n, g n ∈ f n ∧ k₁ n ≤ g n ∧ k₂ n ≤ g n :=
              fun n ↦ Classical.choose_spec (hEx n)
            exact ⟨PartialTerm.op m g, Or.inr ⟨g, rfl, fun n ↦ (hg n).1⟩,
              PartialTerm.TermLe.op fun n ↦ (hg n).2.1,
              PartialTerm.TermLe.op fun n ↦ (hg n).2.2⟩ }

lemma mem_mkOp_iff {m : E.A} {f : E.B m → IdealTerm E X} {t : PartialTerm E (Flat X)} :
    t ∈ mkOp m f ↔ t = ⊥ ∨ ∃ k : E.B m → PartialTerm E (Flat X),
      t = PartialTerm.op m k ∧ ∀ n, k n ∈ f n :=
  Iff.rfl

lemma op_bot_mem_mkOp (m : E.A) (f : E.B m → IdealTerm E X) :
    PartialTerm.op m (fun _ ↦ ⊥) ∈ mkOp m f :=
  Or.inr ⟨fun _ ↦ ⊥, rfl, fun n ↦ IdealCompletion.bot_mem (f n)⟩

/-- Exact formula for $\hat{c}^E_X$ on principal ideals (`main.tex:1450-1454`):
$\hat{c}^E_X(\underline{m}\langle {\downarrow} t_n \rangle) = {\downarrow}\underline{m}(t_n)$. -/
theorem mkOp_principal (m : E.A) (k : E.B m → PartialTerm E (Flat X)) :
    mkOp m (fun n ↦ IdealCompletion.principal (k n)) =
      IdealCompletion.principal (PartialTerm.op m k) := by
  ext t
  change t ∈ mkOp m _ ↔ t ≤ PartialTerm.op m k
  constructor
  · rintro (rfl | ⟨k', rfl, hk'⟩)
    · exact bot_le
    · exact PartialTerm.TermLe.op hk'
  · intro hle
    rcases t with ⟨u⟩
    cases hle with
    | bot _ => exact Or.inl rfl
    | op hk' => exact Or.inr ⟨fun n ↦ ⟨_⟩, rfl, hk'⟩

lemma mkOp_mono {m : E.A} {f g : E.B m → IdealTerm E X} (h : ∀ n, f n ≤ g n) :
    mkOp m f ≤ mkOp m g := by
  intro t ht
  rcases ht with rfl | ⟨k, rfl, hk⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨k, rfl, fun n ↦ h n (hk n)⟩

/-- Coordinate projection $\{ u \mid \underline{m}(k) \in J,\, k_n = u \} \cup \{\underline{\bot}\}$
extracting the $n$-th sub-ideal of an operation ideal $J$ (`main.tex:1463-1465`). -/
@[expose]
def proj (J : IdealTerm E X) (m : E.A) (n : E.B m) : IdealTerm E X where
  toIdeal :=
    { carrier := {u | u = ⊥ ∨ ∃ k : E.B m → PartialTerm E (Flat X),
        PartialTerm.op m k ∈ J ∧ k n = u}
      lower' := fun u v hle hu ↦ by
        rcases hu with rfl | ⟨k, hkJ, rfl⟩
        · exact Or.inl (le_bot_iff.mp hle)
        · classical
          let k' : E.B m → PartialTerm E (Flat X) := fun i ↦ if i = n then v else k i
          have hk'le : PartialTerm.op m k' ≤ PartialTerm.op m k := by
            apply PartialTerm.TermLe.op
            intro i
            change (if i = n then v else k i) ≤ k i
            split_ifs with hi
            · subst hi; exact hle
            · exact le_rfl
          refine Or.inr ⟨k', J.toIdeal.lower hk'le hkJ, ?_⟩
          change (if n = n then v else k n) = v
          rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      nonempty' := ⟨⊥, Or.inl rfl⟩
      directed' := fun u₁ hu₁ u₂ hu₂ ↦ by
        rcases hu₁ with rfl | ⟨k₁, hk₁J, rfl⟩
        · exact ⟨u₂, hu₂, bot_le, le_rfl⟩
        · rcases hu₂ with rfl | ⟨k₂, hk₂J, rfl⟩
          · exact ⟨k₁ n, Or.inr ⟨k₁, hk₁J, rfl⟩, le_rfl, bot_le⟩
          · obtain ⟨t, htJ, h1, h2⟩ := J.toIdeal.directed _ hk₁J _ hk₂J
            rcases t with ⟨u⟩
            cases h1 with
            | op h1' =>
              cases h2 with
              | op h2' =>
                refine ⟨⟨_⟩, Or.inr ⟨fun i ↦ ⟨_⟩, htJ, rfl⟩, h1' n, h2' n⟩ }

lemma proj_mkOp (m : E.A) (f : E.B m → IdealTerm E X) (n : E.B m) :
    proj (mkOp m f) m n = f n := by
  ext u
  constructor
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact IdealCompletion.bot_mem (f n)
    · rcases hk with hbot | ⟨k', hEq, hk'⟩
      · exact (PartialTerm.op_ne_bot m k hbot).elim
      · have htail := PartialTerm.op_inj_tail hEq n
        rw [htail]
        exact hk' n
  · intro hu
    classical
    let k : E.B m → PartialTerm E (Flat X) := fun i ↦ if i = n then u else ⊥
    have hk : PartialTerm.op m k ∈ mkOp m f := by
      refine Or.inr ⟨k, rfl, fun i ↦ ?_⟩
      change (if i = n then u else ⊥) ∈ f i
      split_ifs with hi
      · subst hi; exact hu
      · exact IdealCompletion.bot_mem (f i)
    refine Or.inr ⟨k, hk, ?_⟩
    change (if n = n then u else ⊥) = u
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

/-- Exact formula for $\hat{d}^E_X$ projection on a principal operation ideal
(`main.tex:1463-1465`). -/
theorem proj_principal_op (m : E.A) (k : E.B m → PartialTerm E (Flat X)) (n : E.B m) :
    proj (IdealCompletion.principal (PartialTerm.op m k)) m n =
      IdealCompletion.principal (k n) := by
  rw [← mkOp_principal, proj_mkOp]

lemma mkOp_le_mkOp_iff {m : E.A} {f g : E.B m → IdealTerm E X} :
    mkOp m f ≤ mkOp m g ↔ ∀ n, f n ≤ g n := by
  constructor
  · intro hle n u hu
    rw [← proj_mkOp m f n] at hu
    rw [← proj_mkOp m g n]
    rcases hu with rfl | ⟨k, hk, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨k, hle hk, rfl⟩
  · exact mkOp_mono

lemma ret_unique {J : IdealTerm E X} {x₁ x₂ : X}
    (h₁ : PartialTerm.ret (E := E) (Lifted.up ⟨x₁⟩) ∈ J)
    (h₂ : PartialTerm.ret (E := E) (Lifted.up ⟨x₂⟩) ∈ J) : x₁ = x₂ := by
  obtain ⟨⟨u⟩, _, hu₁, hu₂⟩ := J.toIdeal.directed _ h₁ _ h₂
  cases hu₁ with
  | var hv₁ =>
    cases hu₂ with
    | var hv₂ =>
      cases hv₁ with
      | up h1 =>
        cases hv₂ with
        | up h2 =>
          have hEq : (⟨x₁⟩ : DiscreteOrder X) = ⟨x₂⟩ := h1.trans h2.symm
          exact congrArg DiscreteOrder.val hEq

lemma op_unique {J : IdealTerm E X} {m₁ m₂ : E.A}
    {k₁ : E.B m₁ → PartialTerm E (Flat X)} {k₂ : E.B m₂ → PartialTerm E (Flat X)}
    (h₁ : PartialTerm.op m₁ k₁ ∈ J) (h₂ : PartialTerm.op m₂ k₂ ∈ J) : m₁ = m₂ := by
  obtain ⟨⟨u⟩, _, hu₁, hu₂⟩ := J.toIdeal.directed _ h₁ _ h₂
  cases hu₁ with
  | op _ =>
    cases hu₂ with
    | op _ => rfl

lemma not_ret_and_op {J : IdealTerm E X} {x : X} {m : E.A}
    {k : E.B m → PartialTerm E (Flat X)}
    (hx : PartialTerm.ret (E := E) (Lifted.up ⟨x⟩) ∈ J)
    (hm : PartialTerm.op m k ∈ J) : False := by
  obtain ⟨⟨u⟩, _, hu₁, hu₂⟩ := J.toIdeal.directed _ hx _ hm
  cases hu₁ with
  | var _ => cases hu₂

lemma eq_singleRet_of_ret_mem {J : IdealTerm E X} {x : X}
    (hx : PartialTerm.ret (E := E) (Lifted.up ⟨x⟩) ∈ J) : J = singleRet x := by
  ext t
  change t ∈ J ↔ t ≤ PartialTerm.ret (Lifted.up ⟨x⟩)
  constructor
  · intro ht
    rcases t with ⟨u⟩
    cases u with
    | pure v =>
      cases v with
      | bot => exact bot_le
      | up y =>
        have hEq : y.val = x := ret_unique ht hx
        have hEq' : y = ⟨x⟩ := DiscreteOrder.ext hEq
        subst hEq'
        exact le_rfl
    | liftBind m k =>
      exact (not_ret_and_op hx (k := fun n ↦ ⟨k n⟩) ht).elim
  · intro hle
    exact J.toIdeal.lower hle hx

/-- Key finitary-arity lemma: when $\mathsf{ar}(m)$ is finite and $J$ contains some
$\underline{m}$-headed term, $J$ is completely reconstructed from its coordinate projections. -/
theorem eq_mkOp_proj_of_op_mem {J : IdealTerm E X} {m : E.A} (hfin : Finite (E.B m))
    {k₀ : E.B m → PartialTerm E (Flat X)} (hm : PartialTerm.op m k₀ ∈ J) :
    J = mkOp m (fun n ↦ proj J m n) := by
  ext t
  constructor
  · intro ht
    rcases t with ⟨u⟩
    cases u with
    | pure v =>
      cases v with
      | bot => exact Or.inl rfl
      | up x => exact (not_ret_and_op ht hm).elim
    | liftBind m' k' =>
      have hEq : m' = m := op_unique (k₁ := fun n ↦ ⟨k' n⟩) ht hm
      subst hEq
      exact Or.inr ⟨fun n ↦ ⟨k' n⟩, rfl, fun n ↦ Or.inr ⟨fun i ↦ ⟨k' i⟩, ht, rfl⟩⟩
  · rintro (rfl | ⟨k, rfl, hk⟩)
    · exact IdealCompletion.bot_mem J
    · have hWit : ∀ n : E.B m, ∃ g : E.B m → PartialTerm E (Flat X),
          PartialTerm.op m g ∈ J ∧ k n ≤ g n := by
        intro n
        rcases hk n with hbot | ⟨g, hgJ, hgn⟩
        · exact ⟨k₀, hm, hbot.symm ▸ bot_le⟩
        · exact ⟨g, hgJ, hgn.symm.le⟩
      let w : E.B m → PartialTerm E (Flat X) := fun n ↦ PartialTerm.op m (Classical.choose (hWit n))
      have hwJ : ∀ n, w n ∈ J := fun n ↦ (Classical.choose_spec (hWit n)).1
      have hwLe : ∀ n, k n ≤ Classical.choose (hWit n) n :=
        fun n ↦ (Classical.choose_spec (hWit n)).2
      let s : Finset (E.B m) := (@Set.finite_univ (E.B m) hfin).toFinset
      obtain ⟨u, huJ, huBound⟩ := directedOn_exists_upper_bound_finset
        ⟨PartialTerm.op m k₀, hm⟩ J.toIdeal.directed s w fun n _ ↦ hwJ n
      obtain ⟨v, hvJ, hvu, hv0⟩ := J.toIdeal.directed u huJ (PartialTerm.op m k₀) hm
      rcases v with ⟨vTerm⟩
      cases hv0 with
      | @op _ _ k₂ _ =>
        have hkle : PartialTerm.op m k ≤ ⟨PFunctor.FreeM.liftBind m k₂⟩ := by
          apply PartialTerm.TermLe.op
          intro n
          have hn : w n ≤ ⟨PFunctor.FreeM.liftBind m k₂⟩ :=
            (huBound n ((Set.Finite.mem_toFinset _).mpr trivial)).trans hvu
          cases hn with
          | op hn' => exact (hwLe n).trans (hn' n)
        exact J.toIdeal.lower hkle hvJ

/-- Underlying function of $[\hat{c}^E_X, \hat{\eta}^E_X] :
\hat{E}\mathcal{I} E^*(X_\bot) \oplus X_\bot \to \mathcal{I} E^*(X_\bot)$ (`main.tex:1444-1456`).
-/
@[expose]
def algFun (E : EffectSignature.{u}) (X : Type u) :
    sigPlusDCPOObj E X (toPointedDCPO E X) → IdealTerm E X
  | .bot => ⊥
  | .inl .bot ha => (ha rfl).elim
  | .inl (.inl _ .bot hx) _ => (hx rfl).elim
  | .inl (.inl m (.up g) _) _ => mkOp m g.apply
  | .inr .bot hb => (hb rfl).elim
  | .inr (.up x) _ => singleRet x.val

/-- Underlying function of $\hat{d}^E_X : \mathcal{I} E^*(X_\bot) \to
\hat{E}\mathcal{I} E^*(X_\bot) \oplus X_\bot$ (`main.tex:1457-1468`). -/
@[expose]
noncomputable def coalgFun (E : EffectSignature.{u}) (X : Type u) (J : IdealTerm E X) :
    sigPlusDCPOObj E X (toPointedDCPO E X) := by
  classical
  exact if hm : ∃ m : E.A, ∃ k : E.B m → PartialTerm E (Flat X), PartialTerm.op m k ∈ J then
    let m := Classical.choose hm
    CoalescedBinSum.inl
      (CoalescedSum.inl m (Lifted.up (PiObj.mk fun n ↦ proj J m n)) (Lifted.up_ne_bot _))
      (fun h ↦ by cases h)
  else if hx : ∃ x : X, PartialTerm.ret (E := E) (Lifted.up ⟨x⟩) ∈ J then
    let x := Classical.choose hx
    CoalescedBinSum.inr (Lifted.up (DiscreteOrder.mk x)) (Lifted.up_ne_bot _)
  else CoalescedBinSum.bot

lemma coalgFun_bot (E : EffectSignature.{u}) (X : Type u) :
    coalgFun E X ⊥ = CoalescedBinSum.bot := by
  classical
  unfold coalgFun
  have hnom : ¬ ∃ m : E.A, ∃ k : E.B m → PartialTerm E (Flat X),
      PartialTerm.op m k ∈ (⊥ : IdealTerm E X) := by
    rintro ⟨m, k, hle⟩
    exact PartialTerm.op_ne_bot m k (le_bot_iff.mp hle)
  have hnox : ¬ ∃ x : X, PartialTerm.ret (E := E) (Lifted.up ⟨x⟩) ∈ (⊥ : IdealTerm E X) := by
    rintro ⟨x, hle⟩
    have hEq : PartialTerm.ret (E := E) (Lifted.up (DiscreteOrder.mk x)) = ⊥ :=
      le_bot_iff.mp hle
    exact Lifted.up_ne_bot (DiscreteOrder.mk x) (PartialTerm.ret_inj hEq)
  rw [dite_eq_right_of_eq_false (eq_false hnom), dite_eq_right_of_eq_false (eq_false hnox)]

lemma coalgFun_singleRet (E : EffectSignature.{u}) (X : Type u) (x : X) :
    coalgFun E X (singleRet x) = CoalescedBinSum.inr (Lifted.up ⟨x⟩) (Lifted.up_ne_bot _) := by
  classical
  unfold coalgFun
  have hnom : ¬ ∃ m : E.A, ∃ k : E.B m → PartialTerm E (Flat X),
      PartialTerm.op m k ∈ singleRet (E := E) x := by
    rintro ⟨m, k, hle⟩
    cases hle
  have hex : ∃ y : X, PartialTerm.ret (E := E) (Lifted.up ⟨y⟩) ∈ singleRet (E := E) x :=
    ⟨x, ret_mem_singleRet x⟩
  rw [dite_eq_right_of_eq_false (eq_false hnom), dite_eq_left_of_eq_true (eq_true hex)]
  have hEq : Classical.choose hex = x :=
    ret_unique (Classical.choose_spec hex) (ret_mem_singleRet x)
  simp only [hEq]

lemma coalgFun_mkOp (E : EffectSignature.{u}) (X : Type u)
    (m : E.A) (f : E.B m → IdealTerm E X) :
    coalgFun E X (mkOp m f) =
      CoalescedBinSum.inl
        (CoalescedSum.inl m (Lifted.up ⟨f⟩) (Lifted.up_ne_bot _))
        (fun h ↦ by cases h) := by
  classical
  unfold coalgFun
  have hex : ∃ m' : E.A, ∃ k : E.B m' → PartialTerm E (Flat X),
      PartialTerm.op m' k ∈ mkOp m f :=
    ⟨m, fun _ ↦ ⊥, op_bot_mem_mkOp m f⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  dsimp only []
  have hEq : Classical.choose hex = m := by
    obtain ⟨k, hk⟩ := Classical.choose_spec hex
    exact op_unique hk (op_bot_mem_mkOp m f)
  have haux : ∀ (m' : E.A) (hm' : m' = m)
      (h₁ : Lifted.up (PiObj.mk fun n ↦ proj (mkOp m f) m' n) ≠
        (⊥ : PointedDCPO.lift (PointedDCPO.pi fun _ : E.B m' ↦ toPointedDCPO E X)))
      (h₂ : (CoalescedSum.inl m'
        (Lifted.up (PiObj.mk fun n ↦ proj (mkOp m f) m' n)) h₁ :
        sigDCPOObj E (toPointedDCPO E X)) ≠ ⊥),
      (CoalescedBinSum.inl
        (CoalescedSum.inl m' (Lifted.up (PiObj.mk fun n ↦ proj (mkOp m f) m' n)) h₁)
        h₂ : sigPlusDCPOObj E X (toPointedDCPO E X)) =
      CoalescedBinSum.inl
        (CoalescedSum.inl m (Lifted.up (PiObj.mk f)) (Lifted.up_ne_bot _))
        (fun h ↦ by cases h) := by
    rintro m rfl _ _
    have hproj : (fun n ↦ proj (mkOp m f) m n) = f :=
      funext fun n ↦ proj_mkOp m f n
    simp only [hproj]
  exact haux _ hEq _ _

/-- Exact formula for $\hat{d}^E_X({\downarrow}\underline{m}(t_n)) =
\underline{m}\langle {\downarrow} t_n \rangle$ (`main.tex:1463-1465`). -/
theorem coalgFun_principal_op (E : EffectSignature.{u}) (X : Type u)
    (m : E.A) (k : E.B m → PartialTerm E (Flat X)) :
    coalgFun E X (IdealCompletion.principal (PartialTerm.op m k)) =
      CoalescedBinSum.inl
        (CoalescedSum.inl m (Lifted.up ⟨fun n ↦ IdealCompletion.principal (k n)⟩)
          (Lifted.up_ne_bot _))
        (fun h ↦ by cases h) := by
  rw [← mkOp_principal, coalgFun_mkOp]

/-- Exact formula for $\hat{d}^E_X({\downarrow}\underline{x}) = \underline{x}$
(`main.tex:1466-1467`). -/
theorem coalgFun_principal_ret (E : EffectSignature.{u}) (X : Type u) (x : X) :
    coalgFun E X (IdealCompletion.principal (PartialTerm.ret (Lifted.up ⟨x⟩))) =
      CoalescedBinSum.inr (Lifted.up ⟨x⟩) (Lifted.up_ne_bot _) :=
  coalgFun_singleRet E X x

/-- Order isomorphism $\hat{E}\mathcal{I} E^*(X_\bot) \oplus X_\bot \simeq_o
\mathcal{I} E^*(X_\bot)$ for every finitary effect signature $E$ (`main.tex:1469-1471`). -/
@[expose]
noncomputable def orderIso (E : EffectSignature.{u}) (X : Type u)
    [∀ m : E.A, Finite (E.B m)] :
    (sigPlusDCPOFunctor E X).obj (toPointedDCPO E X) ≃o toPointedDCPO E X where
  toFun := algFun E X
  invFun := coalgFun E X
  left_inv z := by
    cases z with
    | bot => exact coalgFun_bot E X
    | inl a ha =>
      cases a with
      | bot => exact (ha rfl).elim
      | inl m x hx =>
        cases x with
        | bot => exact (hx rfl).elim
        | up g => exact coalgFun_mkOp E X m g.apply
    | inr b hb =>
      cases b with
      | bot => exact (hb rfl).elim
      | up x => exact coalgFun_singleRet E X x.val
  right_inv J := by
    classical
    unfold coalgFun
    by_cases hm : ∃ m : E.A, ∃ k : E.B m → PartialTerm E (Flat X), PartialTerm.op m k ∈ J
    · rw [dite_eq_left_of_eq_true (eq_true hm)]
      obtain ⟨k, hk⟩ := Classical.choose_spec hm
      exact (eq_mkOp_proj_of_op_mem (inferInstance : Finite (E.B _)) hk).symm
    · rw [dite_eq_right_of_eq_false (eq_false hm)]
      by_cases hx : ∃ x : X, PartialTerm.ret (E := E) (Lifted.up ⟨x⟩) ∈ J
      · rw [dite_eq_left_of_eq_true (eq_true hx)]
        exact (eq_singleRet_of_ret_mem (Classical.choose_spec hx)).symm
      · rw [dite_eq_right_of_eq_false (eq_false hx)]
        symm
        change J = ⊥
        ext t
        change t ∈ J ↔ t ≤ (⊥ : PartialTerm E (Flat X))
        constructor
        · intro ht
          rcases t with ⟨u⟩
          cases u with
          | pure v =>
            cases v with
            | bot => exact le_rfl
            | up x => exact (hx ⟨x.val, ht⟩).elim
          | liftBind m k =>
            exact (hm ⟨m, fun n ↦ ⟨k n⟩, ht⟩).elim
        · intro hle
          exact J.toIdeal.lower hle (IdealCompletion.bot_mem J)
  map_rel_iff' {z₁ z₂} := by
    change algFun E X z₁ ≤ algFun E X z₂ ↔ z₁ ≤ z₂
    cases z₁ with
    | bot =>
      simp only [algFun, bot_le, true_iff]
      exact CoalescedBinSum.Le.bot _
    | inl a₁ ha₁ =>
      cases a₁ with
      | bot => exact (ha₁ rfl).elim
      | inl m₁ x₁ hx₁ =>
        cases x₁ with
        | bot => exact (hx₁ rfl).elim
        | up g₁ =>
          cases z₂ with
          | bot =>
            constructor
            · intro h
              have hmem : PartialTerm.op m₁ (fun _ ↦ ⊥) ≤ (⊥ : PartialTerm E (Flat X)) :=
                mem_bot_iff.mp (h (op_bot_mem_mkOp m₁ g₁.apply))
              exact (PartialTerm.op_ne_bot m₁ _ (le_bot_iff.mp hmem)).elim
            · intro h; cases h
          | inl a₂ ha₂ =>
            cases a₂ with
            | bot => exact (ha₂ rfl).elim
            | inl m₂ x₂ hx₂ =>
              cases x₂ with
              | bot => exact (hx₂ rfl).elim
              | up g₂ =>
                constructor
                · intro h
                  have hm : m₁ = m₂ :=
                    op_unique (h (op_bot_mem_mkOp m₁ g₁.apply)) (op_bot_mem_mkOp m₂ g₂.apply)
                  subst hm
                  exact CoalescedBinSum.Le.inl
                    (CoalescedSum.Le.inl (Lifted.Le.up (mkOp_le_mkOp_iff.mp h)))
                · intro h
                  cases h with
                  | inl h1 =>
                    cases h1 with
                    | inl h2 =>
                      cases h2 with
                      | up h3 => exact mkOp_mono h3
          | inr b₂ hb₂ =>
            cases b₂ with
            | bot => exact (hb₂ rfl).elim
            | up x₂ =>
              constructor
              · intro h
                have hmem : PartialTerm.op m₁ (fun _ ↦ ⊥) ∈ singleRet (E := E) x₂.val :=
                  h (op_bot_mem_mkOp m₁ g₁.apply)
                cases hmem
              · intro h; cases h
    | inr b₁ hb₁ =>
      cases b₁ with
      | bot => exact (hb₁ rfl).elim
      | up x₁ =>
        cases z₂ with
        | bot =>
          constructor
          · intro h
            have hmem : PartialTerm.ret (E := E) (Lifted.up x₁) ≤ (⊥ : PartialTerm E (Flat X)) :=
              mem_bot_iff.mp (h (ret_mem_singleRet x₁.val))
            exact (Lifted.up_ne_bot x₁ (PartialTerm.ret_inj (le_bot_iff.mp hmem))).elim
          · intro h; cases h
        | inl a₂ ha₂ =>
          cases a₂ with
          | bot => exact (ha₂ rfl).elim
          | inl m₂ x₂ hx₂ =>
            cases x₂ with
            | bot => exact (hx₂ rfl).elim
            | up g₂ =>
              constructor
              · intro h
                have hmem : PartialTerm.ret (E := E) (Lifted.up x₁) ∈ mkOp m₂ g₂.apply :=
                  h (ret_mem_singleRet x₁.val)
                exact (not_ret_and_op hmem (op_bot_mem_mkOp m₂ g₂.apply)).elim
              · intro h; cases h
        | inr b₂ hb₂ =>
          cases b₂ with
          | bot => exact (hb₂ rfl).elim
          | up x₂ =>
            constructor
            · intro h
              have hmem : PartialTerm.ret (E := E) (Lifted.up x₁) ∈ singleRet (E := E) x₂.val :=
                h (ret_mem_singleRet x₁.val)
              have hEq : x₁.val = x₂.val := ret_unique hmem (ret_mem_singleRet x₂.val)
              have hEq' : x₁ = x₂ := DiscreteOrder.ext hEq
              subst hEq'
              exact CoalescedBinSum.Le.inr (Lifted.Le.up le_rfl)
            · intro h
              cases h with
              | inr h1 =>
                cases h1 with
                | up h2 =>
                  have hEq : x₁ = x₂ := h2
                  subst hEq
                  exact le_rfl

/-- Every partial term over a finitary effect signature stabilizes under finite-depth
truncation. -/
theorem exists_trunc_eq (hfin : ∀ m : E.A, Finite (E.B m)) (t : PartialTerm E (Flat X)) :
    ∃ k : ℕ, PartialTerm.trunc k t = t := by
  refine PartialTerm.inductionOn (motive := fun t ↦ ∃ k : ℕ, PartialTerm.trunc k t = t)
    (fun _ ↦ ⟨1, rfl⟩) (fun m k ih ↦ ?_) t
  let f : E.B m → ℕ := fun n ↦ Classical.choose (ih n)
  let s : Finset (E.B m) := (@Set.finite_univ (E.B m) (hfin m)).toFinset
  let K : ℕ := s.sup f
  refine ⟨K + 1, ?_⟩
  rw [PartialTerm.trunc_succ_op]
  congr 1
  funext n
  have hle : f n ≤ K := Finset.le_sup (f := f) ((Set.Finite.mem_toFinset _).mpr trivial)
  have h1 : PartialTerm.trunc K (k n) ≤ k n := PartialTerm.trunc_le_self K (k n)
  have h2 : k n ≤ PartialTerm.trunc K (k n) :=
    (Classical.choose_spec (ih n)).symm.le.trans (PartialTerm.trunc_mono_left hle (k n))
  exact h1.antisymm h2

/-- Depth-$k$ truncation of an ideal in $\mathcal{I} E^*(X_\bot)$: the downward closure of
$\{ \mathrm{trunc}_k(t) \mid t \in J \}$. -/
@[expose]
def trunc (k : ℕ) (J : IdealTerm E X) : IdealTerm E X where
  toIdeal :=
    { carrier := {u | ∃ t ∈ J, u ≤ PartialTerm.trunc k t}
      lower' := fun _ _ hle ⟨t, htJ, hu⟩ ↦ ⟨t, htJ, hle.trans hu⟩
      nonempty' := ⟨⊥, ⊥, IdealCompletion.bot_mem J, bot_le⟩
      directed' := fun _ ⟨t₁, ht₁J, hu₁⟩ _ ⟨t₂, ht₂J, hu₂⟩ ↦ by
        obtain ⟨t, htJ, h1, h2⟩ := J.toIdeal.directed t₁ ht₁J t₂ ht₂J
        exact ⟨PartialTerm.trunc k t, ⟨t, htJ, le_rfl⟩,
          hu₁.trans (PartialTerm.trunc_mono_right k h1),
          hu₂.trans (PartialTerm.trunc_mono_right k h2)⟩ }

lemma trunc_zero (J : IdealTerm E X) : trunc 0 J = ⊥ := by
  ext u
  constructor
  · rintro ⟨_, _, hu⟩
    exact hu
  · intro hu
    exact ⟨⊥, IdealCompletion.bot_mem J, hu⟩

lemma trunc_bot (k : ℕ) : trunc k (⊥ : IdealTerm E X) = ⊥ := by
  ext u
  constructor
  · rintro ⟨t, ht, hu⟩
    exact hu.trans ((PartialTerm.trunc_le_self k t).trans ht)
  · intro hu
    exact ⟨⊥, IdealCompletion.bot_mem ⊥, hu.trans bot_le⟩

lemma trunc_succ_singleRet (k : ℕ) (x : X) :
    trunc (k + 1) (singleRet (E := E) x) = singleRet x := by
  ext u
  constructor
  · rintro ⟨t, ht, hu⟩
    exact hu.trans ((PartialTerm.trunc_le_self (k + 1) t).trans ht)
  · intro hu
    exact ⟨PartialTerm.ret (Lifted.up ⟨x⟩), ret_mem_singleRet x, hu⟩

lemma trunc_succ_mkOp (k : ℕ) (m : E.A) (f : E.B m → IdealTerm E X) :
    trunc (k + 1) (mkOp m f) = mkOp m (fun n ↦ trunc k (f n)) := by
  ext u
  constructor
  · rintro ⟨t, ht, hu⟩
    rcases ht with rfl | ⟨g, rfl, hg⟩
    · exact Or.inl (le_bot_iff.mp hu)
    · rw [PartialTerm.trunc_succ_op] at hu
      rcases u with ⟨uTerm⟩
      cases hu with
      | bot _ => exact Or.inl rfl
      | op hu' => exact Or.inr ⟨fun n ↦ ⟨_⟩, rfl, fun n ↦ ⟨g n, hg n, hu' n⟩⟩
  · rintro (rfl | ⟨g, rfl, hg⟩)
    · exact ⟨⊥, Or.inl rfl, bot_le⟩
    · let h : E.B m → PartialTerm E (Flat X) := fun n ↦ Classical.choose (hg n)
      have hh : ∀ n, h n ∈ f n ∧ g n ≤ PartialTerm.trunc k (h n) :=
        fun n ↦ Classical.choose_spec (hg n)
      refine ⟨PartialTerm.op m h, Or.inr ⟨h, rfl, fun n ↦ (hh n).1⟩, ?_⟩
      rw [PartialTerm.trunc_succ_op]
      exact PartialTerm.TermLe.op fun n ↦ (hh n).2

lemma trunc_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (J : IdealTerm E X) :
    trunc k₁ J ≤ trunc k₂ J :=
  fun _ ⟨t, htJ, hu⟩ ↦ ⟨t, htJ, hu.trans (PartialTerm.trunc_mono_left hk t)⟩

lemma trunc_mono_right (k : ℕ) {J₁ J₂ : IdealTerm E X} (h : J₁ ≤ J₂) :
    trunc k J₁ ≤ trunc k J₂ :=
  fun _ ⟨t, htJ, hu⟩ ↦ ⟨t, h htJ, hu⟩

/-- Depth-$k$ ideal truncation as a morphism in $\mathbf{DCPO}_{\bot!}$. -/
@[expose]
noncomputable def truncHom (E : EffectSignature.{u}) (X : Type u) (k : ℕ) :
    toPointedDCPO E X ⟶ toPointedDCPO E X where
  toFun := trunc k
  map_bot' := trunc_bot k
  scottContinuous' := by
    rw [CompletePartialOrder.scottContinuous]
    intro D hne hD
    refine ⟨?_, ?_⟩
    · rintro _ ⟨J, hJD, rfl⟩
      exact trunc_mono_right k (hD.le_sSup hJD)
    · intro K hK u ⟨t, htSup, hu⟩
      obtain ⟨J, hJD, htJ⟩ := (IdealCompletion.mem_sSup_iff hne hD t).mp htSup
      exact hK ⟨J, hJD, rfl⟩ ⟨t, htJ, hu⟩

/-- Every ideal over a finitary signature is the directed supremum of its depth-$k$ truncations.
-/
theorem iSup_truncHom (E : EffectSignature.{u}) (X : Type u) [∀ m : E.A, Finite (E.B m)] :
    ⨆ k, truncHom E X k = 𝟙 (toPointedDCPO E X) := by
  have hmono : Monotone (truncHom E X) := fun _ _ hk J ↦ trunc_mono_left hk J
  apply PointedDCPO.hom_ext
  intro J
  ext t
  rw [StrictScottHom.iSup_apply hmono.directed_le J]
  have hmono' : Monotone (fun k ↦ truncHom E X k J) := fun _ _ hk ↦ trunc_mono_left hk J
  have hdir : DirectedOn (· ≤ ·) (Set.range fun k ↦ truncHom E X k J) :=
    hmono'.directed_le.directedOn_range
  change t ∈ sSup (Set.range fun k ↦ truncHom E X k J) ↔ t ∈ J
  rw [IdealCompletion.mem_sSup_iff (Set.range_nonempty _) hdir]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, u, huJ, htu⟩
    exact J.toIdeal.lower (htu.trans (PartialTerm.trunc_le_self k u)) huJ
  · intro htJ
    obtain ⟨k, hk⟩ := exists_trunc_eq (inferInstance : ∀ m : E.A, Finite (E.B m)) t
    exact ⟨trunc k J, ⟨k, rfl⟩, t, htJ, hk.symm.le⟩

end IdealTerm

/-- Canonical isomorphism $\hat{E}\mathcal{I} E^*(X_\bot) \oplus X_\bot \cong
\mathcal{I} E^*(X_\bot)$ in $\mathbf{DCPO}_{\bot!}$ for every finitary effect signature $E$. -/
@[expose]
noncomputable def idealTermIso (E : EffectSignature.{u}) (X : Type u)
    [∀ m : E.A, Finite (E.B m)] :
    (sigPlusDCPOFunctor E X).obj (IdealTerm.toPointedDCPO E X) ≅ IdealTerm.toPointedDCPO E X :=
  PointedDCPO.isoOfOrderIso (IdealTerm.orderIso E X)

/-- The algebra $\langle \mathcal{I} E^*(X_\bot), [\hat{c}^E_X, \hat{\eta}^E_X] \rangle$ for
$Y \mapsto \hat{E} Y \oplus X_\bot$ (`main.tex:1444-1456`). -/
@[expose]
noncomputable def idealTermAlg (E : EffectSignature.{u}) (X : Type u)
    [∀ m : E.A, Finite (E.B m)] :
    Endofunctor.Algebra (sigPlusDCPOFunctor E X) where
  a := IdealTerm.toPointedDCPO E X
  str := (idealTermIso E X).hom

/-- The coalgebra $\langle \mathcal{I} E^*(X_\bot), \hat{d}^E_X \rangle$ for
$Y \mapsto \hat{E} Y \oplus X_\bot$ (`main.tex:1457-1468`). -/
@[expose]
noncomputable def idealTermCoalg (E : EffectSignature.{u}) (X : Type u)
    [∀ m : E.A, Finite (E.B m)] :
    Endofunctor.Coalgebra (sigPlusDCPOFunctor E X) where
  V := IdealTerm.toPointedDCPO E X
  str := (idealTermIso E X).inv

/-- The $k$-th truncation iterate `truncIter (idealTermIso E X) k` coincides with
`IdealTerm.truncHom E X k`. -/
theorem truncIter_idealTermIso (E : EffectSignature.{u}) (X : Type u)
    [∀ m : E.A, Finite (E.B m)] (k : ℕ) :
    truncIter (idealTermIso E X) k = IdealTerm.truncHom E X k := by
  induction k with
  | zero =>
    apply PointedDCPO.hom_ext
    intro J
    exact (IdealTerm.trunc_zero J).symm
  | succ k ih =>
    apply PointedDCPO.hom_ext
    intro J
    change IdealTerm.algFun E X
        ((sigPlusDCPOFunctor E X).map (truncIter (idealTermIso E X) k)
          (IdealTerm.coalgFun E X J)) = IdealTerm.trunc (k + 1) J
    rw [ih]
    classical
    by_cases hm : ∃ m : E.A, ∃ f : E.B m → PartialTerm E (Flat X), PartialTerm.op m f ∈ J
    · obtain ⟨m, f, hfJ⟩ := hm
      have hJ : J = IdealTerm.mkOp m (fun n ↦ IdealTerm.proj J m n) :=
        IdealTerm.eq_mkOp_proj_of_op_mem (inferInstance : Finite (E.B m)) hfJ
      conv_lhs => rw [hJ, IdealTerm.coalgFun_mkOp]
      change IdealTerm.algFun E X
          (PointedDCPO.binInl _ _
            (sigDCPOMap E (IdealTerm.truncHom E X k)
              (CoalescedSum.inl m
                (Lifted.up ⟨fun n ↦ IdealTerm.proj J m n⟩)
                (Lifted.up_ne_bot _)))) = _
      rw [sigDCPOMap_inl_up, PointedDCPO.binInl_of_ne_bot _ _ (fun h ↦ by cases h)]
      change IdealTerm.mkOp m (fun n ↦ IdealTerm.trunc k (IdealTerm.proj J m n)) = _
      conv_rhs => rw [hJ, IdealTerm.trunc_succ_mkOp]
    · by_cases hx : ∃ x : X, PartialTerm.ret (E := E) (Lifted.up ⟨x⟩) ∈ J
      · obtain ⟨x, hxJ⟩ := hx
        have hJ : J = IdealTerm.singleRet x := IdealTerm.eq_singleRet_of_ret_mem hxJ
        rw [hJ, IdealTerm.coalgFun_singleRet, IdealTerm.trunc_succ_singleRet]
        change IdealTerm.algFun E X (PointedDCPO.binInr _ _ (Lifted.up ⟨x⟩)) = _
        rw [PointedDCPO.binInr_of_ne_bot _ _ (Lifted.up_ne_bot _)]
        rfl
      · have hJ : J = ⊥ := by
          ext t
          change t ∈ J ↔ t ≤ (⊥ : PartialTerm E (Flat X))
          constructor
          · intro ht
            rcases t with ⟨u⟩
            cases u with
            | pure v =>
              cases v with
              | bot => exact le_rfl
              | up x => exact (hx ⟨x.val, ht⟩).elim
            | liftBind m f => exact (hm ⟨m, fun n ↦ ⟨f n⟩, ht⟩).elim
          · intro hle
            exact J.toIdeal.lower hle (IdealCompletion.bot_mem J)
        rw [hJ, IdealTerm.coalgFun_bot, IdealTerm.trunc_bot]
        rfl

/-- Minimal invariance of `idealTermIso E X` for finitary $E$. -/
theorem minimalInvariant_idealTermIso (E : EffectSignature.{u}) (X : Type u)
    [∀ m : E.A, Finite (E.B m)] :
    ⨆ k, truncIter (idealTermIso E X) k = 𝟙 (IdealTerm.toPointedDCPO E X) := by
  simp_rw [truncIter_idealTermIso]
  exact IdealTerm.iSup_truncHom E X

/-- Initiality of $\langle \mathcal{I} E^*(X_\bot), [\hat{c}^E_X, \hat{\eta}^E_X] \rangle$ for
every finitary effect signature $E$ (`main.tex:1440-1472`). -/
noncomputable def idealTermAlg_isInitial (E : EffectSignature.{u}) (X : Type u)
    [∀ m : E.A, Finite (E.B m)] :
    Limits.IsInitial (idealTermAlg E X) :=
  isInitial_of_minimalInvariant
    (locallyContinuous_sigPlusDCPOFunctor E X)
    (idealTermIso E X)
    (minimalInvariant_idealTermIso E X)

/-- Terminality of $\langle \mathcal{I} E^*(X_\bot), \hat{d}^E_X \rangle$ for every finitary
effect signature $E$ (`main.tex:1440-1472`). -/
noncomputable def idealTermCoalg_isTerminal (E : EffectSignature.{u}) (X : Type u)
    [∀ m : E.A, Finite (E.B m)] :
    Limits.IsTerminal (idealTermCoalg E X) :=
  isTerminal_of_minimalInvariant
    (locallyContinuous_sigPlusDCPOFunctor E X)
    (idealTermIso E X)
    (minimalInvariant_idealTermIso E X)

/-- Repaired Theorem `\ref{thm:idealstrat}` (`main.tex:1433-1438`) in $\mathbf{DCPO}_{\bot!}$:
for every finitary effect signature $E$ and set $X$,
$\bar{S}_E(X) \cong \mathcal{I} E^*(X_\bot)$. -/
@[expose]
noncomputable def costrategyIsoIdealTerm (E : EffectSignature.{u}) (X : Type u)
    [∀ m : E.A, Finite (E.B m)] :
    Costrategy.toPointedDCPO E X ≅ IdealTerm.toPointedDCPO E X :=
  (Endofunctor.Algebra.forget (sigPlusDCPOFunctor E X)).mapIso
    (Limits.IsInitial.uniqueUpToIso (costrategyAlg_isInitial E X) (idealTermAlg_isInitial E X))

/-- Repaired Theorem `\ref{thm:idealstrat}` (`main.tex:1433-1438`) as a partial-order isomorphism
directly into Mathlib's `Order.Ideal (PartialTerm E (Flat X))`: for every finitary effect
signature $E$ and set $X$, $\bar{S}_E(X) \simeq_o \mathcal{I} E^*(X_\bot)$. -/
@[expose]
noncomputable def costrategyOrderIsoIdealTerm (E : EffectSignature.{u}) (X : Type u)
    [∀ m : E.A, Finite (E.B m)] :
    Costrategy E X ≃o Order.Ideal (PartialTerm E (Flat X)) :=
  (PointedDCPO.orderIsoOfIso (costrategyIsoIdealTerm E X)).trans
    (IdealCompletion.equivOrderIdeal (PartialTerm E (Flat X)))

/-- Exact necessary and sufficient characterization of Theorem `\ref{thm:idealstrat}`
(`main.tex:1433-1438`): $\bar{S}_E(X) \simeq_o \mathcal{I} E^*(X_\bot)$ holds if and only if
every operation in $E$ has finite arity. -/
theorem nonempty_orderIso_costrategy_idealTerm_iff (E : EffectSignature.{u}) (X : Type u) :
    Nonempty (Costrategy E X ≃o Order.Ideal (PartialTerm E (Flat X))) ↔
      ∀ m : E.A, Finite (E.B m) := by
  constructor
  · rintro ⟨e⟩ m
    by_contra hnotfin
    have hinf : Infinite (E.B m) := not_finite_iff_infinite.mp hnotfin
    exact (@isEmpty_orderIso_costrategy_idealTerm_of_infinite_arity E X m hinf).false e
  · intro hfin
    exact ⟨@costrategyOrderIsoIdealTerm E X hfin⟩

/-- Equivalence $\mathcal{I} E^*(X_\bot) \simeq E^\infty(X_\bot)$ for every finitary effect
signature $E$ (`main.tex:1475-1477`), obtained by composing repaired Theorem `\ref{thm:idealstrat}`
with `costrategyEquivCoterm`. -/
@[expose]
noncomputable def idealTermEquivCoterm (E : EffectSignature.{u}) (X : Type u)
    [∀ m : E.A, Finite (E.B m)] :
    Order.Ideal (PartialTerm E (Flat X)) ≃ Coterm E (Flat X) :=
  (costrategyOrderIsoIdealTerm E X).symm.toEquiv.trans (costrategyEquivCoterm E X)

end Papers.arxiv_2211_01841
