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

public import Papers.arxiv_2211_01841.Signatures
public import Papers.arxiv_2211_01841.PointedDCPO
public import Papers.arxiv_2211_01841.CoalescedSum
public import Papers.arxiv_2211_01841.Bilimit
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.SetNotation

/-!
# Coplays, Costrategies, and Their Algebraic Characterization

This module formalizes Sections 3.2 and 3.4 of Jérémie Koenig, *"Grounding Game Semantics in
Categorical Algebra"* (`arXiv:2211.01841`):

## Main definitions

* `Papers.arxiv_2211_01841.Coplay`: coplays $\bar{P}_E(X)$ with prefix ordering $\sqsubseteq$
  and coherence relation $\coh$ (Definition `\ref{def:costrat}`, `main.tex:937-986`).
* `Papers.arxiv_2211_01841.Costrategy`: costrategies $\bar{S}_E(X)$ as downward-closed sets of
  pairwise coherent coplays, carrying a pointed dcpo structure (`main.tex:980-986, 1056-1071`).
* `Papers.arxiv_2211_01841.sigDCPOFunctor`, `Papers.arxiv_2211_01841.sigPlusDCPOFunctor`:
  the endofunctors $\hat{E} Y := \bigoplus_m (\prod_n Y)_\bot$ and $Y \mapsto \hat{E} Y \oplus
  X_\bot$ on $\mathbf{DCPO}_{\bot!}$ (Definition `\ref{def:endocpo}`, `main.tex:1177-1187`).
* `Papers.arxiv_2211_01841.costrategyAlg`, `Papers.arxiv_2211_01841.costrategyCoalg`,
  `Papers.arxiv_2211_01841.costrategyIso`: the algebra $[\hat{c}^E_X, \hat{\eta}^E_X]$ and
  coalgebra $\hat{d}^E_X$ on $\bar{S}_E(X)$ (`main.tex:1203-1251`).

## Main results

* `Papers.arxiv_2211_01841.costrategyOfTerm_injective`: the evaluation map
  $\phi_{\alpha,\rho} : E^* X \to \bar{S}_E(X)$ is an embedding (`main.tex:1000-1016`).
* `Papers.arxiv_2211_01841.Costrategy.instCompletePartialOrder`: $\langle \bar{S}_E(X),
  \subseteq \rangle$ is a pointed dcpo (Proposition, `main.tex:1056-1071`).
* `Papers.arxiv_2211_01841.locallyContinuous_sigPlusDCPOFunctor`: local Scott continuity of
  $Y \mapsto \hat{E} Y \oplus X_\bot$.
* `Papers.arxiv_2211_01841.costrategyAlg_isInitial`,
  `Papers.arxiv_2211_01841.costrategyCoalg_isTerminal`: Theorem `\ref{thm:stratspec}`
  (`main.tex:1203-1251`), proved unconditionally for all effect signatures $E$ (including infinite
  arities) and sets $X$ via minimal invariance.
-/

public section

universe u

open CategoryTheory

namespace Papers.arxiv_2211_01841

/-! ### Coplays, Prefix Order, and Coherence (Section 3.2) -/

/-- Coplays $s \in \bar{P}_E(X) ::= \underline{x} \mid \underline{m} \mid \underline{m} n s$
over an effect signature $E$ with results in $X$ (Definition `\ref{def:costrat}`,
`main.tex:940-947`). -/
inductive Coplay (E : EffectSignature.{u}) (X : Type u) : Type u
  | ret (x : X) : Coplay E X
  | op (m : E.A) : Coplay E X
  | step (m : E.A) (n : E.B m) (s : Coplay E X) : Coplay E X

namespace Coplay

variable {E : EffectSignature.{u}} {X : Type u}

/-- Depth (number of system moves) of a coplay: `ret x` and `op m` have depth `1`, and
`step m n s` has depth `s.depth + 1`. -/
@[expose]
def depth : Coplay E X → ℕ
  | .ret _ => 1
  | .op _ => 1
  | .step _ _ s => s.depth + 1

lemma depth_pos (s : Coplay E X) : 0 < s.depth := by
  cases s <;> simp [depth]

/-- Prefix order ${\sqsubseteq}$ on $\bar{P}_E(X)$ (`main.tex:948-962`). -/
inductive Prefix : Coplay E X → Coplay E X → Prop
  | ret (x : X) : Prefix (.ret x) (.ret x)
  | op (m : E.A) : Prefix (.op m) (.op m)
  | op_step (m : E.A) (n : E.B m) (t : Coplay E X) : Prefix (.op m) (.step m n t)
  | step {m : E.A} {n : E.B m} {s t : Coplay E X} (h : Prefix s t) :
      Prefix (.step m n s) (.step m n t)

instance : LE (Coplay E X) :=
  ⟨Prefix⟩

instance : PartialOrder (Coplay E X) where
  le_refl s := by
    induction s with
    | ret x => exact Prefix.ret x
    | op m => exact Prefix.op m
    | step _ _ _ ih => exact Prefix.step ih
  le_trans s t r hst htr := by
    induction hst generalizing r with
    | ret _ => exact htr
    | op _ => exact htr
    | op_step m n t =>
      cases htr with
      | step _ => exact Prefix.op_step m n _
    | step _ ih =>
      cases htr with
      | step h2 => exact Prefix.step (ih _ h2)
  le_antisymm s t hst hts := by
    induction hst with
    | ret _ => rfl
    | op _ => rfl
    | op_step _ _ _ => cases hts
    | step _ ih =>
      cases hts with
      | step h2 => exact congrArg (Coplay.step _ _) (ih h2)

/-- Prefix preserves or increases coplay depth. -/
lemma depth_le_of_le {s t : Coplay E X} (h : s ≤ t) : s.depth ≤ t.depth := by
  induction h with
  | ret _ => exact le_rfl
  | op _ => exact le_rfl
  | op_step _ _ t => exact Nat.succ_le_succ (Nat.zero_le t.depth)
  | step _ ih => exact Nat.succ_le_succ ih

/-- Every coplay has only finitely many prefixes. -/
theorem finite_Iic (s : Coplay E X) : (Set.Iic s).Finite := by
  induction s with
  | ret x =>
    have hEq : Set.Iic (Coplay.ret (E := E) x) = {Coplay.ret x} := by
      ext t
      constructor
      · intro h; cases h; rfl
      · rintro rfl; exact Prefix.ret x
    rw [hEq]
    exact Set.finite_singleton _
  | op m =>
    have hEq : Set.Iic (Coplay.op (X := X) m) = {Coplay.op m} := by
      ext t
      constructor
      · intro h; cases h; rfl
      · rintro rfl; exact Prefix.op m
    rw [hEq]
    exact Set.finite_singleton _
  | step m n s ih =>
    have hEq : Set.Iic (Coplay.step m n s) =
        insert (Coplay.op m) (Coplay.step m n '' Set.Iic s) := by
      ext t
      constructor
      · intro h
        cases h with
        | op_step _ _ _ => exact Or.inl rfl
        | step h' => exact Or.inr ⟨_, h', rfl⟩
      · rintro (rfl | ⟨u, hu, rfl⟩)
        · exact Prefix.op_step m n s
        · exact Prefix.step hu
    rw [hEq]
    exact (ih.image _).insert _

/-- Coherence relation ${\coh}$ on $\bar{P}_E(X)$ (the smallest symmetric relation closed under
the four rules of Definition `\ref{def:costrat}`, `main.tex:963-979`). -/
inductive Coherent : Coplay E X → Coplay E X → Prop
  | ret (x : X) : Coherent (.ret x) (.ret x)
  | op (m : E.A) : Coherent (.op m) (.op m)
  | op_step (m : E.A) (n : E.B m) (s : Coplay E X) : Coherent (.op m) (.step m n s)
  | step_op (m : E.A) (n : E.B m) (s : Coplay E X) : Coherent (.step m n s) (.op m)
  | step {m : E.A} {n₁ n₂ : E.B m} {s₁ s₂ : Coplay E X} (h : n₁ = n₂ → Coherent s₁ s₂) :
      Coherent (.step m n₁ s₁) (.step m n₂ s₂)

lemma Coherent.refl (s : Coplay E X) : Coherent s s := by
  induction s with
  | ret x => exact .ret x
  | op m => exact .op m
  | step _ _ _ ih => exact .step fun _ ↦ ih

lemma Coherent.symm {s t : Coplay E X} (h : Coherent s t) : Coherent t s := by
  induction h with
  | ret x => exact .ret x
  | op m => exact .op m
  | op_step m n s => exact .step_op m n s
  | step_op m n s => exact .op_step m n s
  | step _ ih => exact .step fun hEq ↦ ih hEq.symm

lemma Coherent.of_le {s t : Coplay E X} (h : s ≤ t) : Coherent s t := by
  induction h with
  | ret x => exact .ret x
  | op m => exact .op m
  | op_step m n t => exact .op_step m n t
  | step _ ih => exact .step fun _ ↦ ih

lemma Coherent.down_left {s' s t : Coplay E X} (hle : s' ≤ s) (hcoh : Coherent s t) :
    Coherent s' t := by
  induction hle generalizing t with
  | ret _ => exact hcoh
  | op _ => exact hcoh
  | op_step m n s =>
    cases hcoh with
    | step_op _ _ _ => exact .op m
    | step _ => exact .op_step m _ _
  | step _ ih =>
    cases hcoh with
    | step_op _ _ _ => exact .step_op _ _ _
    | step h => exact .step fun hEq ↦ ih (h hEq)

/-- Minimality characterization: `Coherent` is the smallest symmetric relation closed under the
four rules written in Definition `\ref{def:costrat}` (`main.tex:967-978`). -/
theorem Coherent.min_symm {R : Coplay E X → Coplay E X → Prop}
    (hsym : ∀ {s t}, R s t → R t s)
    (hret : ∀ x, R (.ret x) (.ret x))
    (hop : ∀ m, R (.op m) (.op m))
    (hop_step : ∀ m n s, R (.op m) (.step m n s))
    (hstep : ∀ m n₁ n₂ s₁ s₂, (n₁ = n₂ → R s₁ s₂) → R (.step m n₁ s₁) (.step m n₂ s₂))
    {s t : Coplay E X} (h : Coherent s t) : R s t := by
  induction h with
  | ret x => exact hret x
  | op m => exact hop m
  | op_step m n s => exact hop_step m n s
  | step_op m n s => exact hsym (hop_step m n s)
  | step _ ih => exact hstep _ _ _ _ _ ih

end Coplay

/-! ### Costrategies $\bar{S}_E(X)$ and Pointed DCPO Structure -/

/-- A costrategy $\sigma \in \bar{S}_E(X)$ is a downward-closed set of pairwise coherent coplays
(Definition `\ref{def:costrat}`, `main.tex:980-986`). -/
@[ext]
structure Costrategy (E : EffectSignature.{u}) (X : Type u) : Type u where
  /-- Underlying set of coplays. -/
  carrier : Set (Coplay E X)
  /-- Downward closure with respect to the prefix ordering. -/
  down_closed : ∀ ⦃s t : Coplay E X⦄, s ≤ t → t ∈ carrier → s ∈ carrier
  /-- Pairwise coherence of all coplays in the costrategy. -/
  coherent : ∀ ⦃s t : Coplay E X⦄, s ∈ carrier → t ∈ carrier → Coplay.Coherent s t

namespace Costrategy

variable {E : EffectSignature.{u}} {X : Type u}

instance : SetLike (Costrategy E X) (Coplay E X) where
  coe σ := σ.carrier
  coe_injective _ _ h := Costrategy.ext h

instance : PartialOrder (Costrategy E X) :=
  PartialOrder.lift (fun σ : Costrategy E X ↦ σ.carrier) fun _ _ h ↦ Costrategy.ext h

lemma le_def {σ τ : Costrategy E X} : σ ≤ τ ↔ ∀ s, s ∈ σ → s ∈ τ :=
  Iff.rfl

instance : OrderBot (Costrategy E X) where
  bot :=
    { carrier := ∅
      down_closed := fun _ _ _ h ↦ h.elim
      coherent := fun _ _ h _ ↦ h.elim }
  bot_le _ _ h := h.elim

@[simp]
lemma not_mem_bot (s : Coplay E X) : s ∉ (⊥ : Costrategy E X) :=
  id

lemma eq_bot_iff {σ : Costrategy E X} : σ = ⊥ ↔ ∀ s, s ∉ σ := by
  constructor
  · rintro rfl s; exact id
  · intro h
    ext s
    exact ⟨fun hs ↦ (h s hs).elim, False.elim⟩

noncomputable instance : SupSet (Costrategy E X) where
  sSup D := by
    classical
    exact if hD : DirectedOn (· ≤ ·) D then
      { carrier := ⋃ σ ∈ D, σ.carrier
        down_closed := fun s t hle ht ↦ by
          rcases Set.mem_iUnion₂.mp ht with ⟨σ, hσD, htσ⟩
          exact Set.mem_iUnion₂.mpr ⟨σ, hσD, σ.down_closed hle htσ⟩
        coherent := fun s₁ s₂ hs₁ hs₂ ↦ by
          rcases Set.mem_iUnion₂.mp hs₁ with ⟨σ₁, hσ₁D, hs₁σ⟩
          rcases Set.mem_iUnion₂.mp hs₂ with ⟨σ₂, hσ₂D, hs₂σ⟩
          obtain ⟨σ, hσD, h₁, h₂⟩ := hD σ₁ hσ₁D σ₂ hσ₂D
          exact σ.coherent (h₁ hs₁σ) (h₂ hs₂σ) }
    else ⊥

/-- Membership in the supremum of a directed set of costrategies is union membership. -/
theorem mem_sSup_iff {D : Set (Costrategy E X)} (hD : DirectedOn (· ≤ ·) D) (s : Coplay E X) :
    s ∈ sSup D ↔ ∃ σ ∈ D, s ∈ σ := by
  classical
  change s ∈ (if h : DirectedOn (· ≤ ·) D then _ else (⊥ : Costrategy E X)).carrier ↔ _
  rw [dite_eq_left_of_eq_true (eq_true hD)]
  dsimp only []
  simp only [Set.mem_iUnion, exists_prop]
  rfl

/-- Proposition (`main.tex:1056-1071`): $\langle \bar{S}_E(X), \subseteq \rangle$ is a pointed
directed-complete partial order. -/
noncomputable instance : CompletePartialOrder (Costrategy E X) where
  lubOfDirected D hD := by
    refine ⟨?_, ?_⟩
    · intro σ hσD s hs
      exact (mem_sSup_iff hD s).mpr ⟨σ, hσD, hs⟩
    · intro τ hτ s hs
      obtain ⟨σ, hσD, hsσ⟩ := (mem_sSup_iff hD s).mp hs
      exact hτ hσD hsσ

/-! #### Basic Costrategy Operations and Classification -/

/-- Return costrategy $\rho(x) = \{\underline{x}\}$ (`main.tex:1012, 1219-1220`). -/
@[expose]
def singleRet (x : X) : Costrategy E X where
  carrier := {Coplay.ret x}
  down_closed := fun s t hle ht ↦ by
    have ht' : t = Coplay.ret x := ht
    subst ht'
    cases hle
    rfl
  coherent := fun s t hs ht ↦ by
    have hs' : s = Coplay.ret x := hs
    have ht' : t = Coplay.ret x := ht
    subst hs'; subst ht'
    exact Coplay.Coherent.ret x

@[simp]
lemma mem_singleRet_iff {x : X} {s : Coplay E X} : s ∈ singleRet (E := E) x ↔ s = Coplay.ret x :=
  Iff.rfl

/-- Operation costrategy $\alpha(m, (\sigma_n)) = \{\underline{m}\} \cup \{\underline{m} n s \mid
s \in \sigma_n\}$ (`main.tex:1006-1010, 1215-1217`). -/
@[expose]
def mkOp (m : E.A) (f : E.B m → Costrategy E X) : Costrategy E X where
  carrier := {s | s = Coplay.op m ∨ ∃ n s', s = Coplay.step m n s' ∧ s' ∈ f n}
  down_closed := fun s t hle ht ↦ by
    rcases ht with rfl | ⟨n, t', rfl, ht'⟩
    · cases hle
      exact Or.inl rfl
    · cases hle with
      | op_step _ _ _ => exact Or.inl rfl
      | step h' => exact Or.inr ⟨n, _, rfl, (f n).down_closed h' ht'⟩
  coherent := fun s₁ s₂ hs₁ hs₂ ↦ by
    rcases hs₁ with rfl | ⟨n₁, s₁', rfl, hs₁'⟩ <;>
      rcases hs₂ with rfl | ⟨n₂, s₂', rfl, hs₂'⟩
    · exact Coplay.Coherent.op m
    · exact Coplay.Coherent.op_step m n₂ s₂'
    · exact Coplay.Coherent.step_op m n₁ s₁'
    · exact Coplay.Coherent.step fun hEq ↦ by
        subst hEq
        exact (f n₁).coherent hs₁' hs₂'

lemma mem_mkOp_iff {m : E.A} {f : E.B m → Costrategy E X} {s : Coplay E X} :
    s ∈ mkOp m f ↔ s = Coplay.op m ∨ ∃ n s', s = Coplay.step m n s' ∧ s' ∈ f n :=
  Iff.rfl

lemma op_mem_mkOp (m : E.A) (f : E.B m → Costrategy E X) : Coplay.op m ∈ mkOp m f :=
  Or.inl rfl

@[simp]
lemma step_mem_mkOp_iff {m m' : E.A} {n : E.B m'} {s : Coplay E X} {f : E.B m → Costrategy E X} :
    Coplay.step m' n s ∈ mkOp m f ↔ ∃ h : m' = m, s ∈ f (h ▸ n) := by
  constructor
  · rintro (h | ⟨n', s', hEq, hs'⟩)
    · cases h
    · cases hEq
      exact ⟨rfl, hs'⟩
  · rintro ⟨rfl, hs⟩
    exact Or.inr ⟨n, s, rfl, hs⟩

lemma mkOp_mono {m : E.A} {f g : E.B m → Costrategy E X} (h : ∀ n, f n ≤ g n) :
    mkOp m f ≤ mkOp m g := by
  intro s hs
  rcases hs with rfl | ⟨n, s', rfl, hs'⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨n, s', rfl, h n hs'⟩

lemma mkOp_le_mkOp_iff {m : E.A} {f g : E.B m → Costrategy E X} :
    mkOp m f ≤ mkOp m g ↔ ∀ n, f n ≤ g n := by
  constructor
  · intro hle n s hs
    have hmem : Coplay.step m n s ∈ mkOp m g := hle (Or.inr ⟨n, s, rfl, hs⟩)
    rcases (step_mem_mkOp_iff).mp hmem with ⟨_, hs'⟩
    exact hs'
  · exact mkOp_mono

/-- Residual costrategy $\{ s \mid \underline{m} n s \in \sigma \}$ (`main.tex:1233`). -/
@[expose]
def residual (σ : Costrategy E X) (m : E.A) (n : E.B m) : Costrategy E X where
  carrier := {s | Coplay.step m n s ∈ σ}
  down_closed := fun _ _ hle ht ↦ σ.down_closed (Coplay.Prefix.step hle) ht
  coherent := fun _ _ hs₁ hs₂ ↦ by
    have h := σ.coherent hs₁ hs₂
    cases h with
    | step h' => exact h' rfl

@[simp]
lemma mem_residual_iff {σ : Costrategy E X} {m : E.A} {n : E.B m} {s : Coplay E X} :
    s ∈ residual σ m n ↔ Coplay.step m n s ∈ σ :=
  Iff.rfl

lemma residual_mono {σ τ : Costrategy E X} (h : σ ≤ τ) (m : E.A) (n : E.B m) :
    residual σ m n ≤ residual τ m n :=
  fun _ hs ↦ h hs

lemma residual_mkOp (m : E.A) (f : E.B m → Costrategy E X) (n : E.B m) :
    residual (mkOp m f) m n = f n := by
  ext s
  change Coplay.step m n s ∈ mkOp m f ↔ s ∈ f n
  simp [step_mem_mkOp_iff]

lemma ret_unique {σ : Costrategy E X} {x₁ x₂ : X}
    (h₁ : Coplay.ret x₁ ∈ σ) (h₂ : Coplay.ret x₂ ∈ σ) : x₁ = x₂ := by
  have h := σ.coherent h₁ h₂
  cases h
  rfl

lemma op_unique {σ : Costrategy E X} {m₁ m₂ : E.A}
    (h₁ : Coplay.op m₁ ∈ σ) (h₂ : Coplay.op m₂ ∈ σ) : m₁ = m₂ := by
  have h := σ.coherent h₁ h₂
  cases h
  rfl

lemma not_ret_and_op {σ : Costrategy E X} {x : X} {m : E.A}
    (hx : Coplay.ret x ∈ σ) (hm : Coplay.op m ∈ σ) : False := by
  have h := σ.coherent hx hm
  cases h

lemma op_mem_of_step_mem {σ : Costrategy E X} {m : E.A} {n : E.B m} {s : Coplay E X}
    (h : Coplay.step m n s ∈ σ) : Coplay.op m ∈ σ :=
  σ.down_closed (Coplay.Prefix.op_step m n s) h

lemma eq_singleRet_of_ret_mem {σ : Costrategy E X} {x : X} (hx : Coplay.ret x ∈ σ) :
    σ = singleRet x := by
  ext s
  constructor
  · intro hs
    cases s with
    | ret y => exact congrArg Coplay.ret (ret_unique hs hx)
    | op m => exact (not_ret_and_op hx hs).elim
    | step m _ _ => exact (not_ret_and_op hx (op_mem_of_step_mem hs)).elim
  · rintro rfl
    exact hx

lemma eq_mkOp_residual_of_op_mem {σ : Costrategy E X} {m : E.A} (hm : Coplay.op m ∈ σ) :
    σ = mkOp m (fun n ↦ residual σ m n) := by
  ext s
  constructor
  · intro hs
    cases s with
    | ret x => exact (not_ret_and_op hs hm).elim
    | op m' =>
      have hEq : m' = m := op_unique hs hm
      subst hEq
      exact Or.inl rfl
    | step m' n s' =>
      have hEq : m' = m := op_unique (op_mem_of_step_mem hs) hm
      subst hEq
      exact Or.inr ⟨n, s', rfl, hs⟩
  · rintro (rfl | ⟨n, s', rfl, hs'⟩)
    · exact hm
    · exact hs'

/-- Depth-$k$ truncation of a costrategy: coplays of depth $\le k$. -/
@[expose]
def trunc (k : ℕ) (σ : Costrategy E X) : Costrategy E X where
  carrier := {s | s ∈ σ ∧ s.depth ≤ k}
  down_closed := fun _ _ hle ht ↦
    ⟨σ.down_closed hle ht.1, (Coplay.depth_le_of_le hle).trans ht.2⟩
  coherent := fun _ _ hs₁ hs₂ ↦ σ.coherent hs₁.1 hs₂.1

@[simp]
lemma mem_trunc_iff {k : ℕ} {σ : Costrategy E X} {s : Coplay E X} :
    s ∈ trunc k σ ↔ s ∈ σ ∧ s.depth ≤ k :=
  Iff.rfl

lemma trunc_zero (σ : Costrategy E X) : trunc 0 σ = ⊥ := by
  ext s
  constructor
  · rintro ⟨_, hle⟩
    exact (Nat.not_lt.mpr hle s.depth_pos).elim
  · exact False.elim

lemma trunc_bot (k : ℕ) : trunc k (⊥ : Costrategy E X) = ⊥ := by
  ext s
  exact ⟨fun h ↦ h.1, False.elim⟩

lemma trunc_succ_singleRet (k : ℕ) (x : X) :
    trunc (k + 1) (singleRet (E := E) x) = singleRet x := by
  ext s
  constructor
  · intro h; exact h.1
  · rintro rfl; exact ⟨rfl, Nat.succ_le_succ (Nat.zero_le k)⟩

lemma trunc_succ_mkOp (k : ℕ) (m : E.A) (f : E.B m → Costrategy E X) :
    trunc (k + 1) (mkOp m f) = mkOp m (fun n ↦ trunc k (f n)) := by
  ext s
  constructor
  · rintro ⟨hs, hdepth⟩
    rcases hs with rfl | ⟨n, s', rfl, hs'⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨n, s', rfl, hs', Nat.succ_le_succ_iff.mp hdepth⟩
  · rintro (rfl | ⟨n, s', rfl, hs', hdepth⟩)
    · exact ⟨Or.inl rfl, Nat.succ_le_succ (Nat.zero_le k)⟩
    · exact ⟨Or.inr ⟨n, s', rfl, hs'⟩, Nat.succ_le_succ hdepth⟩

lemma trunc_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (σ : Costrategy E X) :
    trunc k₁ σ ≤ trunc k₂ σ :=
  fun _ hs ↦ ⟨hs.1, hs.2.trans hk⟩

lemma trunc_mono_right (k : ℕ) {σ τ : Costrategy E X} (h : σ ≤ τ) :
    trunc k σ ≤ trunc k τ :=
  fun _ hs ↦ ⟨h hs.1, hs.2⟩

/-- Pointed dcpo object $\bar{S}_E(X)$ in $\mathbf{DCPO}_{\bot!}$. -/
noncomputable abbrev toPointedDCPO (E : EffectSignature.{u}) (X : Type u) : PointedDCPO.{u} :=
  PointedDCPO.of (Costrategy E X)

/-- Depth-$k$ truncation as a morphism in $\mathbf{DCPO}_{\bot!}$. -/
@[expose]
noncomputable def truncHom (E : EffectSignature.{u}) (X : Type u) (k : ℕ) :
    toPointedDCPO E X ⟶ toPointedDCPO E X where
  toFun := trunc k
  map_bot' := trunc_bot k
  scottContinuous' := by
    rw [CompletePartialOrder.scottContinuous]
    intro D _ hD
    refine ⟨?_, ?_⟩
    · rintro _ ⟨σ, hσD, rfl⟩
      exact trunc_mono_right k (hD.le_sSup hσD)
    · intro τ hτ s hs
      obtain ⟨σ, hσD, hsσ⟩ := (mem_sSup_iff hD s).mp hs.1
      exact hτ ⟨σ, hσD, rfl⟩ ⟨hsσ, hs.2⟩

/-- Every costrategy is the directed supremum of its finite-depth truncations. -/
theorem iSup_truncHom (E : EffectSignature.{u}) (X : Type u) :
    ⨆ k, truncHom E X k = 𝟙 (toPointedDCPO E X) := by
  have hmono : Monotone (truncHom E X) := fun _ _ hk σ ↦ trunc_mono_left hk σ
  ext σ s
  rw [StrictScottHom.iSup_apply hmono.directed_le σ]
  have hmono' : Monotone (fun k ↦ truncHom E X k σ) := fun _ _ hk ↦ trunc_mono_left hk σ
  have hdir : DirectedOn (· ≤ ·) (Set.range fun k ↦ truncHom E X k σ) :=
    hmono'.directed_le.directedOn_range
  change s ∈ sSup (Set.range fun k ↦ truncHom E X k σ) ↔ s ∈ σ
  rw [mem_sSup_iff hdir]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, hs⟩
    exact hs.1
  · intro hs
    exact ⟨trunc s.depth σ, ⟨s.depth, rfl⟩, hs, le_rfl⟩

end Costrategy

/-! ### Embedding of Finite Terms $\phi_{\alpha,\rho} : E^* X \hookrightarrow \bar{S}_E(X)$ -/

/-- The `Set`-level algebra structure $[\alpha, \rho] : E \bar{S}_E(X) + X \to \bar{S}_E(X)$
(`main.tex:1000-1013`). -/
@[expose]
def costrategyTermAlg (E : EffectSignature.{u}) (X : Type u) :
    Endofunctor.Algebra (sigPlusFunctor E X) where
  a := Costrategy E X
  str := TypeCat.ofHom fun
    | .inl p => Costrategy.mkOp p.fst p.snd
    | .inr x => Costrategy.singleRet x

/-- Interpretation $\phi_{\alpha,\rho} : E^* X \to \bar{S}_E(X)$ of finite terms as costrategies
(`main.tex:1014-1016`). -/
@[expose]
def costrategyOfTerm (E : EffectSignature.{u}) (X : Type u) : Term E X → Costrategy E X :=
  evalTerm (fun p ↦ Costrategy.mkOp p.fst p.snd) Costrategy.singleRet

lemma costrategyOfTerm_pure (E : EffectSignature.{u}) (X : Type u) (x : X) :
    costrategyOfTerm E X (PFunctor.FreeM.pure x) = Costrategy.singleRet x :=
  rfl

lemma costrategyOfTerm_liftBind (E : EffectSignature.{u}) (X : Type u)
    (m : E.A) (k : E.B m → Term E X) :
    costrategyOfTerm E X (PFunctor.FreeM.liftBind m k) =
      Costrategy.mkOp m (fun n ↦ costrategyOfTerm E X (k n)) :=
  rfl

/-- The interpretation $\phi_{\alpha,\rho} : E^* X \to \bar{S}_E(X)$ is an embedding (injective)
(`main.tex:1014-1016`). -/
theorem costrategyOfTerm_injective (E : EffectSignature.{u}) (X : Type u) :
    Function.Injective (costrategyOfTerm E X) := by
  intro t₁ t₂ hEq
  induction t₁ generalizing t₂ with
  | pure x =>
    cases t₂ with
    | pure y =>
      have hmem : Coplay.ret x ∈ Costrategy.singleRet (E := E) y := by
        rw [← costrategyOfTerm_pure, ← hEq, costrategyOfTerm_pure]
        rfl
      have hxy : Coplay.ret (E := E) x = Coplay.ret y := hmem
      cases hxy
      rfl
    | liftBind m k =>
      have hmem : Coplay.ret x ∈ Costrategy.mkOp m (fun n ↦ costrategyOfTerm E X (k n)) := by
        rw [← costrategyOfTerm_liftBind, ← hEq, costrategyOfTerm_pure]
        rfl
      rcases hmem with h | ⟨_, _, h, _⟩ <;> cases h
  | liftBind m₁ k₁ ih =>
    cases t₂ with
    | pure y =>
      have hmem : Coplay.op (X := X) m₁ ∈ Costrategy.singleRet (E := E) y := by
        rw [← costrategyOfTerm_pure, ← hEq, costrategyOfTerm_liftBind]
        exact Costrategy.op_mem_mkOp m₁ _
      cases hmem
    | liftBind m₂ k₂ =>
      have hm : m₁ = m₂ := by
        have hmem : Coplay.op (X := X) m₁ ∈
            Costrategy.mkOp m₂ (fun n ↦ costrategyOfTerm E X (k₂ n)) := by
          rw [← costrategyOfTerm_liftBind, ← hEq, costrategyOfTerm_liftBind]
          exact Costrategy.op_mem_mkOp m₁ _
        rcases hmem with h | ⟨_, _, h, _⟩
        · cases h; rfl
        · cases h
      subst hm
      congr 1
      funext n
      apply ih n
      have hres : Costrategy.residual (costrategyOfTerm E X (PFunctor.FreeM.liftBind m₁ k₁)) m₁ n =
          Costrategy.residual (costrategyOfTerm E X (PFunctor.FreeM.liftBind m₁ k₂)) m₁ n :=
        congrArg (fun σ ↦ Costrategy.residual σ m₁ n) hEq
      rw [costrategyOfTerm_liftBind, costrategyOfTerm_liftBind,
        Costrategy.residual_mkOp, Costrategy.residual_mkOp] at hres
      exact hres

/-! ### The Endofunctor $\hat{E} : \mathbf{DCPO}_{\bot!} \to \mathbf{DCPO}_{\bot!}$ (Section 3.4) -/

/-- Object action $\hat{E} Y := \bigoplus_{m \in E} (\prod_{n \in \mathsf{ar}(m)} Y)_\bot$
(Definition `\ref{def:endocpo}`, `main.tex:1177-1187`). -/
noncomputable abbrev sigDCPOObj (E : EffectSignature.{u}) (Y : PointedDCPO.{u}) :
    PointedDCPO.{u} :=
  PointedDCPO.coalescedSum fun m : E.A ↦ PointedDCPO.lift (PointedDCPO.pi fun _ : E.B m ↦ Y)

/-- Morphism action of $\hat{E}$ on strict Scott-continuous functions. -/
@[expose]
noncomputable def sigDCPOMap (E : EffectSignature.{u}) {Y₁ Y₂ : PointedDCPO.{u}}
    (f : Y₁ ⟶ Y₂) : sigDCPOObj E Y₁ ⟶ sigDCPOObj E Y₂ :=
  PointedDCPO.coalescedDesc fun m ↦
    PointedDCPO.liftMap (PointedDCPO.piMap fun _ : E.B m ↦ f) ≫
      PointedDCPO.coalescedInj
        (fun m' : E.A ↦ PointedDCPO.lift (PointedDCPO.pi fun _ : E.B m' ↦ Y₂)) m

@[simp]
lemma sigDCPOMap_bot (E : EffectSignature.{u}) {Y₁ Y₂ : PointedDCPO.{u}} (f : Y₁ ⟶ Y₂) :
    sigDCPOMap E f CoalescedSum.bot = CoalescedSum.bot :=
  rfl

lemma sigDCPOMap_inl_up (E : EffectSignature.{u}) {Y₁ Y₂ : PointedDCPO.{u}} (f : Y₁ ⟶ Y₂)
    (m : E.A) (g : PointedDCPO.pi fun _ : E.B m ↦ Y₁)
    (h : Lifted.up g ≠ (⊥ : Lifted (PointedDCPO.pi fun _ : E.B m ↦ Y₁))) :
    sigDCPOMap E f (CoalescedSum.inl m (Lifted.up g) h) =
      CoalescedSum.inl m (Lifted.up ⟨fun n ↦ f (g.apply n)⟩) (Lifted.up_ne_bot _) := by
  change PointedDCPO.coalescedInj
      (fun m' : E.A ↦ PointedDCPO.lift (PointedDCPO.pi fun _ : E.B m' ↦ Y₂)) m
      (Lifted.up (⟨fun n ↦ f (g.apply n)⟩ : PointedDCPO.pi fun _ : E.B m ↦ Y₂)) = _
  exact PointedDCPO.coalescedInj_of_ne_bot _ m (Lifted.up_ne_bot _)

lemma sigDCPOMap_ne_bot (E : EffectSignature.{u}) {Y₁ Y₂ : PointedDCPO.{u}} (f : Y₁ ⟶ Y₂)
    {a : sigDCPOObj E Y₁} (ha : a ≠ ⊥) : sigDCPOMap E f a ≠ ⊥ := by
  cases a with
  | bot => exact (ha rfl).elim
  | inl m x hx =>
    cases x with
    | bot => exact (hx rfl).elim
    | up g =>
      rw [sigDCPOMap_inl_up]
      intro hbot
      cases hbot

/-- The endofunctor $\hat{E} : \mathbf{DCPO}_{\bot!} \to \mathbf{DCPO}_{\bot!}$
(Definition `\ref{def:endocpo}`, `main.tex:1177-1187`). -/
@[expose]
noncomputable def sigDCPOFunctor (E : EffectSignature.{u}) :
    PointedDCPO.{u} ⥤ PointedDCPO.{u} where
  obj Y := sigDCPOObj E Y
  map f := sigDCPOMap E f
  map_id Y := by
    ext z
    cases z with
    | bot => rfl
    | inl m x hx =>
      cases x with
      | bot => exact (hx rfl).elim
      | up g =>
        rw [sigDCPOMap_inl_up]
        rfl
  map_comp f g := by
    ext z
    cases z with
    | bot => rfl
    | inl m x hx =>
      cases x with
      | bot => exact (hx rfl).elim
      | up p =>
        change sigDCPOMap E (f ≫ g) (CoalescedSum.inl m (Lifted.up p) hx) =
          sigDCPOMap E g (sigDCPOMap E f (CoalescedSum.inl m (Lifted.up p) hx))
        rw [sigDCPOMap_inl_up, sigDCPOMap_inl_up, sigDCPOMap_inl_up]
        rfl

/-- Object action $Y \mapsto \hat{E} Y \oplus X_\bot$ on `PointedDCPO`. -/
noncomputable abbrev sigPlusDCPOObj (E : EffectSignature.{u}) (X : Type u) (Y : PointedDCPO.{u}) :
    PointedDCPO.{u} :=
  PointedDCPO.coalescedBinSum (sigDCPOObj E Y) (PointedDCPO.flat X)

/-- The endofunctor $Y \mapsto \hat{E} Y \oplus X_\bot$ on $\mathbf{DCPO}_{\bot!}$
(`main.tex:1174, 1207`). -/
@[expose]
noncomputable def sigPlusDCPOFunctor (E : EffectSignature.{u}) (X : Type u) :
    PointedDCPO.{u} ⥤ PointedDCPO.{u} where
  obj Y := sigPlusDCPOObj E X Y
  map f := PointedDCPO.binMap (sigDCPOMap E f) (𝟙 (PointedDCPO.flat X))
  map_id Y := by
    ext z
    cases z with
    | bot => rfl
    | inl a ha =>
      change PointedDCPO.binInl _ _ (sigDCPOMap E (𝟙 Y) a) = CoalescedBinSum.inl a ha
      have hid : sigDCPOMap E (𝟙 Y) a = a := DFunLike.congr_fun ((sigDCPOFunctor E).map_id Y) a
      rw [hid, PointedDCPO.binInl_of_ne_bot _ _ ha]
    | inr b hb =>
      change PointedDCPO.binInr _ _ b = CoalescedBinSum.inr b hb
      exact PointedDCPO.binInr_of_ne_bot _ _ hb
  map_comp f g := by
    ext z
    cases z with
    | bot => rfl
    | inl a ha =>
      have hfa : sigDCPOMap E f a ≠ ⊥ := sigDCPOMap_ne_bot E f ha
      have hcomp : sigDCPOMap E (f ≫ g) a = sigDCPOMap E g (sigDCPOMap E f a) :=
        DFunLike.congr_fun ((sigDCPOFunctor E).map_comp f g) a
      change PointedDCPO.binInl _ _ (sigDCPOMap E (f ≫ g) a) =
        PointedDCPO.binDesc _ _ (PointedDCPO.binInl _ _ (sigDCPOMap E f a))
      rw [PointedDCPO.binInl_of_ne_bot _ _ hfa, PointedDCPO.binDesc_inl, hcomp]
      rfl
    | inr b hb =>
      change PointedDCPO.binInr _ _ b = PointedDCPO.binDesc _ _ (PointedDCPO.binInr _ _ b)
      rw [PointedDCPO.binInr_of_ne_bot _ _ hb, PointedDCPO.binInr_of_ne_bot _ _ hb,
        PointedDCPO.binDesc_inr, PointedDCPO.comp_apply, PointedDCPO.id_apply,
        PointedDCPO.binInr_of_ne_bot _ _ hb]

private lemma sigDCPOMap_monotone (E : EffectSignature.{u}) {Y₁ Y₂ : PointedDCPO.{u}} :
    Monotone (sigDCPOMap E (Y₁ := Y₁) (Y₂ := Y₂)) := by
  intro f g hfg z
  cases z with
  | bot => exact bot_le
  | inl m x hx =>
    cases x with
    | bot => exact (hx rfl).elim
    | up p =>
      change sigDCPOMap E f (CoalescedSum.inl m (Lifted.up p) hx) ≤
        sigDCPOMap E g (CoalescedSum.inl m (Lifted.up p) hx)
      rw [sigDCPOMap_inl_up, sigDCPOMap_inl_up]
      exact CoalescedSum.Le.inl (Lifted.Le.up fun n ↦ hfg (p.apply n))

/-- The endofunctor $\hat{E}$ is locally Scott-continuous on $\mathbf{DCPO}_{\bot!}$. -/
theorem locallyContinuous_sigDCPOFunctor (E : EffectSignature.{u}) :
    LocallyContinuous (sigDCPOFunctor E) := by
  intro Y₁ Y₂
  rw [CompletePartialOrder.scottContinuous]
  intro D hne hD
  have hdirImg : DirectedOn (· ≤ ·) (sigDCPOMap E '' D) :=
    hD.mono_comp (sigDCPOMap_monotone E)
  have hSupEq : sigDCPOMap E (sSup D) = sSup (sigDCPOMap E '' D) := by
    ext z
    rw [StrictScottHom.sSup_apply hdirImg z]
    have hdirZ : DirectedOn (· ≤ ·)
        ((fun h : sigDCPOObj E Y₁ ⟶ sigDCPOObj E Y₂ ↦ h z) '' (sigDCPOMap E '' D)) :=
      hdirImg.mono_comp (fun _ _ hle ↦ hle z)
    cases z with
    | bot =>
      symm
      apply CoalescedSum.sSup_eq_bot_of_no_inl
      rintro ⟨m, x, hxne, _, ⟨f, _, rfl⟩, hEq⟩
      cases hEq
    | inl m x hx =>
      cases x with
      | bot => exact (hx rfl).elim
      | up p =>
        rw [sigDCPOMap_inl_up]
        obtain ⟨f₀, hf₀⟩ := hne
        have hmem0 : CoalescedSum.inl m (Lifted.up ⟨fun n ↦ f₀ (p.apply n)⟩) (Lifted.up_ne_bot _) ∈
            ((fun h : sigDCPOObj E Y₁ ⟶ sigDCPOObj E Y₂ ↦
                h (CoalescedSum.inl m (Lifted.up p) hx)) '' (sigDCPOMap E '' D)) := by
          refine ⟨sigDCPOMap E f₀, ⟨f₀, hf₀, rfl⟩, ?_⟩
          exact sigDCPOMap_inl_up E f₀ m p hx
        obtain ⟨hneSlice, hSliceEq⟩ := CoalescedSum.sSup_eq_inl_of_directed hdirZ hmem0
        change _ = sSup ((fun h : sigDCPOObj E Y₁ ⟶ sigDCPOObj E Y₂ ↦
            h (CoalescedSum.inl m (Lifted.up p) hx)) '' (sigDCPOMap E '' D))
        rw [hSliceEq]
        set S := CoalescedSum.slice
          ((fun h : sigDCPOObj E Y₁ ⟶ sigDCPOObj E Y₂ ↦
            h (CoalescedSum.inl m (Lifted.up p) hx)) '' (sigDCPOMap E '' D)) m
        have hSdir : DirectedOn (· ≤ ·) S := CoalescedSum.directedOn_slice hdirZ m
        have hUmem : (⟨fun n ↦ f₀ (p.apply n)⟩ : PiObj fun _ : E.B m ↦ (Y₂ : Type u)) ∈
            Lifted.unliftSet S := ⟨Lifted.up_ne_bot _, hmem0⟩
        have hUne : (Lifted.unliftSet S).Nonempty := ⟨_, hUmem⟩
        have hLifted : sSup S = Lifted.up (sSup (Lifted.unliftSet S)) :=
          Lifted.sSup_eq_up_sSup hUne hSdir
        have hPi : (⟨fun n ↦ (sSup D) (p.apply n)⟩ : PiObj fun _ : E.B m ↦ (Y₂ : Type u)) =
            sSup (Lifted.unliftSet S) := by
          have hUdir : DirectedOn (· ≤ ·) (Lifted.unliftSet S) :=
            Lifted.directedOn_unliftSet hSdir
          ext n
          dsimp only []
          rw [StrictScottHom.sSup_apply hD (p.apply n), PiObj.sSup_apply (Lifted.unliftSet S) n]
          congr 1
          ext y
          constructor
          · rintro ⟨f, hfD, rfl⟩
            refine ⟨⟨fun k ↦ f (p.apply k)⟩, ⟨Lifted.up_ne_bot _, ?_⟩, rfl⟩
            exact ⟨sigDCPOMap E f, ⟨f, hfD, rfl⟩, sigDCPOMap_inl_up E f m p hx⟩
          · rintro ⟨q, ⟨_, _, ⟨f, hfD, rfl⟩, hEq⟩, rfl⟩
            dsimp only [] at hEq
            rw [sigDCPOMap_inl_up] at hEq
            cases hEq
            exact ⟨f, hfD, rfl⟩
        have hSupVal : Lifted.up (⟨fun n ↦ (sSup D) (p.apply n)⟩ :
            PiObj fun _ : E.B m ↦ (Y₂ : Type u)) = sSup S := by
          rw [hLifted, hPi]
        simp only [hSupVal]
        rfl
  change IsLUB (sigDCPOMap E '' D) (sigDCPOMap E (sSup D))
  rw [hSupEq]
  exact hdirImg.isLUB_sSup

/-- The endofunctor $Y \mapsto \hat{E} Y \oplus X_\bot$ is locally Scott-continuous on
$\mathbf{DCPO}_{\bot!}$. -/
theorem locallyContinuous_sigPlusDCPOFunctor (E : EffectSignature.{u}) (X : Type u) :
    LocallyContinuous (sigPlusDCPOFunctor E X) := by
  intro Y₁ Y₂
  rw [CompletePartialOrder.scottContinuous]
  intro D hne hD
  have hmono : Monotone ((sigPlusDCPOFunctor E X).map (X := Y₁) (Y := Y₂)) := by
    intro f g hfg z
    cases z with
    | bot => exact bot_le
    | inl a ha =>
      change PointedDCPO.binInl _ _ (sigDCPOMap E f a) ≤ PointedDCPO.binInl _ _ (sigDCPOMap E g a)
      rw [PointedDCPO.binInl_of_ne_bot _ _ (sigDCPOMap_ne_bot E f ha),
        PointedDCPO.binInl_of_ne_bot _ _ (sigDCPOMap_ne_bot E g ha)]
      exact CoalescedBinSum.Le.inl (sigDCPOMap_monotone E hfg a)
    | inr b hb =>
      change PointedDCPO.binInr _ _ b ≤ PointedDCPO.binInr _ _ b
      exact le_rfl
  have hdirImg : DirectedOn (· ≤ ·) ((sigPlusDCPOFunctor E X).map '' D) :=
    hD.mono_comp hmono
  have hSupEq : PointedDCPO.binMap (sigDCPOMap E (sSup D)) (𝟙 (PointedDCPO.flat X)) =
      sSup ((fun f ↦ PointedDCPO.binMap (sigDCPOMap E f) (𝟙 (PointedDCPO.flat X))) '' D) := by
    ext z
    have hdirImg' : DirectedOn (· ≤ ·)
        ((fun f ↦ PointedDCPO.binMap (sigDCPOMap E f) (𝟙 (PointedDCPO.flat X))) '' D) :=
      hdirImg
    rw [StrictScottHom.sSup_apply hdirImg' z]
    have hdirZ : DirectedOn (· ≤ ·)
        ((fun h : sigPlusDCPOObj E X Y₁ ⟶ sigPlusDCPOObj E X Y₂ ↦ h z) ''
          ((fun f ↦ PointedDCPO.binMap (sigDCPOMap E f) (𝟙 (PointedDCPO.flat X))) '' D)) :=
      hdirImg'.mono_comp (fun _ _ hle ↦ hle z)
    cases z with
    | bot =>
      symm
      apply CoalescedBinSum.sSup_eq_bot_of_empty_slices
      · rintro ⟨a, ha, _, ⟨f, _, rfl⟩, hEq⟩
        cases hEq
      · rintro ⟨b, hb, _, ⟨f, _, rfl⟩, hEq⟩
        cases hEq
    | inl a ha =>
      have ⟨f₀, hf₀⟩ := hne
      have hmem0 : CoalescedBinSum.inl (sigDCPOMap E f₀ a) (sigDCPOMap_ne_bot E f₀ ha) ∈
          ((fun h : sigPlusDCPOObj E X Y₁ ⟶ sigPlusDCPOObj E X Y₂ ↦
              h (CoalescedBinSum.inl a ha)) ''
            ((fun f ↦ PointedDCPO.binMap (sigDCPOMap E f) (𝟙 (PointedDCPO.flat X))) '' D)) := by
        refine ⟨PointedDCPO.binMap (sigDCPOMap E f₀) (𝟙 (PointedDCPO.flat X)), ⟨f₀, hf₀, rfl⟩, ?_⟩
        change PointedDCPO.binInl _ _ (sigDCPOMap E f₀ a) = _
        exact PointedDCPO.binInl_of_ne_bot _ _ (sigDCPOMap_ne_bot E f₀ ha)
      obtain ⟨hneL, hLeq⟩ := CoalescedBinSum.sSup_eq_inl_of_directed hdirZ hmem0
      change PointedDCPO.binInl _ _ (sigDCPOMap E (sSup D) a) =
        sSup ((fun h : sigPlusDCPOObj E X Y₁ ⟶ sigPlusDCPOObj E X Y₂ ↦
            h (CoalescedBinSum.inl a ha)) ''
          ((fun f ↦ PointedDCPO.binMap (sigDCPOMap E f) (𝟙 (PointedDCPO.flat X))) '' D))
      rw [hLeq, PointedDCPO.binInl_of_ne_bot _ _ (sigDCPOMap_ne_bot E (sSup D) ha)]
      have hdirE : DirectedOn (· ≤ ·) (sigDCPOMap E '' D) :=
        hD.mono_comp (sigDCPOMap_monotone E)
      have hEq1 : sigDCPOMap E (sSup D) = sSup (sigDCPOMap E '' D) :=
        ((locallyContinuous_sigDCPOFunctor E Y₁ Y₂) hne hD hD.isLUB_sSup).unique hdirE.isLUB_sSup
      have hVal : sigDCPOMap E (sSup D) a =
          sSup (CoalescedBinSum.leftSlice
            ((fun h : sigPlusDCPOObj E X Y₁ ⟶ sigPlusDCPOObj E X Y₂ ↦
                h (CoalescedBinSum.inl a ha)) ''
              ((fun f ↦ PointedDCPO.binMap (sigDCPOMap E f) (𝟙 (PointedDCPO.flat X))) '' D))) := by
        rw [hEq1, StrictScottHom.sSup_apply hdirE a]
        congr 1
        ext y
        constructor
        · rintro ⟨_, ⟨f, hfD, rfl⟩, rfl⟩
          refine ⟨sigDCPOMap_ne_bot E f ha,
            PointedDCPO.binMap (sigDCPOMap E f) (𝟙 (PointedDCPO.flat X)), ⟨f, hfD, rfl⟩, ?_⟩
          change PointedDCPO.binInl _ _ (sigDCPOMap E f a) = _
          exact PointedDCPO.binInl_of_ne_bot _ _ (sigDCPOMap_ne_bot E f ha)
        · rintro ⟨hy, _, ⟨f, hfD, rfl⟩, hEq⟩
          change PointedDCPO.binInl _ _ (sigDCPOMap E f a) = _ at hEq
          rw [PointedDCPO.binInl_of_ne_bot _ _ (sigDCPOMap_ne_bot E f ha)] at hEq
          cases hEq
          exact ⟨sigDCPOMap E f, ⟨f, hfD, rfl⟩, rfl⟩
      simp only [hVal]
    | inr b hb =>
      obtain ⟨f₀, hf₀⟩ := hne
      have hmem0 : CoalescedBinSum.inr b hb ∈
          ((fun h : sigPlusDCPOObj E X Y₁ ⟶ sigPlusDCPOObj E X Y₂ ↦
              h (CoalescedBinSum.inr b hb)) ''
            ((fun f ↦ PointedDCPO.binMap (sigDCPOMap E f) (𝟙 (PointedDCPO.flat X))) '' D)) := by
        refine ⟨PointedDCPO.binMap (sigDCPOMap E f₀) (𝟙 (PointedDCPO.flat X)), ⟨f₀, hf₀, rfl⟩, ?_⟩
        change PointedDCPO.binInr _ _ b = _
        exact PointedDCPO.binInr_of_ne_bot _ _ hb
      obtain ⟨hneR, hReq⟩ := CoalescedBinSum.sSup_eq_inr_of_directed hdirZ hmem0
      change PointedDCPO.binInr _ _ b =
        sSup ((fun h : sigPlusDCPOObj E X Y₁ ⟶ sigPlusDCPOObj E X Y₂ ↦
            h (CoalescedBinSum.inr b hb)) ''
          ((fun f ↦ PointedDCPO.binMap (sigDCPOMap E f) (𝟙 (PointedDCPO.flat X))) '' D))
      rw [hReq, PointedDCPO.binInr_of_ne_bot _ _ hb]
      have hSliceEq : CoalescedBinSum.rightSlice
          ((fun h : sigPlusDCPOObj E X Y₁ ⟶ sigPlusDCPOObj E X Y₂ ↦
              h (CoalescedBinSum.inr b hb)) ''
            ((fun f ↦ PointedDCPO.binMap (sigDCPOMap E f) (𝟙 (PointedDCPO.flat X))) '' D)) =
          {b} := by
        ext y
        constructor
        · rintro ⟨hy, _, ⟨f, _, rfl⟩, hEq⟩
          change PointedDCPO.binInr _ _ b = _ at hEq
          rw [PointedDCPO.binInr_of_ne_bot _ _ hb] at hEq
          cases hEq
          rfl
        · rintro rfl
          exact ⟨hb, hmem0⟩
      have hSupB : sSup ({b} : Set (PointedDCPO.flat X)) = b :=
        (directedOn_singleton (r := (· ≤ ·)) b).isLUB_sSup.unique isLUB_singleton
      have hVal : sSup (CoalescedBinSum.rightSlice
          ((fun h : sigPlusDCPOObj E X Y₁ ⟶ sigPlusDCPOObj E X Y₂ ↦
              h (CoalescedBinSum.inr b hb)) ''
            ((fun f ↦ PointedDCPO.binMap (sigDCPOMap E f) (𝟙 (PointedDCPO.flat X))) '' D))) =
          b := by
        rw [hSliceEq, hSupB]
      simp only [hVal]
  change IsLUB ((fun f ↦ PointedDCPO.binMap (sigDCPOMap E f) (𝟙 (PointedDCPO.flat X))) '' D)
    (PointedDCPO.binMap (sigDCPOMap E (sSup D)) (𝟙 (PointedDCPO.flat X)))
  rw [hSupEq]
  exact hdirImg.isLUB_sSup

/-! ### Theorem `\ref{thm:stratspec}`: Algebraic Characterization of Costrategies -/

/-- Underlying function of the algebra $[\hat{c}^E_X, \hat{\eta}^E_X] :
\hat{E}\bar{S}_E(X) \oplus X_\bot \to \bar{S}_E(X)$ (`main.tex:1210-1221`). -/
@[expose]
def costrategyAlgFun (E : EffectSignature.{u}) (X : Type u) :
    sigPlusDCPOObj E X (Costrategy.toPointedDCPO E X) → Costrategy E X
  | .bot => ⊥
  | .inl (.bot) ha => (ha rfl).elim
  | .inl (.inl _ .bot hx) _ => (hx rfl).elim
  | .inl (.inl m (.up g) _) _ => Costrategy.mkOp m g.apply
  | .inr .bot hb => (hb rfl).elim
  | .inr (.up x) _ => Costrategy.singleRet x.val

/-- Underlying function of the coalgebra $\hat{d}^E_X : \bar{S}_E(X) \to
\hat{E}\bar{S}_E(X) \oplus X_\bot$ (`main.tex:1227-1240`). -/
@[expose]
noncomputable def costrategyCoalgFun (E : EffectSignature.{u}) (X : Type u)
    (σ : Costrategy E X) :
    sigPlusDCPOObj E X (Costrategy.toPointedDCPO E X) := by
  classical
  exact if hm : ∃ m : E.A, Coplay.op m ∈ σ then
    let m := Classical.choose hm
    CoalescedBinSum.inl
      (CoalescedSum.inl m (Lifted.up ⟨fun n ↦ Costrategy.residual σ m n⟩) (Lifted.up_ne_bot _))
      (fun h ↦ by cases h)
  else if hx : ∃ x : X, Coplay.ret x ∈ σ then
    let x := Classical.choose hx
    CoalescedBinSum.inr (Lifted.up ⟨x⟩) (Lifted.up_ne_bot _)
  else CoalescedBinSum.bot

lemma costrategyCoalgFun_bot (E : EffectSignature.{u}) (X : Type u) :
    costrategyCoalgFun E X ⊥ = CoalescedBinSum.bot := by
  classical
  unfold costrategyCoalgFun
  rw [dite_eq_right_of_eq_false (eq_false fun ⟨_, h⟩ ↦ h),
    dite_eq_right_of_eq_false (eq_false fun ⟨_, h⟩ ↦ h)]

lemma costrategyCoalgFun_singleRet (E : EffectSignature.{u}) (X : Type u) (x : X) :
    costrategyCoalgFun E X (Costrategy.singleRet x) =
      CoalescedBinSum.inr (Lifted.up ⟨x⟩) (Lifted.up_ne_bot _) := by
  classical
  unfold costrategyCoalgFun
  have hnom : ¬ ∃ m : E.A, Coplay.op m ∈ Costrategy.singleRet (E := E) x := by
    rintro ⟨m, hm⟩
    cases hm
  have hex : ∃ y : X, Coplay.ret y ∈ Costrategy.singleRet (E := E) x := ⟨x, rfl⟩
  rw [dite_eq_right_of_eq_false (eq_false hnom), dite_eq_left_of_eq_true (eq_true hex)]
  have hEq : Classical.choose hex = x := Coplay.ret.inj (Classical.choose_spec hex)
  simp only [hEq]

lemma costrategyCoalgFun_mkOp (E : EffectSignature.{u}) (X : Type u)
    (m : E.A) (f : E.B m → Costrategy E X) :
    costrategyCoalgFun E X (Costrategy.mkOp m f) =
      CoalescedBinSum.inl
        (CoalescedSum.inl m (Lifted.up ⟨f⟩) (Lifted.up_ne_bot _))
        (fun h ↦ by cases h) := by
  classical
  unfold costrategyCoalgFun
  have hex : ∃ m' : E.A, Coplay.op m' ∈ Costrategy.mkOp m f :=
    ⟨m, Costrategy.op_mem_mkOp m f⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  dsimp only []
  have hEq : Classical.choose hex = m :=
    Costrategy.op_unique (Classical.choose_spec hex) (Costrategy.op_mem_mkOp m f)
  have haux : ∀ (m' : E.A) (hm' : m' = m)
      (h₁ : Lifted.up (PiObj.mk fun n ↦ Costrategy.residual (Costrategy.mkOp m f) m' n) ≠
        (⊥ : PointedDCPO.lift (PointedDCPO.pi fun _ : E.B m' ↦ Costrategy.toPointedDCPO E X)))
      (h₂ : (CoalescedSum.inl m'
        (Lifted.up (PiObj.mk fun n ↦ Costrategy.residual (Costrategy.mkOp m f) m' n)) h₁ :
        sigDCPOObj E (Costrategy.toPointedDCPO E X)) ≠ ⊥),
      (CoalescedBinSum.inl
        (CoalescedSum.inl m'
          (Lifted.up (PiObj.mk fun n ↦ Costrategy.residual (Costrategy.mkOp m f) m' n)) h₁)
        h₂ : sigPlusDCPOObj E X (Costrategy.toPointedDCPO E X)) =
      CoalescedBinSum.inl
        (CoalescedSum.inl m (Lifted.up (PiObj.mk f)) (Lifted.up_ne_bot _))
        (fun h ↦ by cases h) := by
    rintro m rfl _ _
    have hres : (fun n ↦ Costrategy.residual (Costrategy.mkOp m f) m n) = f :=
      funext fun n ↦ Costrategy.residual_mkOp m f n
    simp only [hres]
  exact haux _ hEq _ _

/-- Order isomorphism between $\hat{E}\bar{S}_E(X) \oplus X_\bot$ and $\bar{S}_E(X)$
witnessing that $[\hat{c}^E_X, \hat{\eta}^E_X]$ and $\hat{d}^E_X$ are mutual inverses
(`main.tex:1241-1243`). -/
@[expose]
noncomputable def costrategyOrderIso (E : EffectSignature.{u}) (X : Type u) :
    (sigPlusDCPOFunctor E X).obj (Costrategy.toPointedDCPO E X) ≃o
      Costrategy.toPointedDCPO E X where
  toFun := costrategyAlgFun E X
  invFun := costrategyCoalgFun E X
  left_inv z := by
    cases z with
    | bot => exact costrategyCoalgFun_bot E X
    | inl a ha =>
      cases a with
      | bot => exact (ha rfl).elim
      | inl m x hx =>
        cases x with
        | bot => exact (hx rfl).elim
        | up g => exact costrategyCoalgFun_mkOp E X m g.apply
    | inr b hb =>
      cases b with
      | bot => exact (hb rfl).elim
      | up x => exact costrategyCoalgFun_singleRet E X x.val
  right_inv σ := by
    classical
    unfold costrategyCoalgFun
    by_cases hm : ∃ m : E.A, Coplay.op m ∈ σ
    · rw [dite_eq_left_of_eq_true (eq_true hm)]
      exact (Costrategy.eq_mkOp_residual_of_op_mem (Classical.choose_spec hm)).symm
    · rw [dite_eq_right_of_eq_false (eq_false hm)]
      by_cases hx : ∃ x : X, Coplay.ret x ∈ σ
      · rw [dite_eq_left_of_eq_true (eq_true hx)]
        exact (Costrategy.eq_singleRet_of_ret_mem (Classical.choose_spec hx)).symm
      · rw [dite_eq_right_of_eq_false (eq_false hx)]
        symm
        change σ = ⊥
        rw [Costrategy.eq_bot_iff]
        intro s hs
        cases s with
        | ret x => exact hx ⟨x, hs⟩
        | op m => exact hm ⟨m, hs⟩
        | step m _ _ => exact hm ⟨m, Costrategy.op_mem_of_step_mem hs⟩
  map_rel_iff' {z₁ z₂} := by
    change costrategyAlgFun E X z₁ ≤ costrategyAlgFun E X z₂ ↔ z₁ ≤ z₂
    cases z₁ with
    | bot =>
      simp only [costrategyAlgFun, bot_le, true_iff]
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
              have hmem : Coplay.op (X := X) m₁ ∈ (⊥ : Costrategy E X) :=
                h (Costrategy.op_mem_mkOp m₁ g₁.apply)
              exact hmem.elim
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
                  have hm : m₁ = m₂ := by
                    have hmem : Coplay.op (X := X) m₁ ∈ Costrategy.mkOp m₂ g₂.apply :=
                      h (Costrategy.op_mem_mkOp m₁ g₁.apply)
                    rcases hmem with h1 | ⟨_, _, h2, _⟩
                    · cases h1; rfl
                    · cases h2
                  subst hm
                  exact CoalescedBinSum.Le.inl
                    (CoalescedSum.Le.inl (Lifted.Le.up (Costrategy.mkOp_le_mkOp_iff.mp h)))
                · intro h
                  cases h with
                  | inl h1 =>
                    cases h1 with
                    | inl h2 =>
                      cases h2 with
                      | up h3 => exact Costrategy.mkOp_mono h3
          | inr b₂ hb₂ =>
            cases b₂ with
            | bot => exact (hb₂ rfl).elim
            | up x₂ =>
              constructor
              · intro h
                have hmem : Coplay.op (X := X) m₁ ∈ Costrategy.singleRet (E := E) x₂.val :=
                  h (Costrategy.op_mem_mkOp m₁ g₁.apply)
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
            have hmem : Coplay.ret (E := E) x₁.val ∈ (⊥ : Costrategy E X) := h rfl
            exact hmem.elim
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
                have hmem : Coplay.ret (E := E) x₁.val ∈ Costrategy.mkOp m₂ g₂.apply := h rfl
                rcases hmem with h1 | ⟨_, _, h2, _⟩
                · cases h1
                · cases h2
              · intro h; cases h
        | inr b₂ hb₂ =>
          cases b₂ with
          | bot => exact (hb₂ rfl).elim
          | up x₂ =>
            constructor
            · intro h
              have hmem : Coplay.ret (E := E) x₁.val ∈ Costrategy.singleRet (E := E) x₂.val := h rfl
              have hEq : x₁.val = x₂.val := Coplay.ret.inj hmem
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

/-- Canonical isomorphism $\hat{E}\bar{S}_E(X) \oplus X_\bot \cong \bar{S}_E(X)$ in
$\mathbf{DCPO}_{\bot!}$ (`main.tex:1174, 1203-1251`). -/
@[expose]
noncomputable def costrategyIso (E : EffectSignature.{u}) (X : Type u) :
    (sigPlusDCPOFunctor E X).obj (Costrategy.toPointedDCPO E X) ≅
      Costrategy.toPointedDCPO E X :=
  PointedDCPO.isoOfOrderIso (costrategyOrderIso E X)

/-- The algebra $\langle \bar{S}_E(X), [\hat{c}^E_X, \hat{\eta}^E_X] \rangle$ for
$Y \mapsto \hat{E} Y \oplus X_\bot$ (`main.tex:1210-1221`). -/
@[expose]
noncomputable def costrategyAlg (E : EffectSignature.{u}) (X : Type u) :
    Endofunctor.Algebra (sigPlusDCPOFunctor E X) where
  a := Costrategy.toPointedDCPO E X
  str := (costrategyIso E X).hom

/-- The coalgebra $\langle \bar{S}_E(X), \hat{d}^E_X \rangle$ for
$Y \mapsto \hat{E} Y \oplus X_\bot$ (`main.tex:1227-1240`). -/
@[expose]
noncomputable def costrategyCoalg (E : EffectSignature.{u}) (X : Type u) :
    Endofunctor.Coalgebra (sigPlusDCPOFunctor E X) where
  V := Costrategy.toPointedDCPO E X
  str := (costrategyIso E X).inv

/-- The algebra structure map equals the coproduct cotupling $[\hat{c}^E_X, \hat{\eta}^E_X]$. -/
theorem costrategyAlg_str_eq_binDesc (E : EffectSignature.{u}) (X : Type u) :
    (costrategyAlg E X).str =
      PointedDCPO.binDesc
        (PointedDCPO.binInl _ _ ≫ (costrategyIso E X).hom)
        (PointedDCPO.binInr _ _ ≫ (costrategyIso E X).hom) :=
  PointedDCPO.binDesc_unique _ _ _ rfl rfl

/-- The coalgebra structure map is the inverse of the algebra structure map (`main.tex:1243`). -/
theorem costrategy_alg_inv_eq_coalg (E : EffectSignature.{u}) (X : Type u) :
    (costrategyIso E X).inv = (costrategyCoalg E X).str :=
  rfl

/-- The $k$-th truncation iterate `truncIter (costrategyIso E X) k` coincides with depth-$k$
coplay truncation `Costrategy.truncHom E X k`. -/
theorem truncIter_costrategyIso (E : EffectSignature.{u}) (X : Type u) (k : ℕ) :
    truncIter (costrategyIso E X) k = Costrategy.truncHom E X k := by
  induction k with
  | zero =>
    apply PointedDCPO.hom_ext
    intro σ
    exact (Costrategy.trunc_zero σ).symm
  | succ k ih =>
    apply PointedDCPO.hom_ext
    intro σ
    change costrategyAlgFun E X
        ((sigPlusDCPOFunctor E X).map (truncIter (costrategyIso E X) k)
          (costrategyCoalgFun E X σ)) = Costrategy.trunc (k + 1) σ
    rw [ih]
    classical
    by_cases hm : ∃ m : E.A, Coplay.op m ∈ σ
    · obtain ⟨m, hm⟩ := hm
      have hσ : σ = Costrategy.mkOp m (fun n ↦ Costrategy.residual σ m n) :=
        Costrategy.eq_mkOp_residual_of_op_mem hm
      conv_lhs => rw [hσ, costrategyCoalgFun_mkOp]
      change costrategyAlgFun E X
          (PointedDCPO.binInl _ _
            (sigDCPOMap E (Costrategy.truncHom E X k)
              (CoalescedSum.inl m
                (Lifted.up ⟨fun n ↦ Costrategy.residual σ m n⟩)
                (Lifted.up_ne_bot _)))) = _
      rw [sigDCPOMap_inl_up, PointedDCPO.binInl_of_ne_bot _ _ (fun h ↦ by cases h)]
      change Costrategy.mkOp m (fun n ↦ Costrategy.trunc k (Costrategy.residual σ m n)) = _
      conv_rhs => rw [hσ, Costrategy.trunc_succ_mkOp]
    · by_cases hx : ∃ x : X, Coplay.ret x ∈ σ
      · obtain ⟨x, hx⟩ := hx
        have hσ : σ = Costrategy.singleRet x := Costrategy.eq_singleRet_of_ret_mem hx
        rw [hσ, costrategyCoalgFun_singleRet, Costrategy.trunc_succ_singleRet]
        change costrategyAlgFun E X
            (PointedDCPO.binInr _ _ (Lifted.up ⟨x⟩)) = _
        rw [PointedDCPO.binInr_of_ne_bot _ _ (Lifted.up_ne_bot _)]
        rfl
      · have hσ : σ = ⊥ := by
          rw [Costrategy.eq_bot_iff]
          intro s hs
          cases s with
          | ret x => exact hx ⟨x, hs⟩
          | op m => exact hm ⟨m, hs⟩
          | step m _ _ => exact hm ⟨m, Costrategy.op_mem_of_step_mem hs⟩
        rw [hσ, costrategyCoalgFun_bot, Costrategy.trunc_bot]
        rfl

/-- Minimal invariance of `costrategyIso E X` (`⨆ k, truncIter (costrategyIso E X) k = 𝟙`). -/
theorem minimalInvariant_costrategyIso (E : EffectSignature.{u}) (X : Type u) :
    ⨆ k, truncIter (costrategyIso E X) k = 𝟙 (Costrategy.toPointedDCPO E X) := by
  simp_rw [truncIter_costrategyIso]
  exact Costrategy.iSup_truncHom E X

/-- Theorem `\ref{thm:stratspec}` (initial algebra half, `main.tex:1203-1251`):
$\langle \bar{S}_E(X), [\hat{c}^E_X, \hat{\eta}^E_X] \rangle$ is the initial algebra of
$Y \mapsto \hat{E} Y \oplus X_\bot$ in $\mathbf{DCPO}_{\bot!}$, for every effect signature $E$
and set $X$. -/
noncomputable def costrategyAlg_isInitial (E : EffectSignature.{u}) (X : Type u) :
    Limits.IsInitial (costrategyAlg E X) :=
  isInitial_of_minimalInvariant
    (locallyContinuous_sigPlusDCPOFunctor E X)
    (costrategyIso E X)
    (minimalInvariant_costrategyIso E X)

/-- Theorem `\ref{thm:stratspec}` (terminal coalgebra half, `main.tex:1203-1251`):
$\langle \bar{S}_E(X), \hat{d}^E_X \rangle$ is the terminal coalgebra of
$Y \mapsto \hat{E} Y \oplus X_\bot$ in $\mathbf{DCPO}_{\bot!}$, for every effect signature $E$
and set $X$. -/
noncomputable def costrategyCoalg_isTerminal (E : EffectSignature.{u}) (X : Type u) :
    Limits.IsTerminal (costrategyCoalg E X) :=
  isTerminal_of_minimalInvariant
    (locallyContinuous_sigPlusDCPOFunctor E X)
    (costrategyIso E X)
    (minimalInvariant_costrategyIso E X)

end Papers.arxiv_2211_01841
