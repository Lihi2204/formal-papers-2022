module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jouko Väänänen, "An atom's worth of
   anonymity", arXiv:2210.07834 (v1), https://arxiv.org/abs/2210.07834. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07834.Atoms
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Axiomatization, Soundness, and Completeness for Simple $k$-Anonymity Atoms

Formalization under standard Lean axioms of Section 3 (Definition 4 `\label{a}` and Theorem 2)
of Jouko Väänänen, *"An atom's worth of anonymity"* (`arXiv:2210.07834v1`):

1. **General $k$-Anonymity Calculus and Soundness** (`KAnonDerives`, `modelsKAnon_append_mul`,
   `kAnonDerives_sound`): inductive axiomatization of $k$-anonymity atoms $x \mathbin{\Upsilon}_k y$
   featuring permutation (`A1`), monotonicity (`A2`), cancellation (`A3`), guarded ex falso (`A4`
   for $k \ge 2$), and the $n$-ary product chain rule (`A5`), together with derived binary rules
   (`kAnon_a1_left`, `kAnon_a1_right`, `kAnon_a2`, `kAnon_a3`, `kAnon_a4`, `kAnon_a5_binary`),
   full team-semantic soundness, and finite countermodels (`not_kAnon_a4_zero`, `not_kAnon_a4_one`)
   showing that unguarded `A4` fails for $k \in \{0, 1\}$.
2. **Simple $k$-Anonymity Calculus and Completeness** (`SimpleKAnonDerives`,
   `simpleKAnonDerives_sound`, `simpleKAnonDerives_complete_of_two_le`,
   `simpleKAnonDerives_iff_semantic_of_two_le`): the subsystem for simple $k$-anonymity atoms
   ($|y| = 1$, omitting `A5`), its embedding into `KAnonDerives`, the empty-premise separation at
   $k = 1$ (`not_simpleKAnonDerives_one_of_empty`), and Väänänen's infinite natural-number
   countermodel completeness theorem for $k \ge 2$ over arbitrary variable types and model
   universes.
3. **Full-$k$ Simple Completeness and Finite-Set Formulation** (`SimpleKAnonDerives₀`,
   `simpleKAnonDerives₀_iff_semantic`, `SimpleSetKAnonDerives`,
   `simpleSetKAnonDerives_iff_semantic_of_two_le`): extending `SimpleKAnonDerives` with the
   zero-premise $1$-anonymity axiom `triv_one` to obtain soundness and completeness for all
   $k \in \mathbb{N}$, together with the finite-set calculus over `SetKAnonAtom` (`Finset V`).

## Main declarations

- `KAnonDerives`, `modelsKAnon_append_mul`, `kAnon_a1_left`, `kAnon_a1_right`, `kAnon_a2`,
  `kAnon_a3`, `kAnon_a4`, `kAnon_a5_binary`, `kAnonDerives_sound`, `not_kAnon_a4_zero`,
  `not_kAnon_a4_one`.
- `SimpleKAnonDerives`, `simpleKAnonDerives_to_kAnonDerives`, `simpleKAnonDerives_sound`,
  `not_simpleKAnonDerives_one_of_empty`, `simpleKAnonDerives_of_subset`,
  `simpleKAnonDerives_complete_of_two_le`, `simpleKAnonDerives_iff_semantic_of_two_le`.
- `SimpleKAnonDerives₀`, `simpleKAnonDerives_to_simpleKAnonDerives₀`,
  `simpleKAnonDerives₀_sound`, `simpleKAnonDerives₀_iff_semantic`.
- `SimpleSetKAnonDerives`, `simpleSetKAnonDerives_sound`,
  `simpleSetKAnonDerives_iff_semantic_of_two_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.07834v1`), Section 3:
- Definition 4: `KAnonDerives`, `kAnon_a1_left`, `kAnon_a1_right`, `kAnon_a2`,
  `kAnon_a3`, `kAnon_a4`, `kAnon_a5_binary`, `modelsKAnon_append_mul`, `kAnonDerives_sound`,
  `not_kAnon_a4_zero`, `not_kAnon_a4_one`.
- Theorem 2 (`main.tex:274–296`): `SimpleKAnonDerives`, `simpleKAnonDerives_to_kAnonDerives`,
  `simpleKAnonDerives_sound`, `not_simpleKAnonDerives_one_of_empty`,
  `simpleKAnonDerives_of_subset`, `simpleKAnonDerives_complete_of_two_le`,
  `simpleKAnonDerives_iff_semantic_of_two_le`, `SimpleKAnonDerives₀`,
  `simpleKAnonDerives_to_simpleKAnonDerives₀`, `simpleKAnonDerives₀_sound`,
  `simpleKAnonDerives₀_iff_semantic`, `SimpleSetKAnonDerives`, `simpleSetKAnonDerives_sound`,
  `simpleSetKAnonDerives_iff_semantic_of_two_le`.

## Formalization Notes

Two minor boundary conditions in `main.tex` (`arXiv:2210.07834v1`),
Section 3, are made explicit and resolved:
1. **Definition 4, rule `A4`**: Rule `A4` ($x \mathbin{\Upsilon}_k \implies \bot$) is
   stated without an explicit lower bound on $k$, whereas every team satisfies
   $x \mathbin{\Upsilon}_0 \emptyset$ and $x \mathbin{\Upsilon}_1 \emptyset$ (`not_kAnon_a4_zero`,
   `not_kAnon_a4_one` on `Set.univ : FirstOrder.Team (Fin 1) Unit`). Guarding `A4` by `2 ≤ k`
   makes the calculus sound (`kAnonDerives_sound`).
2. **Theorem 2 (`main.tex:274–296`)**: Theorem 2 is stated for arbitrary $k$ while its proof
   explicitly restricts to $k \ge 2$. When rule `A5` is omitted for simple atoms, the empty
   premise set $\Sigma = \emptyset$ derives no $1$-anonymity atoms
   (`not_simpleKAnonDerives_one_of_empty`), although $x \mathbin{\Upsilon}_1 y$ is valid in every
   team. Completeness holds as stated for all $k \ge 2$
   (`simpleKAnonDerives_iff_semantic_of_two_le`), and adding the zero-premise axiom `triv_one`
   ($\vdash x \mathbin{\Upsilon}_1 [y_0]$) restores completeness for all $k \in \mathbb{N}$
   (`simpleKAnonDerives₀_iff_semantic`).
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2210_07834

open FirstOrder (evalTuple)

section SemanticHelpers

variable {V : Type u} {M : Type v}

private lemma modelsKAnon_congr_mem {X : FirstOrder.Team V M} {k : ℕ} {x x' y y' : List V}
    (hx : ∀ w, w ∈ x ↔ w ∈ x') (hy : ∀ w, w ∈ y ↔ w ∈ y')
    (h : X.ModelsKAnon k x y) : X.ModelsKAnon k x' y' := by
  rw [FirstOrder.Team.modelsKAnon_iff_exists_fin_injective] at h ⊢
  intro s hs
  rcases h s hs with ⟨f, hfX, hfx, hfinj⟩
  refine ⟨f, hfX, fun i ↦ ?_, fun i j heq ↦ ?_⟩
  · exact FirstOrder.evalTuple_congr fun w hw ↦
      FirstOrder.evalTuple_eq_iff.mp (hfx i) w ((hx w).mpr hw)
  · apply hfinj
    exact FirstOrder.evalTuple_congr fun w hw ↦
      FirstOrder.evalTuple_eq_iff.mp heq w ((hy w).mp hw)

private lemma modelsKAnon_mono_append {X : FirstOrder.Team V M} {x y z u : List V} {k l : ℕ}
    (hlk : l ≤ k) (h : X.ModelsKAnon k (x ++ y) z) : X.ModelsKAnon l x (z ++ u) := by
  rw [FirstOrder.Team.modelsKAnon_iff_exists_fin_injective] at h ⊢
  intro s hs
  rcases h s hs with ⟨f, hfX, hfxy, hfinj⟩
  refine ⟨fun i ↦ f (Fin.castLE hlk i), fun i ↦ hfX (Fin.castLE hlk i),
    fun i ↦ ?_, fun i j heq ↦ ?_⟩
  · have h1 := hfxy (Fin.castLE hlk i)
    simp only [FirstOrder.evalTuple_append] at h1
    exact (List.append_inj h1 (by simp)).1
  · simp only [FirstOrder.evalTuple_append] at heq
    exact Fin.castLE_injective hlk (hfinj (List.append_inj heq (by simp)).1)

private lemma modelsKAnon_cancel_append {X : FirstOrder.Team V M} {x y z : List V} {k : ℕ}
    (h : X.ModelsKAnon k (x ++ y) (z ++ y)) : X.ModelsKAnon k (x ++ y) z := by
  rw [FirstOrder.Team.modelsKAnon_iff_exists_fin_injective] at h ⊢
  intro s hs
  rcases h s hs with ⟨f, hfX, hfxy, hfinj⟩
  refine ⟨f, hfX, hfxy, fun i j heq ↦ hfinj ?_⟩
  have h1 := hfxy i
  have h2 := hfxy j
  dsimp only at heq
  simp only [FirstOrder.evalTuple_append] at h1 h2 ⊢
  rw [heq, (List.append_inj h1 (by simp)).2, (List.append_inj h2 (by simp)).2]

private lemma eq_empty_of_modelsKAnon_nil {X : FirstOrder.Team V M} {k : ℕ} (hk : 2 ≤ k)
    {x : List V} (h : X.ModelsKAnon k x []) : X = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun s hs ↦ ?_
  rcases (FirstOrder.Team.modelsKAnon_iff_exists_fin_injective X k x []).mp h s hs with
    ⟨f, _, _, hfinj⟩
  have h01 : (⟨0, by omega⟩ : Fin k) = ⟨1, by omega⟩ := hfinj rfl
  exact Nat.zero_ne_one (congrArg Fin.val h01)

/-- Binary product rule for $k$-anonymity atoms (`A5` for $n = 2$): if a team satisfies
$x \mathbin{\Upsilon}_{k_1} y_1$ and $x y_1 \mathbin{\Upsilon}_{k_2} y_2$, then it satisfies
$x \mathbin{\Upsilon}_{k_1 k_2} y_1 y_2$. -/
theorem modelsKAnon_append_mul {X : FirstOrder.Team V M} {k₁ k₂ : ℕ} {x y₁ y₂ : List V}
    (h₁ : X.ModelsKAnon k₁ x y₁) (h₂ : X.ModelsKAnon k₂ (x ++ y₁) y₂) :
    X.ModelsKAnon (k₁ * k₂) x (y₁ ++ y₂) := by
  rw [FirstOrder.Team.modelsKAnon_iff_exists_fin_injective] at h₁ h₂ ⊢
  intro s hs
  rcases h₁ s hs with ⟨f₁, hf₁X, hf₁x, hf₁inj⟩
  have hex : ∀ i : Fin k₁, ∃ f₂ : Fin k₂ → FirstOrder.Assignment V M,
      (∀ j, f₂ j ∈ X) ∧
      (∀ j, evalTuple (f₂ j) (x ++ y₁) = evalTuple (f₁ i) (x ++ y₁)) ∧
      Function.Injective (fun j ↦ evalTuple (f₂ j) y₂) :=
    fun i ↦ h₂ (f₁ i) (hf₁X i)
  choose f₂ hf₂X hf₂xy hf₂inj using hex
  refine ⟨fun p ↦ f₂ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2,
    fun p ↦ hf₂X _ _, fun p ↦ ?_, fun p₁ p₂ heq ↦ ?_⟩
  · have hxy := hf₂xy (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
    simp only [FirstOrder.evalTuple_append] at hxy
    exact (List.append_inj hxy (by simp)).1.trans (hf₁x _)
  · simp only [FirstOrder.evalTuple_append] at heq
    rcases List.append_inj heq (by simp) with ⟨hy₁, hy₂⟩
    have hq1 := hf₂xy (finProdFinEquiv.symm p₁).1 (finProdFinEquiv.symm p₁).2
    have hq2 := hf₂xy (finProdFinEquiv.symm p₂).1 (finProdFinEquiv.symm p₂).2
    simp only [FirstOrder.evalTuple_append] at hq1 hq2
    have hfst : (finProdFinEquiv.symm p₁).1 = (finProdFinEquiv.symm p₂).1 :=
      hf₁inj (((List.append_inj hq1 (by simp)).2).symm.trans
        (hy₁.trans (List.append_inj hq2 (by simp)).2))
    have hsnd : (finProdFinEquiv.symm p₁).2 = (finProdFinEquiv.symm p₂).2 := by
      have hy₂' :
          evalTuple (f₂ (finProdFinEquiv.symm p₂).1 (finProdFinEquiv.symm p₁).2) y₂ =
            evalTuple (f₂ (finProdFinEquiv.symm p₂).1 (finProdFinEquiv.symm p₂).2) y₂ := by
        rw [hfst] at hy₂
        exact hy₂
      exact hf₂inj (finProdFinEquiv.symm p₂).1 hy₂'
    exact finProdFinEquiv.symm.injective (Prod.ext hfst hsnd)

private lemma modelsKAnon_prod_chain {X : FirstOrder.Team V M} :
    ∀ (ys : List (List V)) (x : List V) (ks : List ℕ) (hlen : ys.length = ks.length),
      (∀ i : Fin ys.length, X.ModelsKAnon ks[i] (x ++ (ys.take i).flatten) ys[i]) →
      X.ModelsKAnon ks.prod x ys.flatten
  | [], x, [], _, _ => by
    simp [FirstOrder.Team.modelsKAnon_one]
  | y :: ys, x, k :: ks, hlen, h => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have h0 : X.ModelsKAnon k x y := by
      simpa using h ⟨0, Nat.zero_lt_succ _⟩
    have htail :
        ∀ j : Fin ys.length, X.ModelsKAnon ks[j] ((x ++ y) ++ (ys.take j).flatten) ys[j] := by
      intro j
      simpa [List.append_assoc] using h j.succ
    have ih := modelsKAnon_prod_chain ys (x ++ y) ks hlen htail
    simpa [List.prod_cons, List.flatten_cons] using modelsKAnon_append_mul h0 ih

end SemanticHelpers

/-! ### General $k$-Anonymity Calculus and Soundness -/

section GeneralCalculus

variable {V : Type u}

/-- Derivability $\Sigma \vdash x \mathbin{\Upsilon}_k y$ in the general $k$-anonymity calculus
(`main.tex`, Definition 4 `\label{a}`), with `A4` guarded by `2 ≤ k` and full $n$-ary product
rule `A5`. -/
inductive KAnonDerives (Γ : Set (KAnonAtom V)) : KAnonAtom V → Prop where
  /-- Hypothesis rule: every atom in $\Sigma$ is derivable. -/
  | hyp {a : KAnonAtom V} : a ∈ Γ → KAnonDerives Γ a
  /-- Left permutation (`A1`). -/
  | perm_left {x x' : List V} {k : ℕ} {y : List V} :
      x.Perm x' → KAnonDerives Γ (x, k, y) → KAnonDerives Γ (x', k, y)
  /-- Right permutation (`A1`). -/
  | perm_right {x : List V} {k : ℕ} {y y' : List V} :
      y.Perm y' → KAnonDerives Γ (x, k, y) → KAnonDerives Γ (x, k, y')
  /-- Left contraction of adjacent duplicates. -/
  | contract_left {a : V} {x : List V} {k : ℕ} {y : List V} :
      KAnonDerives Γ (a :: a :: x, k, y) → KAnonDerives Γ (a :: x, k, y)
  /-- Left duplication of an attribute. -/
  | dup_left {a : V} {x : List V} {k : ℕ} {y : List V} :
      KAnonDerives Γ (a :: x, k, y) → KAnonDerives Γ (a :: a :: x, k, y)
  /-- Right contraction of adjacent duplicates. -/
  | contract_right {a : V} {x : List V} {k : ℕ} {y : List V} :
      KAnonDerives Γ (x, k, a :: a :: y) → KAnonDerives Γ (x, k, a :: y)
  /-- Monotonicity (`A2`): weakening left attributes, right attributes, and anonymity threshold. -/
  | mono {x y z u : List V} {k l : ℕ} :
      l ≤ k → KAnonDerives Γ (x ++ y, k, z) → KAnonDerives Γ (x, l, z ++ u)
  /-- Cancellation (`A3`): cancelling shared suffix attributes from the right. -/
  | cancel {x y z : List V} {k : ℕ} :
      KAnonDerives Γ (x ++ y, k, z ++ y) → KAnonDerives Γ (x ++ y, k, z)
  /-- Ex falso (`A4`, guarded by `2 ≤ k`): an empty right tuple with `k ≥ 2` derives any atom. -/
  | ex_falso {x w v : List V} {k l : ℕ} :
      2 ≤ k → KAnonDerives Γ (x, k, []) → KAnonDerives Γ (w, l, v)
  /-- $n$-ary product chain rule (`A5`). -/
  | prod_chain {x : List V} {ys : List (List V)} {ks : List ℕ} (hlen : ys.length = ks.length) :
      (∀ i : Fin ys.length, KAnonDerives Γ (x ++ (ys.take i).flatten, ks[i], ys[i])) →
      KAnonDerives Γ (x, ks.prod, ys.flatten)

/-- Derived left permutation rule (`A1`):
$xy \mathbin{\Upsilon}_k z \vdash yx \mathbin{\Upsilon}_k z$. -/
theorem kAnon_a1_left {Γ : Set (KAnonAtom V)} {x y z : List V} {k : ℕ}
    (h : KAnonDerives Γ (x ++ y, k, z)) : KAnonDerives Γ (y ++ x, k, z) :=
  KAnonDerives.perm_left List.perm_append_comm h

/-- Derived right permutation rule (`A1`):
$x \mathbin{\Upsilon}_k zu \vdash x \mathbin{\Upsilon}_k uz$. -/
theorem kAnon_a1_right {Γ : Set (KAnonAtom V)} {x z u : List V} {k : ℕ}
    (h : KAnonDerives Γ (x, k, z ++ u)) : KAnonDerives Γ (x, k, u ++ z) :=
  KAnonDerives.perm_right List.perm_append_comm h

/-- Derived monotonicity rule (`A2`): $xy \mathbin{\Upsilon}_k z \vdash x \mathbin{\Upsilon}_l zu$
for $l \le k$. -/
theorem kAnon_a2 {Γ : Set (KAnonAtom V)} {x y z u : List V} {k l : ℕ} (hlk : l ≤ k)
    (h : KAnonDerives Γ (x ++ y, k, z)) : KAnonDerives Γ (x, l, z ++ u) :=
  KAnonDerives.mono hlk h

/-- Derived cancellation rule (`A3`):
$xy \mathbin{\Upsilon}_k zy \vdash xy \mathbin{\Upsilon}_k z$. -/
theorem kAnon_a3 {Γ : Set (KAnonAtom V)} {x y z : List V} {k : ℕ}
    (h : KAnonDerives Γ (x ++ y, k, z ++ y)) : KAnonDerives Γ (x ++ y, k, z) :=
  KAnonDerives.cancel h

/-- Derived ex falso rule (`A4`, guarded by `2 ≤ k`):
$x \mathbin{\Upsilon}_k \emptyset \vdash w \mathbin{\Upsilon}_l v$. -/
theorem kAnon_a4 {Γ : Set (KAnonAtom V)} {x w v : List V} {k l : ℕ} (hk : 2 ≤ k)
    (h : KAnonDerives Γ (x, k, [])) : KAnonDerives Γ (w, l, v) :=
  KAnonDerives.ex_falso hk h

/-- Derived binary product rule (`A5` for $n = 2$):
from $x \mathbin{\Upsilon}_{k_1} y_1$ and $x y_1 \mathbin{\Upsilon}_{k_2} y_2$, derive
$x \mathbin{\Upsilon}_{k_1 k_2} y_1 y_2$. -/
theorem kAnon_a5_binary {Γ : Set (KAnonAtom V)} {x y₁ y₂ : List V} {k₁ k₂ : ℕ}
    (h₁ : KAnonDerives Γ (x, k₁, y₁)) (h₂ : KAnonDerives Γ (x ++ y₁, k₂, y₂)) :
    KAnonDerives Γ (x, k₁ * k₂, y₁ ++ y₂) := by
  have hchain := KAnonDerives.prod_chain (Γ := Γ) (x := x) (ys := [y₁, y₂]) (ks := [k₁, k₂]) rfl
    (fun i ↦ by
      rcases i with ⟨_ | _ | n, hn⟩
      · simpa using h₁
      · simpa using h₂
      · simp at hn)
  simpa using hchain

/-- Soundness of the general $k$-anonymity calculus `KAnonDerives`: every derivable atom holds in
every team satisfying all premises in $\Sigma$. -/
theorem kAnonDerives_sound {Γ : Set (KAnonAtom V)} {a : KAnonAtom V}
    (hd : KAnonDerives Γ a) {M : Type v} (X : FirstOrder.Team V M)
    (hΓ : ∀ b ∈ Γ, Team.ModelsKAnonAtom X b) : Team.ModelsKAnonAtom X a := by
  induction hd with
  | hyp ha => exact hΓ _ ha
  | perm_left hp _ ih =>
    exact modelsKAnon_congr_mem (fun _ ↦ hp.mem_iff) (fun _ ↦ Iff.rfl) ih
  | perm_right hp _ ih =>
    exact modelsKAnon_congr_mem (fun _ ↦ Iff.rfl) (fun _ ↦ hp.mem_iff) ih
  | contract_left _ ih =>
    exact modelsKAnon_congr_mem (by simp) (fun _ ↦ Iff.rfl) ih
  | dup_left _ ih =>
    exact modelsKAnon_congr_mem (by simp) (fun _ ↦ Iff.rfl) ih
  | contract_right _ ih =>
    exact modelsKAnon_congr_mem (fun _ ↦ Iff.rfl) (by simp) ih
  | mono hlk _ ih =>
    exact modelsKAnon_mono_append hlk ih
  | cancel _ ih =>
    exact modelsKAnon_cancel_append ih
  | ex_falso hk _ ih =>
    rw [team_modelsKAnonAtom_iff, eq_empty_of_modelsKAnon_nil hk ih]
    exact FirstOrder.Team.modelsKAnon_empty _ _ _
  | prod_chain hlen _ ih =>
    exact modelsKAnon_prod_chain _ _ _ hlen ih

private theorem univ_fin1_unit_not_modelsKAnon_two :
    ¬ FirstOrder.Team.ModelsKAnon (Set.univ : FirstOrder.Team (Fin 1) Unit) 2 [] [0] := by
  rw [FirstOrder.Team.modelsKAnon_iff_exists_fin_injective]
  intro h
  rcases h (fun _ ↦ ()) (Set.mem_univ _) with ⟨f, _, _, hfinj⟩
  have heq : evalTuple (f 0) [0] = evalTuple (f 1) [0] := rfl
  exact absurd (congrArg Fin.val (hfinj heq)) (by decide)

/-- Counterexample showing unguarded `A4` ($x \mathbin{\Upsilon}_0 \emptyset \implies \bot$) is
unsound at $k = 0$ on `Set.univ : FirstOrder.Team (Fin 1) Unit`. -/
theorem not_kAnon_a4_zero :
    ¬ (∀ (x w v : List (Fin 1)) (l : ℕ),
      FirstOrder.Team.ModelsKAnon (Set.univ : FirstOrder.Team (Fin 1) Unit) 0 x [] →
        FirstOrder.Team.ModelsKAnon (Set.univ : FirstOrder.Team (Fin 1) Unit) l w v) := by
  intro h
  exact univ_fin1_unit_not_modelsKAnon_two
    (h [0] [] [0] 2 (FirstOrder.Team.modelsKAnon_zero _ _ _))

/-- Counterexample showing unguarded `A4` ($x \mathbin{\Upsilon}_1 \emptyset \implies \bot$) is
unsound at $k = 1$ on `Set.univ : FirstOrder.Team (Fin 1) Unit`. -/
theorem not_kAnon_a4_one :
    ¬ (∀ (x w v : List (Fin 1)) (l : ℕ),
      FirstOrder.Team.ModelsKAnon (Set.univ : FirstOrder.Team (Fin 1) Unit) 1 x [] →
        FirstOrder.Team.ModelsKAnon (Set.univ : FirstOrder.Team (Fin 1) Unit) l w v) := by
  intro h
  exact univ_fin1_unit_not_modelsKAnon_two
    (h [0] [] [0] 2 (FirstOrder.Team.modelsKAnon_one _ _ _))

end GeneralCalculus

/-! ### Simple $k$-Anonymity Calculus and Theorem 2 -/

section SimpleCalculus

variable {V : Type u}

/-- Derivability $\Sigma \vdash x \mathbin{\Upsilon}_k y$ in the simple $k$-anonymity calculus
(`main.tex`, Theorem 2), restricting `A2`–`A4` to simple atoms (`|y| = 1`) and omitting `A5`. -/
inductive SimpleKAnonDerives (Γ : Set (KAnonAtom V)) : KAnonAtom V → Prop where
  /-- Hypothesis rule: every atom in $\Sigma$ is derivable. -/
  | hyp {a : KAnonAtom V} : a ∈ Γ → SimpleKAnonDerives Γ a
  /-- Left permutation (`A1`). -/
  | perm_left {x x' : List V} {k : ℕ} {y : List V} :
      x.Perm x' → SimpleKAnonDerives Γ (x, k, y) → SimpleKAnonDerives Γ (x', k, y)
  /-- Left contraction of adjacent duplicates. -/
  | contract_left {a : V} {x : List V} {k : ℕ} {y : List V} :
      SimpleKAnonDerives Γ (a :: a :: x, k, y) → SimpleKAnonDerives Γ (a :: x, k, y)
  /-- Left duplication of an attribute. -/
  | dup_left {a : V} {x : List V} {k : ℕ} {y : List V} :
      SimpleKAnonDerives Γ (a :: x, k, y) → SimpleKAnonDerives Γ (a :: a :: x, k, y)
  /-- Monotonicity (`A2`) for simple atoms. -/
  | mono_simple {x y : List V} {z₀ : V} {k l : ℕ} :
      l ≤ k → SimpleKAnonDerives Γ (x ++ y, k, [z₀]) → SimpleKAnonDerives Γ (x, l, [z₀])
  /-- Cancellation (`A3`) eliminating the single right attribute `[y₀]`. -/
  | cancel_empty {x : List V} {y₀ : V} {k : ℕ} :
      SimpleKAnonDerives Γ (x ++ [y₀], k, [y₀]) → SimpleKAnonDerives Γ (x ++ [y₀], k, [])
  /-- Ex falso (`A4`, guarded by `2 ≤ k`) for simple atoms. -/
  | ex_falso {x w : List V} {v₀ : V} {k l : ℕ} :
      2 ≤ k → SimpleKAnonDerives Γ (x, k, []) → SimpleKAnonDerives Γ (w, l, [v₀])

/-- Every derivation in `SimpleKAnonDerives` embeds into `KAnonDerives`. -/
theorem simpleKAnonDerives_to_kAnonDerives {Γ : Set (KAnonAtom V)} {a : KAnonAtom V}
    (hd : SimpleKAnonDerives Γ a) : KAnonDerives Γ a := by
  induction hd with
  | hyp ha => exact KAnonDerives.hyp ha
  | perm_left hp _ ih => exact KAnonDerives.perm_left hp ih
  | contract_left _ ih => exact KAnonDerives.contract_left ih
  | dup_left _ ih => exact KAnonDerives.dup_left ih
  | mono_simple hlk _ ih => simpa using KAnonDerives.mono (u := []) hlk ih
  | cancel_empty _ ih => simpa using KAnonDerives.cancel (z := []) ih
  | ex_falso hk _ ih => exact KAnonDerives.ex_falso hk ih

/-- Soundness of the simple $k$-anonymity calculus `SimpleKAnonDerives`. -/
theorem simpleKAnonDerives_sound {Γ : Set (KAnonAtom V)} {a : KAnonAtom V}
    (hd : SimpleKAnonDerives Γ a) {M : Type v} (X : FirstOrder.Team V M)
    (hΓ : ∀ b ∈ Γ, Team.ModelsKAnonAtom X b) : Team.ModelsKAnonAtom X a :=
  kAnonDerives_sound (simpleKAnonDerives_to_kAnonDerives hd) X hΓ

private lemma not_simpleKAnonDerives_of_empty {a : KAnonAtom V} :
    ¬ SimpleKAnonDerives (∅ : Set (KAnonAtom V)) a := by
  intro hd
  induction hd with
  | hyp ha => exact False.elim ha
  | perm_left _ _ ih | contract_left _ ih | dup_left _ ih | mono_simple _ _ ih
  | cancel_empty _ ih | ex_falso _ _ ih => exact ih

/-- From the empty premise set $\Sigma = \emptyset$, the simple calculus without `A5` cannot derive
`([0], 1, [1])`, demonstrating that completeness at $k = 1$ requires a zero-premise axiom. -/
theorem not_simpleKAnonDerives_one_of_empty :
    ¬ SimpleKAnonDerives (∅ : Set (KAnonAtom (Fin 2))) ([0], 1, [1]) :=
  not_simpleKAnonDerives_of_empty

private lemma simple_cons_of_mem {Γ : Set (KAnonAtom V)} {w : V} {u : List V}
    {l : ℕ} {v₀ : V} (hw : w ∈ u) (h : SimpleKAnonDerives Γ (u, l, [v₀])) :
    SimpleKAnonDerives Γ (w :: u, l, [v₀]) := by
  rcases List.append_of_mem hw with ⟨u₁, u₂, rfl⟩
  have hmid := List.perm_middle (l₁ := u₁) (a := w) (l₂ := u₂)
  exact SimpleKAnonDerives.perm_left (List.Perm.cons w hmid.symm)
    (SimpleKAnonDerives.dup_left (SimpleKAnonDerives.perm_left hmid h))

private lemma simple_append_of_subset {Γ : Set (KAnonAtom V)} {u : List V}
    {l : ℕ} {v₀ : V} (h : SimpleKAnonDerives Γ (u, l, [v₀])) :
    ∀ x : List V, (∀ w ∈ x, w ∈ u) → SimpleKAnonDerives Γ (x ++ u, l, [v₀])
  | [], _ => h
  | w :: x, hsub => by
    have hw : w ∈ u := hsub w (by simp)
    have hsub' : ∀ z ∈ x, z ∈ u := fun z hz ↦ hsub z (by simp [hz])
    exact simple_cons_of_mem (List.mem_append_right x hw) (simple_append_of_subset h x hsub')

/-- Weakening/subset derivation lemma for `SimpleKAnonDerives`: if $(u, l, [v_0])$ is derivable,
$k \le l$, every attribute of $x$ appears in $u$, and either $v_0 = y_0$ or $v_0 \in u$ (with
$2 \le l$), then $(x, k, [y_0])$ is derivable. -/
theorem simpleKAnonDerives_of_subset {Γ : Set (KAnonAtom V)}
    {u x : List V} {l k : ℕ} {v₀ y₀ : V}
    (hd : SimpleKAnonDerives Γ (u, l, [v₀])) (hkl : k ≤ l)
    (hsub : ∀ w ∈ x, w ∈ u) (hv₀ : v₀ ∈ u ∨ v₀ = y₀) (hl : v₀ ∈ u → 2 ≤ l) :
    SimpleKAnonDerives Γ (x, k, [y₀]) := by
  rcases hv₀ with hv₀u | rfl
  · rcases List.append_of_mem hv₀u with ⟨u₁, u₂, rfl⟩
    have hp : (u₁ ++ v₀ :: u₂).Perm ((u₁ ++ u₂) ++ [v₀]) := by
      simpa [List.append_assoc] using
        List.Perm.append_left u₁ (List.perm_append_comm (l₁ := [v₀]) (l₂ := u₂))
    have hnil : SimpleKAnonDerives Γ ((u₁ ++ u₂) ++ [v₀], l, []) :=
      SimpleKAnonDerives.cancel_empty (SimpleKAnonDerives.perm_left hp hd)
    exact SimpleKAnonDerives.ex_falso (hl hv₀u) hnil
  · exact SimpleKAnonDerives.mono_simple hkl (simple_append_of_subset hd x hsub)

private lemma not_fin_lt_injective {k : ℕ} (hk : 2 ≤ k) (g : Fin k → Fin (k - 1)) :
    ¬ Function.Injective g := by
  intro hinj
  have hcard := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Completeness of `SimpleKAnonDerives` for simple $k$-anonymity atoms when `2 ≤ k`
(`main.tex`, Theorem 2), constructed via the infinite countermodel over `ULift.{v} ℕ`. -/
theorem simpleKAnonDerives_complete_of_two_le {Γ : Set (KAnonAtom V)}
    (hΓ : ∀ a ∈ Γ, a.IsSimple) {k : ℕ} (hk : 2 ≤ k) {x : List V} {y₀ : V}
    (hsem : ∀ (M : Type v) (X : FirstOrder.Team V M),
      (∀ a ∈ Γ, Team.ModelsKAnonAtom X a) → X.ModelsKAnon k x [y₀]) :
    SimpleKAnonDerives Γ (x, k, [y₀]) := by
  classical
  by_contra hnd
  let M₀ : Type v := ULift.{v} ℕ
  let X : FirstOrder.Team V M₀ :=
    { s : FirstOrder.Assignment V M₀ | (∃ z ∈ x, (s z).down ≠ 0) ∨ (s y₀).down ≤ k - 2 }
  have hXΓ : ∀ a ∈ Γ, Team.ModelsKAnonAtom X a := by
    intro a ha
    rcases a with ⟨u, l, v⟩
    have hvlen : v.length = 1 := hΓ (u, l, v) ha
    rcases List.length_eq_one_iff.mp hvlen with ⟨v₀, rfl⟩
    rw [team_modelsKAnonAtom_iff]
    by_cases hl2 : 2 ≤ l
    · have hv₀u : v₀ ∉ u := by
        intro hv₀u
        rcases List.append_of_mem hv₀u with ⟨u₁, u₂, rfl⟩
        have hp : (u₁ ++ v₀ :: u₂).Perm ((u₁ ++ u₂) ++ [v₀]) := by
          simpa [List.append_assoc] using
            List.Perm.append_left u₁ (List.perm_append_comm (l₁ := [v₀]) (l₂ := u₂))
        have hnil : SimpleKAnonDerives Γ ((u₁ ++ u₂) ++ [v₀], l, []) :=
          SimpleKAnonDerives.cancel_empty
            (SimpleKAnonDerives.perm_left hp (SimpleKAnonDerives.hyp ha))
        exact hnd (SimpleKAnonDerives.ex_falso hl2 hnil)
      rw [FirstOrder.Team.modelsKAnon_iff_exists_fin_injective]
      intro s hs
      by_cases hsub : ∀ w ∈ x, w ∈ u
      · refine ⟨fun i ↦ Function.update s v₀ (ULift.up i.1), fun i ↦ ?_, fun i ↦ ?_,
          fun i j heq ↦ ?_⟩
        · rcases hs with ⟨z, hzx, hsz⟩ | hsy
          · refine Or.inl ⟨z, hzx, ?_⟩
            have hzv : z ≠ v₀ := fun h ↦ hv₀u (h ▸ hsub z hzx)
            simpa [Function.update_of_ne hzv] using hsz
          · refine Or.inr ?_
            by_cases hvy : v₀ = y₀
            · subst hvy
              have hlk : l < k := by
                by_contra hkl
                exact hnd (simpleKAnonDerives_of_subset (SimpleKAnonDerives.hyp ha)
                  (Nat.not_lt.mp hkl) hsub (Or.inr rfl) (fun _ ↦ hl2))
              simp only [Function.update_self]
              omega
            · simpa [Function.update_of_ne (Ne.symm hvy)] using hsy
        · refine FirstOrder.evalTuple_congr fun z hzu ↦ ?_
          have hzv : z ≠ v₀ := fun h ↦ hv₀u (h ▸ hzu)
          exact Function.update_of_ne hzv _ s
        · have hval : (Function.update s v₀ (ULift.up i.1)) v₀ =
              (Function.update s v₀ (ULift.up j.1)) v₀ := by
            simpa [FirstOrder.evalTuple_cons] using heq
          simp only [Function.update_self] at hval
          exact Fin.ext (congrArg ULift.down hval)
      · push Not at hsub
        rcases hsub with ⟨w, hwx, hwu⟩
        by_cases hwv : w = v₀
        · subst hwv
          refine ⟨fun i ↦ Function.update s w (ULift.up (i.1 + 1)), fun i ↦ ?_, fun i ↦ ?_,
            fun i j heq ↦ ?_⟩
          · refine Or.inl ⟨w, hwx, ?_⟩
            simp
          · refine FirstOrder.evalTuple_congr fun z hzu ↦ ?_
            have hzw : z ≠ w := fun h ↦ hwu (h ▸ hzu)
            exact Function.update_of_ne hzw _ s
          · have hval : (Function.update s w (ULift.up (i.1 + 1))) w =
                (Function.update s w (ULift.up (j.1 + 1))) w := by
              simpa [FirstOrder.evalTuple_cons] using heq
            simp only [Function.update_self] at hval
            exact Fin.ext (Nat.succ.inj (congrArg ULift.down hval))
        · refine ⟨fun i ↦ Function.update (Function.update s w (ULift.up 1)) v₀ (ULift.up i.1),
            fun i ↦ ?_, fun i ↦ ?_, fun i j heq ↦ ?_⟩
          · refine Or.inl ⟨w, hwx, ?_⟩
            simp [Function.update_of_ne hwv]
          · refine FirstOrder.evalTuple_congr fun z hzu ↦ ?_
            have hzv : z ≠ v₀ := fun h ↦ hv₀u (h ▸ hzu)
            have hzw : z ≠ w := fun h ↦ hwu (h ▸ hzu)
            dsimp only
            rw [Function.update_of_ne hzv, Function.update_of_ne hzw]
          · have hval :
                (Function.update (Function.update s w (ULift.up 1)) v₀ (ULift.up i.1)) v₀ =
                  (Function.update (Function.update s w (ULift.up 1)) v₀ (ULift.up j.1)) v₀ := by
              simpa [FirstOrder.evalTuple_cons] using heq
            simp only [Function.update_self] at hval
            exact Fin.ext (congrArg ULift.down hval)
    · have hl1 : l ≤ 1 := by omega
      exact FirstOrder.Team.modelsKAnon_mono hl1 (FirstOrder.Team.modelsKAnon_one X u [v₀])
  have hXk := hsem M₀ X hXΓ
  rw [FirstOrder.Team.modelsKAnon_iff_exists_fin_injective] at hXk
  let s₀ : FirstOrder.Assignment V M₀ := fun _ ↦ ULift.up 0
  have hs₀ : s₀ ∈ X := Or.inr (by simp [s₀])
  rcases hXk s₀ hs₀ with ⟨f, hfX, hfx, hfinj⟩
  have hle : ∀ i : Fin k, ((f i) y₀).down ≤ k - 2 := by
    intro i
    rcases hfX i with ⟨z, hzx, hfz⟩ | hfy
    · exfalso
      apply hfz
      have hzq := FirstOrder.evalTuple_eq_iff.mp (hfx i) z hzx
      simp [s₀, hzq]
    · exact hfy
  let g : Fin k → Fin (k - 1) := fun i ↦ ⟨((f i) y₀).down, by have := hle i; omega⟩
  refine not_fin_lt_injective hk g fun i j hij ↦ hfinj ?_
  have hdown : ((f i) y₀).down = ((f j) y₀).down := congrArg Fin.val hij
  have hy : (f i) y₀ = (f j) y₀ := ULift.ext hdown
  simp [FirstOrder.evalTuple_cons, hy]

/-- Soundness and completeness of `SimpleKAnonDerives` for simple $k$-anonymity atoms with
`2 ≤ k` (`main.tex`, Theorem 2). -/
theorem simpleKAnonDerives_iff_semantic_of_two_le {Γ : Set (KAnonAtom V)}
    (hΓ : ∀ a ∈ Γ, a.IsSimple) {k : ℕ} (hk : 2 ≤ k) (x : List V) (y₀ : V) :
    SimpleKAnonDerives Γ (x, k, [y₀]) ↔
      ∀ (M : Type v) (X : FirstOrder.Team V M),
        (∀ a ∈ Γ, Team.ModelsKAnonAtom X a) → X.ModelsKAnon k x [y₀] :=
  ⟨fun hd _ X hX ↦ simpleKAnonDerives_sound hd X hX,
   fun hsem ↦ simpleKAnonDerives_complete_of_two_le hΓ hk hsem⟩

end SimpleCalculus

/-! ### Full-$k$ Simple Calculus with `k = 1` Axiom -/

section FullSimpleCalculus

variable {V : Type u}

/-- Extension of `SimpleKAnonDerives` with the zero-premise $1$-anonymity axiom `triv_one`
($\vdash x \mathbin{\Upsilon}_1 [y_0]$), making the simple calculus sound and complete for all
$k \in \mathbb{N}$. -/
inductive SimpleKAnonDerives₀ (Γ : Set (KAnonAtom V)) : KAnonAtom V → Prop where
  /-- Hypothesis rule: every atom in $\Sigma$ is derivable. -/
  | hyp {a : KAnonAtom V} : a ∈ Γ → SimpleKAnonDerives₀ Γ a
  /-- Left permutation (`A1`). -/
  | perm_left {x x' : List V} {k : ℕ} {y : List V} :
      x.Perm x' → SimpleKAnonDerives₀ Γ (x, k, y) → SimpleKAnonDerives₀ Γ (x', k, y)
  /-- Left contraction of adjacent duplicates. -/
  | contract_left {a : V} {x : List V} {k : ℕ} {y : List V} :
      SimpleKAnonDerives₀ Γ (a :: a :: x, k, y) → SimpleKAnonDerives₀ Γ (a :: x, k, y)
  /-- Left duplication of an attribute. -/
  | dup_left {a : V} {x : List V} {k : ℕ} {y : List V} :
      SimpleKAnonDerives₀ Γ (a :: x, k, y) → SimpleKAnonDerives₀ Γ (a :: a :: x, k, y)
  /-- Monotonicity (`A2`) for simple atoms. -/
  | mono_simple {x y : List V} {z₀ : V} {k l : ℕ} :
      l ≤ k → SimpleKAnonDerives₀ Γ (x ++ y, k, [z₀]) → SimpleKAnonDerives₀ Γ (x, l, [z₀])
  /-- Cancellation (`A3`) eliminating the single right attribute `[y₀]`. -/
  | cancel_empty {x : List V} {y₀ : V} {k : ℕ} :
      SimpleKAnonDerives₀ Γ (x ++ [y₀], k, [y₀]) → SimpleKAnonDerives₀ Γ (x ++ [y₀], k, [])
  /-- Ex falso (`A4`, guarded by `2 ≤ k`) for simple atoms. -/
  | ex_falso {x w : List V} {v₀ : V} {k l : ℕ} :
      2 ≤ k → SimpleKAnonDerives₀ Γ (x, k, []) → SimpleKAnonDerives₀ Γ (w, l, [v₀])
  /-- Zero-premise $1$-anonymity axiom: $\vdash x \mathbin{\Upsilon}_1 [y_0]$. -/
  | triv_one {x : List V} {y₀ : V} :
      SimpleKAnonDerives₀ Γ (x, 1, [y₀])

/-- Embedding of `SimpleKAnonDerives` into `SimpleKAnonDerives₀`. -/
theorem simpleKAnonDerives_to_simpleKAnonDerives₀ {Γ : Set (KAnonAtom V)} {a : KAnonAtom V}
    (hd : SimpleKAnonDerives Γ a) : SimpleKAnonDerives₀ Γ a := by
  induction hd with
  | hyp ha => exact SimpleKAnonDerives₀.hyp ha
  | perm_left hp _ ih => exact SimpleKAnonDerives₀.perm_left hp ih
  | contract_left _ ih => exact SimpleKAnonDerives₀.contract_left ih
  | dup_left _ ih => exact SimpleKAnonDerives₀.dup_left ih
  | mono_simple hlk _ ih => exact SimpleKAnonDerives₀.mono_simple hlk ih
  | cancel_empty _ ih => exact SimpleKAnonDerives₀.cancel_empty ih
  | ex_falso hk _ ih => exact SimpleKAnonDerives₀.ex_falso hk ih

/-- Soundness of `SimpleKAnonDerives₀`. -/
theorem simpleKAnonDerives₀_sound {Γ : Set (KAnonAtom V)} {a : KAnonAtom V}
    (hd : SimpleKAnonDerives₀ Γ a) {M : Type v} (X : FirstOrder.Team V M)
    (hΓ : ∀ b ∈ Γ, Team.ModelsKAnonAtom X b) : Team.ModelsKAnonAtom X a := by
  induction hd with
  | hyp ha => exact hΓ _ ha
  | perm_left hp _ ih =>
    exact modelsKAnon_congr_mem (fun _ ↦ hp.mem_iff) (fun _ ↦ Iff.rfl) ih
  | contract_left _ ih =>
    exact modelsKAnon_congr_mem (by simp) (fun _ ↦ Iff.rfl) ih
  | dup_left _ ih =>
    exact modelsKAnon_congr_mem (by simp) (fun _ ↦ Iff.rfl) ih
  | mono_simple hlk _ ih =>
    exact modelsKAnon_mono_append (u := []) hlk (by simpa using ih)
  | cancel_empty _ ih =>
    exact modelsKAnon_cancel_append (z := []) (by simpa using ih)
  | ex_falso hk _ ih =>
    rw [team_modelsKAnonAtom_iff, eq_empty_of_modelsKAnon_nil hk ih]
    exact FirstOrder.Team.modelsKAnon_empty _ _ _
  | triv_one =>
    exact FirstOrder.Team.modelsKAnon_one X _ _

/-- Soundness and completeness of `SimpleKAnonDerives₀` for all $k \in \mathbb{N}$ (including
$k = 0$ via `mono_simple` from `triv_one`, $k = 1$ via `triv_one`, and $k \ge 2$ via
`simpleKAnonDerives_complete_of_two_le`). -/
theorem simpleKAnonDerives₀_iff_semantic {Γ : Set (KAnonAtom V)}
    (hΓ : ∀ a ∈ Γ, a.IsSimple) (k : ℕ) (x : List V) (y₀ : V) :
    SimpleKAnonDerives₀ Γ (x, k, [y₀]) ↔
      ∀ (M : Type v) (X : FirstOrder.Team V M),
        (∀ a ∈ Γ, Team.ModelsKAnonAtom X a) → X.ModelsKAnon k x [y₀] := by
  constructor
  · intro hd _ X hX
    exact simpleKAnonDerives₀_sound hd X hX
  · intro hsem
    match k with
    | 0 =>
      simpa using SimpleKAnonDerives₀.mono_simple (Γ := Γ) (x := x) (y := []) (z₀ := y₀)
        (Nat.zero_le 1) SimpleKAnonDerives₀.triv_one
    | 1 =>
      exact SimpleKAnonDerives₀.triv_one
    | k' + 2 =>
      exact simpleKAnonDerives_to_simpleKAnonDerives₀
        (simpleKAnonDerives_complete_of_two_le hΓ (by omega) hsem)

end FullSimpleCalculus

/-! ### Finite-Set Simple $k$-Anonymity Calculus -/

section SetCalculus

variable {V : Type u}

/-- Derivability $\Sigma \vdash x \mathbin{\Upsilon}_k y$ over finite variable sets `SetKAnonAtom V`
using the literal rules `A1`–`A4` on `Finset V` (with `2 ≤ k` in `A4` and no sequence
permutation or contraction rules). -/
inductive SimpleSetKAnonDerives [DecidableEq V]
    (Γ : Set (SetKAnonAtom V)) : SetKAnonAtom V → Prop where
  /-- Hypothesis rule: every atom in $\Sigma$ is derivable. -/
  | hyp {a : SetKAnonAtom V} : a ∈ Γ → SimpleSetKAnonDerives Γ a
  /-- Left union commutativity (`A1`). -/
  | perm_left {x y z : Finset V} {k : ℕ} :
      SimpleSetKAnonDerives Γ (x ∪ y, k, z) → SimpleSetKAnonDerives Γ (y ∪ x, k, z)
  /-- Right union commutativity (`A1`). -/
  | perm_right {x z u : Finset V} {k : ℕ} :
      SimpleSetKAnonDerives Γ (x, k, z ∪ u) → SimpleSetKAnonDerives Γ (x, k, u ∪ z)
  /-- Monotonicity (`A2`). -/
  | mono {x y z u : Finset V} {k l : ℕ} :
      l ≤ k → SimpleSetKAnonDerives Γ (x ∪ y, k, z) → SimpleSetKAnonDerives Γ (x, l, z ∪ u)
  /-- Cancellation (`A3`). -/
  | cancel {x y z : Finset V} {k : ℕ} :
      SimpleSetKAnonDerives Γ (x ∪ y, k, z ∪ y) → SimpleSetKAnonDerives Γ (x ∪ y, k, z)
  /-- Ex falso (`A4`, guarded by `2 ≤ k`). -/
  | ex_falso {x w v : Finset V} {k l : ℕ} :
      2 ≤ k → SimpleSetKAnonDerives Γ (x, k, ∅) → SimpleSetKAnonDerives Γ (w, l, v)

private lemma modelsSetKAnonAtom_iff_modelsKAnon_toList {M : Type v}
    (X : FirstOrder.Team V M) (a : SetKAnonAtom V) :
    Team.ModelsSetKAnonAtom X a ↔ X.ModelsKAnon a.2.1 a.1.toList a.2.2.toList := by
  classical
  rw [team_modelsSetKAnonAtom_iff, FirstOrder.Team.modelsKAnon_iff_modelsKAnonSet]
  simp

/-- Soundness of the finite-set $k$-anonymity calculus `SimpleSetKAnonDerives`. -/
theorem simpleSetKAnonDerives_sound [DecidableEq V] {Γ : Set (SetKAnonAtom V)} {a : SetKAnonAtom V}
    (hd : SimpleSetKAnonDerives Γ a) {M : Type v} (X : FirstOrder.Team V M)
    (hΓ : ∀ b ∈ Γ, Team.ModelsSetKAnonAtom X b) : Team.ModelsSetKAnonAtom X a := by
  induction hd with
  | hyp ha => exact hΓ _ ha
  | perm_left _ ih => rwa [Finset.union_comm]
  | perm_right _ ih => rwa [Finset.union_comm]
  | @mono x y z u k l hlk _ ih =>
    rw [modelsSetKAnonAtom_iff_modelsKAnon_toList] at ih ⊢
    have h1 : X.ModelsKAnon k (x.toList ++ y.toList) z.toList :=
      modelsKAnon_congr_mem (by simp) (fun _ ↦ Iff.rfl) ih
    exact modelsKAnon_congr_mem (fun _ ↦ Iff.rfl) (by simp)
      (modelsKAnon_mono_append (u := u.toList) hlk h1)
  | @cancel x y z k _ ih =>
    rw [modelsSetKAnonAtom_iff_modelsKAnon_toList] at ih ⊢
    have h1 : X.ModelsKAnon k (x.toList ++ y.toList) (z.toList ++ y.toList) :=
      modelsKAnon_congr_mem (by simp) (by simp) ih
    exact modelsKAnon_congr_mem (by simp) (fun _ ↦ Iff.rfl) (modelsKAnon_cancel_append h1)
  | ex_falso hk _ ih =>
    rw [modelsSetKAnonAtom_iff_modelsKAnon_toList] at ih ⊢
    simp only [Finset.toList_empty] at ih
    rw [eq_empty_of_modelsKAnon_nil hk ih]
    exact FirstOrder.Team.modelsKAnon_empty _ _ _

/-- Soundness and completeness of `SimpleSetKAnonDerives` for simple finite-set $k$-anonymity
atoms when `2 ≤ k`. -/
theorem simpleSetKAnonDerives_iff_semantic_of_two_le [DecidableEq V] {Γ : Set (SetKAnonAtom V)}
    (hΓ : ∀ a ∈ Γ, a.IsSimple) {k : ℕ} (hk : 2 ≤ k) (x : Finset V) (y₀ : V) :
    SimpleSetKAnonDerives Γ (x, k, {y₀}) ↔
      ∀ (M : Type v) (X : FirstOrder.Team V M),
        (∀ a ∈ Γ, Team.ModelsSetKAnonAtom X a) → X.ModelsKAnonSet k x {y₀} := by
  constructor
  · intro hd _ X hX
    exact simpleSetKAnonDerives_sound hd X hX
  · intro hsem
    let toListAtom : SetKAnonAtom V → KAnonAtom V := fun a ↦ (a.1.toList, a.2.1, a.2.2.toList)
    let Γ' : Set (KAnonAtom V) := toListAtom '' Γ
    have hΓ' : ∀ b ∈ Γ', b.IsSimple := by
      rintro _ ⟨a, ha, rfl⟩
      rw [kAnonAtom_isSimple_iff]
      simpa [toListAtom, Finset.length_toList] using hΓ a ha
    have hsem' : ∀ (M : Type v) (X : FirstOrder.Team V M),
        (∀ b ∈ Γ', Team.ModelsKAnonAtom X b) → X.ModelsKAnon k x.toList [y₀] := by
      intro M X hX'
      have hX : ∀ a ∈ Γ, Team.ModelsSetKAnonAtom X a := by
        intro a ha
        have hb := hX' (toListAtom a) ⟨a, ha, rfl⟩
        rwa [modelsSetKAnonAtom_iff_modelsKAnon_toList]
      have hkx := hsem M X hX
      rw [FirstOrder.Team.modelsKAnon_iff_modelsKAnonSet]
      simpa using hkx
    have hd' := simpleKAnonDerives_complete_of_two_le hΓ' hk hsem'
    have hsim : ∀ {b : KAnonAtom V}, SimpleKAnonDerives Γ' b →
        SimpleSetKAnonDerives Γ (b.1.toFinset, b.2.1, b.2.2.toFinset) := by
      intro b hdb
      induction hdb with
      | hyp hb =>
        rcases hb with ⟨a, ha, rfl⟩
        simpa [toListAtom] using SimpleSetKAnonDerives.hyp ha
      | @perm_left x₁ x₂ k₁ y₁ hp _ ih =>
        have hfin : x₁.toFinset = x₂.toFinset := by
          ext w
          simp [hp.mem_iff]
        simpa [hfin] using ih
      | contract_left _ ih =>
        simpa using ih
      | dup_left _ ih =>
        simpa using ih
      | @mono_simple x₁ y₁ z₀ k₁ l₁ hlk _ ih =>
        have h1 : SimpleSetKAnonDerives Γ (x₁.toFinset ∪ y₁.toFinset, k₁, {z₀}) := by
          simpa [List.toFinset_append] using ih
        simpa using SimpleSetKAnonDerives.mono (u := ∅) hlk h1
      | @cancel_empty x₁ y₁ k₁ _ ih =>
        have h1 : SimpleSetKAnonDerives Γ (x₁.toFinset ∪ {y₁}, k₁, {y₁}) := by
          simpa [List.toFinset_append] using ih
        simpa using SimpleSetKAnonDerives.cancel (z := ∅) h1
      | @ex_falso x₁ w₁ v₀ k₁ l₁ hk₁ _ ih =>
        have h1 : SimpleSetKAnonDerives Γ (x₁.toFinset, k₁, ∅) := by
          simpa using ih
        simpa using SimpleSetKAnonDerives.ex_falso hk₁ h1
    simpa using hsim hd'

end SetCalculus

end Papers.arxiv_2210_07834
