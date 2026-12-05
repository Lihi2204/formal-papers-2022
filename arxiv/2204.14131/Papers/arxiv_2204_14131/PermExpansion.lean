module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Angelo Gilio, Lluis Godo,
   Giuseppe Sanfilippo, "Compound conditionals as random quantities and Boolean algebras",
   arXiv:2204.14131, https://arxiv.org/abs/2204.14131. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14131.AtomOrders

/-!
# Permutation Expansion of `X_t` and Canonical Atom-Chain Terms

This module derives the atom-permutation expansion of conditional previsions `\mathbb{P}^c(X_t)`
and random quantities `X_t` in terms of the canonical atom-chain terms `\omega_\pi` from
Tommaso Flaminio, Angelo Gilio, Lluis Godo, and Giuseppe Sanfilippo,
*"Compound conditionals as random quantities and Boolean algebras"* (`arXiv:2204.14131`):

1. **Prevision permutation expansion (`condPrevTerm_eq_sum_perm`, `condPrevTerm_eq_sum_atomPerm`)**:
   inductive expansion of `\mathbb{P}^c(X_t)` as `\sum_{\pi : evalLex\;\pi\;t} permWeight P \pi`.
2. **Canonical atom-chain terms (`orderOmegaTerm`, `omegaTerm`, `condPrevTerm_orderOmegaTerm`)**:
   formalization of Lemma 6.4 (Appendix A3) factorizing `P^*(\omega_\sigma) = permWeight P \sigma`,
   and uniqueness of lexicographic evaluation (`evalLex_omegaTerm_iff`).
3. **Random-quantity basis expansion (`randQty_eq_sum_omegaTerm`,
   `condPrevTerm_eq_sum_omegaTerm`)**:
   decomposition `X_t(w) = \sum_{\pi : evalLex\;\pi\;t} X_{\omega_\pi}(w)` and
   `P^*(t) = \sum_{\pi : evalLex\;\pi\;t} P^*(\omega_\pi)`.

## Main declarations

- `Papers.«arxiv-2204.14131».condPrevTerm_eq_sum_perm`,
  `Papers.«arxiv-2204.14131».condPrevTerm_eq_sum_atomPerm`
- `Papers.«arxiv-2204.14131».orderOmegaTerm`, `Papers.«arxiv-2204.14131».omegaTerm`,
  `Papers.«arxiv-2204.14131».isReduced_orderOmegaTerm`,
  `Papers.«arxiv-2204.14131».antecedentJoin_orderOmegaTerm`,
  `Papers.«arxiv-2204.14131».condPrevTerm_orderOmegaTerm`,
  `Papers.«arxiv-2204.14131».condPrevTerm_omegaTerm`,
  `Papers.«arxiv-2204.14131».evalLex_omegaTerm_iff`
- `Papers.«arxiv-2204.14131».randQty_omegaTerm_ne`,
  `Papers.«arxiv-2204.14131».permWeight_eq_mul_randQty`,
  `Papers.«arxiv-2204.14131».randQty_eq_sum_omegaTerm`,
  `Papers.«arxiv-2204.14131».condPrevTerm_eq_sum_omegaTerm`

## Source correspondence

- `main.tex` (`arXiv:2204.14131`):
  - Section 6, Lemma 6.4 (`\label{canonical}`, lines 1216–1223) and Appendix A3 (lines 1390–1430):
    `orderOmegaTerm`, `omegaTerm`, `condPrevTerm_orderOmegaTerm`.
  - Combinatorial expansion underlying Sections 4–6: `condPrevTerm_eq_sum_atomPerm`,
    `randQty_eq_sum_omegaTerm`, `condPrevTerm_eq_sum_omegaTerm`.
-/

public section

namespace Papers.arxiv_2204_14131

section Expansion

variable {A : Type*} [BooleanAlgebra A]

private theorem reduct_invariant_subset [Finite A] {S : Finset (Atom A)} {w : Atom A}
    {t : CondTerm A} (hw : w ∈ S)
    (ht : condSet t = ∅ ∨ antecedentJoin t ≤ S.sup Subtype.val) :
    condSet (reduct w t) = ∅ ∨
      antecedentJoin (reduct w t) ≤ (eraseAtom S w).sup Subtype.val := by
  by_cases hne : (condSet (reduct w t)).Nonempty
  · right
    rw [antecedentJoin_eq_sup_of_nonempty hne]
    refine Finset.sup_le fun c hc ↦ ?_
    obtain ⟨hct, hnw⟩ := mem_condSet_reduct hc
    rcases ht with h0 | hle
    · rw [h0] at hct; simp at hct
    · have hc_le : c.2.1 ≤ S.sup Subtype.val := (le_antecedentJoin_of_mem hct).trans hle
      rw [← BooleanAlgebra.sup_atomsBelow c.2.1]
      refine Finset.sup_le fun u hu ↦ ?_
      rw [BooleanAlgebra.mem_atomsBelow] at hu
      have hu_mem : u ∈ S := by
        have hus : u.1 ≤ S.sup Subtype.val := hu.trans hc_le
        rwa [← BooleanAlgebra.mem_atomsBelow, BooleanAlgebra.atomsBelow_sup_coe] at hus
      have hu_ne : u ≠ w := fun heq ↦ by
        subst heq
        exact hnw (models_iff.mpr hu)
      exact Finset.le_sup (f := Subtype.val) (mem_eraseAtom.mpr ⟨hu_ne, hu_mem⟩)
  · left
    exact Finset.not_nonempty_iff_eq_empty.mp hne

/-- Permutation expansion of `\mathbb{P}^c(X_t)` over all orderings `σ : AtomOrder S m` whenever
all antecedents of `t` lie below `\bigvee S`. -/
theorem condPrevTerm_eq_sum_perm [Finite A] [Nontrivial A] (P : CondProb A) :
    ∀ (m : ℕ) (S : Finset (Atom A)), S.card = m →
      ∀ (t : CondTerm A), condSet t = ∅ ∨ antecedentJoin t ≤ S.sup Subtype.val →
        let _ : Fintype (AtomOrder S m) := Fintype.ofFinite (AtomOrder S m)
        condPrevTerm P t =
          ∑ σ : AtomOrder S m, if evalLexOn σ t = true then permWeight P σ else 0 := by
  intro m
  induction m with
  | zero =>
    intro S hS t ht
    dsimp only
    let _ : Fintype (AtomOrder S 0) := Fintype.ofFinite (AtomOrder S 0)
    have h0 : S = ∅ := Finset.card_eq_zero.mp hS
    subst h0
    have hct : condSet t = ∅ := by
      rcases ht with h | hle
      · exact h
      · rw [Finset.sup_empty] at hle
        exact absurd (le_bot_iff.mp hle) (antecedentJoin_ne_bot t)
    rw [condPrevTerm_of_condSet_empty P hct]
    let σ₀ : AtomOrder (∅ : Finset (Atom A)) 0 :=
      { toFun := fun i ↦ Fin.elim0 i
        invFun := fun x ↦ absurd x.2 (Finset.notMem_empty x.1)
        left_inv := fun i ↦ Fin.elim0 i
        right_inv := fun x ↦ absurd x.2 (Finset.notMem_empty x.1) }
    have huniq : ∀ σ : AtomOrder (∅ : Finset (Atom A)) 0, σ = σ₀ := by
      intro σ; ext i; exact Fin.elim0 i
    have hev : evalLexOn σ₀ t = t.eval (fun _ ↦ false) := by
      rw [evalLexOn_def]
      refine FreeBooleanAlgebra.Term.eval_congr fun c hc ↦ ?_
      rw [← condSet_def, hct] at hc
      simp at hc
    rw [Finset.sum_eq_single σ₀ (fun σ _ hne ↦ absurd (huniq σ) hne)
      (fun hnot ↦ absurd (Finset.mem_univ σ₀) hnot)]
    simp [hev, permWeight_zero]
  | succ m ih =>
    intro S hS t ht
    dsimp only
    classical
    let _ : Fintype (AtomOrder S (m + 1)) := Fintype.ofFinite (AtomOrder S (m + 1))
    let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hevS : S.sup Subtype.val ≠ ⊥ := by
      obtain ⟨w, hw⟩ := hne
      exact fun hbot ↦
        w.2.ne_bot (le_bot_iff.mp ((Finset.le_sup (f := Subtype.val) hw).trans hbot.le))
    let evS : NonBot A := ⟨S.sup Subtype.val, hevS⟩
    rw [← condPrev_randQty_of_antecedentJoin_le P t evS ht, condPrev_def]
    have hsum_S : ∑ w : Atom A, randQty P t w * P.eval w.1 evS =
        ∑ w : {x : Atom A // x ∈ S}, condPrevTerm P (reduct w.1 t) * P.eval w.1.1 evS := by
      have hzero : ∀ w : Atom A, w ∉ S → randQty P t w * P.eval w.1 evS = 0 := by
        intro w hw
        have hnm : ¬ Models w evS.1 := by
          rw [models_iff]
          change ¬ (w.1 ≤ S.sup Subtype.val)
          rw [← BooleanAlgebra.mem_atomsBelow, BooleanAlgebra.atomsBelow_sup_coe]
          exact hw
        rw [P.eval_eq_zero_of_not_models hnm, mul_zero]
      have hsub := Finset.sum_subset (Finset.subset_univ S)
        (f := fun w : Atom A ↦ randQty P t w * P.eval w.1 evS)
        (fun w _ hw ↦ hzero w hw)
      have hsub' : ∑ w ∈ S, randQty P t w * P.eval w.1 evS =
          ∑ w : {x : Atom A // x ∈ S}, randQty P t w.1 * P.eval w.1.1 evS :=
        Finset.sum_subtype (p := fun w ↦ w ∈ S) S (fun _ ↦ Iff.rfl)
          (fun w ↦ randQty P t w * P.eval w.1 evS)
      rw [← hsub, hsub']
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [randQty_def]
    rw [hsum_S]
    have hih : ∀ w : {x : Atom A // x ∈ S},
        condPrevTerm P (reduct w.1 t) * P.eval w.1.1 evS =
          let _ : Fintype (AtomOrder (eraseAtom S w.1) m) :=
            Fintype.ofFinite (AtomOrder (eraseAtom S w.1) m)
          ∑ τ : AtomOrder (eraseAtom S w.1) m,
            if evalLexOn τ (reduct w.1 t) = true then P.eval w.1.1 evS * permWeight P τ else 0 := by
      intro w
      let _ : Fintype (AtomOrder (eraseAtom S w.1) m) :=
        Fintype.ofFinite (AtomOrder (eraseAtom S w.1) m)
      have hcard : (eraseAtom S w.1).card = m := by
        rw [card_eraseAtom_of_mem w.2, hS]; omega
      have hrec := ih (eraseAtom S w.1) hcard (reduct w.1 t) (reduct_invariant_subset w.2 ht)
      have hrec' : condPrevTerm P (reduct w.1 t) =
          ∑ τ : AtomOrder (eraseAtom S w.1) m,
            if evalLexOn τ (reduct w.1 t) = true then permWeight P τ else 0 := by
        convert hrec
      rw [hrec', Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      split_ifs <;> ring
    simp_rw [hih]
    let _ : ∀ w : {x : Atom A // x ∈ S}, Fintype (AtomOrder (eraseAtom S w.1) m) :=
      fun w ↦ Fintype.ofFinite (AtomOrder (eraseAtom S w.1) m)
    have hsig :
        (∑ w : {x : Atom A // x ∈ S},
          ∑ τ : AtomOrder (eraseAtom S w.1) m,
            if evalLexOn τ (reduct w.1 t) = true then P.eval w.1.1 evS * permWeight P τ else 0) =
        ∑ p : Σ w : {x : Atom A // x ∈ S}, AtomOrder (eraseAtom S w.1) m,
          if evalLexOn p.2 (reduct p.1.1 t) = true then
            P.eval p.1.1.1 evS * permWeight P p.2 else 0 :=
      (Fintype.sum_sigma (f := fun p : Σ w : {x : Atom A // x ∈ S},
          AtomOrder (eraseAtom S w.1) m ↦
        if evalLexOn p.2 (reduct p.1.1 t) = true then
          P.eval p.1.1.1 evS * permWeight P p.2 else 0)).symm
    rw [hsig]
    symm
    refine Fintype.sum_equiv (atomOrderSplitEquiv S)
      (fun σ ↦ if evalLexOn σ t = true then permWeight P σ else 0)
      (fun p ↦ if evalLexOn p.2 (reduct p.1.1 t) = true then
        P.eval p.1.1.1 evS * permWeight P p.2 else 0)
      fun σ ↦ ?_
    have hev : evalLexOn (tailOrder σ) (reduct (σ 0).1 t) = evalLexOn σ t :=
      evalLexOn_tailOrder_reduct σ t
    have hrem : remEvent σ 0 = evS :=
      Subtype.ext ((coe_remEvent σ 0).trans (remVal_zero_eq_sup σ))
    rw [atomOrderSplitEquiv_apply]
    dsimp only
    rw [hev, permWeight_succ, hrem]

/-- Prevision expansion `\mathbb{P}^c(X_t) = \sum_{\pi} [evalLex\;\pi\;t]\,permWeight\;P\;\pi`
for every `t : CondTerm A`. -/
theorem condPrevTerm_eq_sum_atomPerm [Finite A] [Nontrivial A] (P : CondProb A) (t : CondTerm A) :
    let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
    condPrevTerm P t =
      ∑ π : AtomPerm A,
        if evalLex π t = true then permWeight P π.toAtomOrder else 0 := by
  intro _
  let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
  let S := BooleanAlgebra.atomsBelow (⊤ : A)
  have hS : S.card = Nat.card (Atom A) := by
    let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
    have htop : S = Finset.univ := by ext w; simp [S]
    rw [htop, Finset.card_univ, Nat.card_eq_fintype_card]
  have ht : condSet t = ∅ ∨ antecedentJoin t ≤ S.sup Subtype.val := by
    right; rw [BooleanAlgebra.sup_atomsBelow]; exact le_top
  rw [condPrevTerm_eq_sum_perm P (Nat.card (Atom A)) S hS t ht]
  let _ : Fintype (AtomOrder S (Nat.card (Atom A))) :=
    Fintype.ofFinite (AtomOrder S (Nat.card (Atom A)))
  symm
  refine Fintype.sum_equiv atomPermEquivAtomOrder
    (fun π ↦ if evalLex π t = true then permWeight P π.toAtomOrder else 0)
    (fun σ ↦ if evalLexOn σ t = true then permWeight P σ else 0)
    fun π ↦ by simp [evalLex_def]

/-- Canonical atom-chain term `\omega_{\sigma}` associated with an atom ordering
`σ : AtomOrder S m`, given by `(\alpha_1 \mid \top) \land (\alpha_2 \mid \neg \alpha_1) \land \dots
\land (\alpha_{m-1} \mid \alpha_{m-1} \lor \alpha_m)`. -/
noncomputable def orderOmegaTerm :
    ∀ {m : ℕ} {S : Finset (Atom A)}, AtomOrder S m → CondTerm A
  | 0, _, _ => .top
  | 1, _, _ => .top
  | 2, _, σ => basicTerm (σ 0).1.1 (remEvent σ 0)
  | _ + 3, _, σ => .inf (basicTerm (σ 0).1.1 (remEvent σ 0)) (orderOmegaTerm (tailOrder σ))

/-- Canonical atom term `\omega_{\pi}` associated with a full atom permutation `π : AtomPerm A`. -/
noncomputable def omegaTerm [Finite A] (π : AtomPerm A) : CondTerm A :=
  orderOmegaTerm π.toAtomOrder

lemma omegaTerm_def [Finite A] (π : AtomPerm A) : omegaTerm π = orderOmegaTerm π.toAtomOrder := by
  rfl

lemma orderOmegaTerm_zero {S : Finset (Atom A)} (σ : AtomOrder S 0) :
    orderOmegaTerm σ = .top := by
  rfl

lemma orderOmegaTerm_one {S : Finset (Atom A)} (σ : AtomOrder S 1) :
    orderOmegaTerm σ = .top := by
  rfl

lemma orderOmegaTerm_two {S : Finset (Atom A)} (σ : AtomOrder S 2) :
    orderOmegaTerm σ = basicTerm (σ 0).1.1 (remEvent σ 0) := by
  rfl

lemma orderOmegaTerm_succ_two {k : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S (k + 3)) :
    orderOmegaTerm σ =
      .inf (basicTerm (σ 0).1.1 (remEvent σ 0)) (orderOmegaTerm (tailOrder σ)) := by
  rfl

theorem orderOmegaTerm_congr_order :
    ∀ {m : ℕ} {S₁ S₂ : Finset (Atom A)} (σ₁ : AtomOrder S₁ m) (σ₂ : AtomOrder S₂ m),
      (∀ i, (σ₁ i).1 = (σ₂ i).1) → orderOmegaTerm σ₁ = orderOmegaTerm σ₂
  | 0, _, _, _, _, _ => rfl
  | 1, _, _, _, _, _ => rfl
  | 2, _, _, σ₁, σ₂, h => by
    rw [orderOmegaTerm_two, orderOmegaTerm_two]
    have hhead : (σ₁ 0).1.1 = (σ₂ 0).1.1 := congrArg Subtype.val (h 0)
    have hrem : remEvent σ₁ 0 = remEvent σ₂ 0 := by
      apply Subtype.ext
      rw [coe_remEvent, coe_remEvent, remVal_def, remVal_def]
      refine Finset.sup_congr rfl fun j _ ↦ ?_
      rw [h j]
    rw [hhead, hrem]
  | k + 3, _, _, σ₁, σ₂, h => by
    rw [orderOmegaTerm_succ_two, orderOmegaTerm_succ_two]
    have hhead : (σ₁ 0).1.1 = (σ₂ 0).1.1 := congrArg Subtype.val (h 0)
    have hrem : remEvent σ₁ 0 = remEvent σ₂ 0 := by
      apply Subtype.ext
      rw [coe_remEvent, coe_remEvent, remVal_def, remVal_def]
      refine Finset.sup_congr rfl fun j _ ↦ ?_
      rw [h j]
    have htail : orderOmegaTerm (tailOrder σ₁) = orderOmegaTerm (tailOrder σ₂) :=
      orderOmegaTerm_congr_order (tailOrder σ₁) (tailOrder σ₂) fun j ↦ by
        rw [tailOrder_apply_val, tailOrder_apply_val, h j.succ]
    rw [hhead, hrem, htail]

theorem isReduced_orderOmegaTerm :
    ∀ {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m), IsReduced (orderOmegaTerm σ)
  | 0, _, _ => by rw [isReduced_def]; exact Or.inl rfl
  | 1, _, _ => by rw [isReduced_def]; exact Or.inl rfl
  | 2, _, σ => by
    rw [isReduced_def]; right; right; rw [orderOmegaTerm, basicTerm_def]; exact HasNoConst.var _
  | k + 3, _, σ => by
    rw [isReduced_def]; right; right
    rw [orderOmegaTerm, basicTerm_def]
    have htail := isReduced_orderOmegaTerm (tailOrder σ)
    rw [isReduced_def] at htail
    rcases htail with h | h | h
    · cases k <;> simp [orderOmegaTerm, basicTerm_def] at h
    · cases k <;> simp [orderOmegaTerm, basicTerm_def] at h
    · exact HasNoConst.inf (HasNoConst.var _) h

theorem antecedentJoin_orderOmegaTerm :
    ∀ {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S (m + 2)),
      (condSet (orderOmegaTerm σ)).Nonempty ∧
      antecedentJoin (orderOmegaTerm σ) = (remEvent σ 0).1
  | 0, _, σ => by
    refine ⟨?_, ?_⟩
    · simp [orderOmegaTerm]
    · simp [orderOmegaTerm]
  | k + 1, _, σ => by
    obtain ⟨hne_tail, hjoin_tail⟩ := antecedentJoin_orderOmegaTerm (tailOrder σ)
    have hhead_ne : (condSet (basicTerm (σ 0).1.1 (remEvent σ 0))).Nonempty := by simp
    refine ⟨?_, ?_⟩
    · obtain ⟨c, hc⟩ := hhead_ne
      exact ⟨c, mem_condSet_inf.mpr (Or.inl hc)⟩
    · rw [orderOmegaTerm, antecedentJoin_inf_of_nonempty hhead_ne hne_tail,
        antecedentJoin_basicTerm, hjoin_tail]
      refine sup_eq_left.mpr ?_
      rw [coe_remEvent, remVal_tailOrder, coe_remEvent, remVal_def, remVal_def]
      refine Finset.sup_le fun j _ ↦ ?_
      exact Finset.le_sup (f := fun r ↦ (σ r).1.1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Fin.zero_le j⟩)

theorem reduct_head_orderOmegaTerm :
    ∀ {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S (m + 1)),
      reduct (σ 0).1 (orderOmegaTerm σ) = orderOmegaTerm (tailOrder σ)
  | 0, _, _ => reduct_top _
  | 1, _, σ => by
    change reduct (σ 0).1 (basicTerm (σ 0).1.1 (remEvent σ 0)) = .top
    exact reduct_var_of_models
      ((models_remEvent_iff σ 0 (σ 0).1).mpr ⟨0, le_rfl, rfl⟩) (models_iff.mpr le_rfl)
  | k + 2, _, σ => by
    have hnot : ¬ Models (σ 0).1 (antecedentJoin (orderOmegaTerm (tailOrder σ))) := by
      obtain ⟨_, hjoin⟩ := antecedentJoin_orderOmegaTerm (tailOrder σ)
      rw [hjoin, coe_remEvent, models_remVal_iff]
      rintro ⟨j, _, hj⟩
      rw [tailOrder_apply_val] at hj
      exact Fin.succ_ne_zero j (σ.injective (Subtype.ext hj.symm))
    have hhead : reduct (σ 0).1 (basicTerm (σ 0).1.1 (remEvent σ 0)) = .top :=
      reduct_var_of_models ((models_remEvent_iff σ 0 (σ 0).1).mpr ⟨0, le_rfl, rfl⟩)
        (models_iff.mpr le_rfl)
    rw [orderOmegaTerm, reduct_inf, hhead, normInf_top_left,
      reduct_eq_self_of_not_models (isReduced_orderOmegaTerm (tailOrder σ)) hnot]

theorem reduct_ne_orderOmegaTerm :
    ∀ {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S (m + 2)) {w : Atom A},
      w ∈ S → w ≠ (σ 0).1 → reduct w (orderOmegaTerm σ) = .bot
  | m, S, σ, w, hwS, hwne => by
    have hmw : Models w (remEvent σ 0).1 :=
      (models_remEvent_iff σ 0 w).mpr ⟨σ.symm ⟨w, hwS⟩, Fin.zero_le _, by simp⟩
    have hnwa : ¬ Models w (σ 0).1.1 := fun hle ↦
      hwne (Subtype.ext (((σ 0).1.2.le_iff_eq w.2.ne_bot).mp (models_iff.mp hle)))
    have hhead : reduct w (basicTerm (σ 0).1.1 (remEvent σ 0)) = .bot :=
      reduct_var_of_models_compl hmw hnwa
    cases m with
    | zero => rw [orderOmegaTerm, hhead]
    | succ k => rw [orderOmegaTerm, reduct_inf, hhead, normInf_bot_left]

/-- Factorization of the conditional prevision
`P^*(\omega_\sigma) = \mathbb{P}^c(X_{\omega_\sigma})` as `\mathrm{permWeight}\;P\;\sigma`. -/
theorem condPrevTerm_orderOmegaTerm [Finite A] [Nontrivial A] (P : CondProb A) :
    ∀ {m : ℕ} {S : Finset (Atom A)} (_ : S.card = m) (σ : AtomOrder S m),
      condPrevTerm P (orderOmegaTerm σ) = permWeight P σ
  | 0, _, _, σ => by rw [orderOmegaTerm, condPrevTerm_top, permWeight_zero]
  | 1, _, hS, σ => by rw [orderOmegaTerm, condPrevTerm_top, permWeight_one P hS σ]
  | m + 2, S, hS, σ => by
    classical
    let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
    obtain ⟨hne, hjoin⟩ := antecedentJoin_orderOmegaTerm σ
    rw [condPrevTerm_eq_sum_models P hne, hjoin]
    have hnb : antecedentJoinNonBot (orderOmegaTerm σ) = remEvent σ 0 :=
      Subtype.ext (by rw [coe_antecedentJoinNonBot, hjoin])
    rw [hnb]
    have hcard : (eraseAtom S (σ 0).1).card = m + 1 := by
      rw [card_eraseAtom_of_mem (σ 0).2, hS]; omega
    have hih := condPrevTerm_orderOmegaTerm P hcard (tailOrder σ)
    rw [Finset.sum_eq_single (σ 0).1]
    · have hmod : Models (σ 0).1 (remEvent σ 0).1 := by
        rw [coe_remEvent, models_remVal_iff]; exact ⟨0, le_rfl, rfl⟩
      simp only [hmod, ↓reduceIte]
      rw [reduct_head_orderOmegaTerm, hih, mul_comm, ← permWeight_succ]
    · intro w _ hwne
      by_cases hmw : Models w (remEvent σ 0).1
      · have hwS : w ∈ S := by
          rw [coe_remEvent, remVal_zero_eq_sup, models_iff, ← BooleanAlgebra.mem_atomsBelow,
            BooleanAlgebra.atomsBelow_sup_coe] at hmw
          exact hmw
        simp only [hmw, ↓reduceIte, reduct_ne_orderOmegaTerm σ hwS hwne, condPrevTerm_bot, zero_mul]
      · simp only [hmw, ↓reduceIte, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ (σ 0).1) hnot

theorem condPrevTerm_omegaTerm [Finite A] [Nontrivial A] (P : CondProb A) (π : AtomPerm A) :
    condPrevTerm P (omegaTerm π) = permWeight P π.toAtomOrder := by
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  have hS : (BooleanAlgebra.atomsBelow (⊤ : A)).card = Nat.card (Atom A) := by
    have htop : BooleanAlgebra.atomsBelow (⊤ : A) = Finset.univ := by ext w; simp
    rw [htop, Finset.card_univ, Nat.card_eq_fintype_card]
  exact condPrevTerm_orderOmegaTerm P hS π.toAtomOrder

theorem evalLexOn_orderOmegaTerm_iff :
    ∀ {m : ℕ} {S : Finset (Atom A)} (_ : S.card = m) (τ σ : AtomOrder S m),
      evalLexOn τ (orderOmegaTerm σ) = true ↔ τ = σ
  | 0, _, _, τ, σ => by
    have heq : τ = σ := by ext i; exact Fin.elim0 i
    simp [heq, orderOmegaTerm]
  | 1, S, hS, τ, σ => by
    obtain ⟨w, hwS⟩ := Finset.card_eq_one.mp hS
    have heq : τ = σ := by
      ext i
      have h1m : (τ i).1 ∈ ({w} : Finset (Atom A)) := hwS ▸ (τ i).2
      have h2m : (σ i).1 ∈ ({w} : Finset (Atom A)) := hwS ▸ (σ i).2
      rw [Finset.mem_singleton] at h1m h2m
      exact congrArg Subtype.val (h1m.trans h2m.symm)
    simp [heq, orderOmegaTerm]
  | m + 2, S, hS, τ, σ => by
    classical
    have hm : Models (τ 0).1 (remEvent σ 0).1 :=
      (models_remEvent_iff σ 0 (τ 0).1).mpr ⟨σ.symm (τ 0), Fin.zero_le _, by simp⟩
    have hhead : evalLexOn τ (basicTerm (σ 0).1.1 (remEvent σ 0)) = true ↔ (τ 0).1 = (σ 0).1 := by
      rw [basicTerm_def, evalLexOn_var, firstModelsBool_of_head_models τ hm, decide_eq_true_iff,
        models_iff]
      exact ⟨fun hle ↦ Subtype.ext (((σ 0).1.2.le_iff_eq (τ 0).1.2.ne_bot).mp hle),
        fun heq ↦ heq ▸ le_rfl⟩
    cases m with
    | zero =>
      rw [orderOmegaTerm, hhead]
      refine ⟨fun h0 ↦ ?_, fun heq ↦ by rw [heq]⟩
      ext i
      fin_cases i
      · exact congrArg Subtype.val h0
      · have hne : (τ 1).1 ≠ (τ 0).1 := fun h ↦ by
          have := τ.injective (Subtype.ext h); exact absurd this (by decide)
        have hneσ : (σ 1).1 ≠ (σ 0).1 := fun h ↦ by
          have := σ.injective (Subtype.ext h); exact absurd this (by decide)
        obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hS
        have hτ0 : (τ 0).1 = a ∨ (τ 0).1 = b := by
          have hmem : (τ 0).1 ∈ ({a, b} : Finset (Atom A)) := hSab ▸ (τ 0).2
          rwa [Finset.mem_insert, Finset.mem_singleton] at hmem
        have hτ1 : (τ 1).1 = a ∨ (τ 1).1 = b := by
          have hmem : (τ 1).1 ∈ ({a, b} : Finset (Atom A)) := hSab ▸ (τ 1).2
          rwa [Finset.mem_insert, Finset.mem_singleton] at hmem
        have hσ1 : (σ 1).1 = a ∨ (σ 1).1 = b := by
          have hmem : (σ 1).1 ∈ ({a, b} : Finset (Atom A)) := hSab ▸ (σ 1).2
          rwa [Finset.mem_insert, Finset.mem_singleton] at hmem
        rw [← h0] at hneσ
        rcases hτ0 with ha | hb <;> rcases hτ1 with h1a | h1b <;> rcases hσ1 with s1a | s1b <;>
          simp_all
    | succ k =>
      rw [orderOmegaTerm, evalLexOn_inf, Bool.and_eq_true, hhead]
      constructor
      · rintro ⟨h0, htail⟩
        rw [← evalLexOn_tailOrder_reduct τ (orderOmegaTerm (tailOrder σ))] at htail
        have hnot : ¬ Models (τ 0).1 (antecedentJoin (orderOmegaTerm (tailOrder σ))) := by
          obtain ⟨_, hjoin⟩ := antecedentJoin_orderOmegaTerm (tailOrder σ)
          rw [hjoin, coe_remEvent, models_remVal_iff]
          rintro ⟨j, _, hj⟩
          rw [tailOrder_apply_val, h0] at hj
          exact Fin.succ_ne_zero j (σ.injective (Subtype.ext hj.symm))
        rw [reduct_eq_self_of_not_models (isReduced_orderOmegaTerm (tailOrder σ)) hnot] at htail
        have heq_set : eraseAtom S (τ 0).1 = eraseAtom S (σ 0).1 := eraseAtom_congr h0
        let τ' : AtomOrder (eraseAtom S (σ 0).1) (k + 2) :=
          (tailOrder τ).trans (Equiv.subtypeEquivRight fun x ↦ by rw [heq_set])
        have htail' : evalLexOn τ' (orderOmegaTerm (tailOrder σ)) = true := by
          have hsub : firstModelsBool τ' = firstModelsBool (tailOrder τ) := by
            ext c
            exact firstModelsBool_congr_order τ' (tailOrder τ) (fun _ ↦ rfl) c
          rw [evalLexOn_def, hsub, ← evalLexOn_def]
          exact htail
        have hcard : (eraseAtom S (σ 0).1).card = k + 2 := by
          rw [card_eraseAtom_of_mem (σ 0).2, hS]; omega
        have hτ'eq := (evalLexOn_orderOmegaTerm_iff hcard τ' (tailOrder σ)).mp htail'
        refine tailOrder_eq_of_head_eq h0 fun j ↦ ?_
        have h := congrArg (fun f ↦ (f j).1) hτ'eq
        simpa [τ'] using h
      · intro heq
        subst heq
        refine ⟨rfl, ?_⟩
        rw [← evalLexOn_tailOrder_reduct τ (orderOmegaTerm (tailOrder τ))]
        have hnot : ¬ Models (τ 0).1 (antecedentJoin (orderOmegaTerm (tailOrder τ))) := by
          obtain ⟨_, hjoin⟩ := antecedentJoin_orderOmegaTerm (tailOrder τ)
          rw [hjoin, coe_remEvent, models_remVal_iff]
          rintro ⟨j, _, hj⟩
          rw [tailOrder_apply_val] at hj
          exact Fin.succ_ne_zero j (τ.injective (Subtype.ext hj.symm))
        rw [reduct_eq_self_of_not_models (isReduced_orderOmegaTerm (tailOrder τ)) hnot]
        have hcard : (eraseAtom S (τ 0).1).card = k + 2 := by
          rw [card_eraseAtom_of_mem (τ 0).2, hS]; omega
        exact (evalLexOn_orderOmegaTerm_iff hcard (tailOrder τ) (tailOrder τ)).mpr rfl

@[simp]
theorem evalLex_omegaTerm_iff [Finite A] (π₁ π₂ : AtomPerm A) :
    evalLex π₁ (omegaTerm π₂) = true ↔ π₁ = π₂ := by
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  have hS : (BooleanAlgebra.atomsBelow (⊤ : A)).card = Nat.card (Atom A) := by
    have htop : BooleanAlgebra.atomsBelow (⊤ : A) = Finset.univ := by ext w; simp
    rw [htop, Finset.card_univ, Nat.card_eq_fintype_card]
  rw [evalLex_def, omegaTerm, evalLexOn_orderOmegaTerm_iff hS]
  exact ⟨fun h ↦ by
    rw [← atomPermEquivAtomOrder_apply π₁, ← atomPermEquivAtomOrder_apply π₂] at h
    exact atomPermEquivAtomOrder.injective h, fun h ↦ h ▸ rfl⟩

private lemma orderOmegaTerm_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) {S : Finset (Atom A)}
    (σ : AtomOrder S m₂) :
    orderOmegaTerm ((Fin.castOrderIso h).toEquiv.trans σ) = orderOmegaTerm σ := by
  subst h
  have : ((Fin.castOrderIso rfl).toEquiv.trans σ) = σ := by ext i; rfl
  rw [this]

private lemma permWeight_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) {S : Finset (Atom A)}
    (P : CondProb A) (σ : AtomOrder S m₂) :
    permWeight P ((Fin.castOrderIso h).toEquiv.trans σ) = permWeight P σ := by
  subst h
  have : ((Fin.castOrderIso rfl).toEquiv.trans σ) = σ := by ext i; rfl
  rw [this]

private lemma permWeight_congr {m : ℕ} {S₁ S₂ : Finset (Atom A)} (hS : S₁ = S₂)
    (P : CondProb A) (σ₁ : AtomOrder S₁ m) (σ₂ : AtomOrder S₂ m)
    (hσ : ∀ i, (σ₁ i).1 = (σ₂ i).1) : permWeight P σ₁ = permWeight P σ₂ := by
  subst hS
  have heq : σ₁ = σ₂ := by ext i; exact congrArg Subtype.val (hσ i)
  rw [heq]

private noncomputable def toSuccOrder [Finite A] {k : ℕ} (hk : Nat.card (Atom A) = k + 1)
    (π : AtomPerm A) : AtomOrder (BooleanAlgebra.atomsBelow (⊤ : A)) (k + 1) :=
  (Fin.castOrderIso hk.symm).toEquiv.trans π.toAtomOrder

private lemma toSuccOrder_zero_val [Finite A] [Nontrivial A] {k : ℕ}
    (hk : Nat.card (Atom A) = k + 1) (π : AtomPerm A) :
    (toSuccOrder hk π 0).1 = firstAtom π := by
  rw [toSuccOrder, Equiv.trans_apply, AtomPerm.toAtomOrder_apply_val, firstAtom_def]
  exact congrArg π (Fin.ext rfl)

theorem randQty_omegaTerm_ne [Finite A] [Nontrivial A] (P : CondProb A) (π : AtomPerm A)
    {w : Atom A} (hw : w ≠ firstAtom π) : randQty P (omegaTerm π) w = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (natCard_atom_pos A).ne'
  cases k with
  | zero =>
    exfalso
    apply hw
    have h1 : (π.symm w).1 < 1 := by simpa [hk] using (π.symm w).2
    have h0 : (π.symm w).1 = 0 := by omega
    have hfin : π.symm w = ⟨0, natCard_atom_pos A⟩ := Fin.ext h0
    have heq := congrArg π hfin
    rw [Equiv.apply_symm_apply] at heq
    rw [firstAtom_def]
    exact heq
  | succ m =>
    have hw_ne : w ≠ (toSuccOrder hk π 0).1 := by
      rwa [toSuccOrder_zero_val hk π]
    have hw_mem : w ∈ BooleanAlgebra.atomsBelow (⊤ : A) :=
      BooleanAlgebra.mem_atomsBelow.mpr le_top
    rw [randQty_def, omegaTerm, ← orderOmegaTerm_cast hk.symm π.toAtomOrder]
    change condPrevTerm P (reduct w (orderOmegaTerm (toSuccOrder hk π))) = 0
    rw [reduct_ne_orderOmegaTerm (toSuccOrder hk π) hw_mem hw_ne, condPrevTerm_bot]

theorem permWeight_eq_mul_randQty [Finite A] [Nontrivial A] (P : CondProb A) (π : AtomPerm A) :
    permWeight P π.toAtomOrder =
      P.eval (firstAtom π).1 ⟨⊤, top_ne_bot⟩ * randQty P (omegaTerm π) (firstAtom π) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (natCard_atom_pos A).ne'
  let S := BooleanAlgebra.atomsBelow (⊤ : A)
  have hS : S.card = k + 1 := by
    let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
    have htop : S = Finset.univ := by ext u; simp [S]
    rw [htop, Finset.card_univ, Nat.card_eq_fintype_card] at *
    exact hk
  have hcard : (eraseAtom S (toSuccOrder hk π 0).1).card = k := by
    rw [card_eraseAtom_of_mem (toSuccOrder hk π 0).2, hS]; omega
  rw [← permWeight_cast hk.symm P π.toAtomOrder]
  change permWeight P (toSuccOrder hk π) = _
  rw [permWeight_succ]
  have hrem0 : remEvent (toSuccOrder hk π) 0 = ⟨⊤, top_ne_bot⟩ := by
    apply Subtype.ext
    rw [coe_remEvent, remVal_zero_eq_sup, BooleanAlgebra.sup_atomsBelow]
  rw [hrem0, randQty_def, omegaTerm, ← orderOmegaTerm_cast hk.symm π.toAtomOrder]
  change P.eval (toSuccOrder hk π 0).1.1 ⟨⊤, top_ne_bot⟩ *
      permWeight P (tailOrder (toSuccOrder hk π)) =
    P.eval (firstAtom π).1 ⟨⊤, top_ne_bot⟩ *
      condPrevTerm P (reduct (firstAtom π) (orderOmegaTerm (toSuccOrder hk π)))
  rw [← toSuccOrder_zero_val hk π, reduct_head_orderOmegaTerm,
    condPrevTerm_orderOmegaTerm P hcard (tailOrder (toSuccOrder hk π))]

/-- Fundamental atom-permutation expansion of `X_t(w)`:
`X_t(w) = \sum_{\pi} [evalLex\;\pi\;t]\, X_{\omega_\pi}(w)`. -/
theorem randQty_eq_sum_omegaTerm [Finite A] [Nontrivial A] (P : CondProb A) (t : CondTerm A)
    (w : Atom A) :
    let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
    randQty P t w =
      ∑ π : AtomPerm A,
        if evalLex π t = true then randQty P (omegaTerm π) w else 0 := by
  intro _
  classical
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (natCard_atom_pos A).ne'
  let S := BooleanAlgebra.atomsBelow (⊤ : A)
  have hS : S.card = k + 1 := by
    let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
    have htop : S = Finset.univ := by ext u; simp [S]
    rw [htop, Finset.card_univ, Nat.card_eq_fintype_card] at *
    exact hk
  let w' : {x : Atom A // x ∈ S} := ⟨w, BooleanAlgebra.mem_atomsBelow.mpr le_top⟩
  let S' := eraseAtom S w
  have hS' : S'.card = k := by
    rw [card_eraseAtom_of_mem w'.2, hS]; omega
  have hinv : condSet (reduct w t) = ∅ ∨ antecedentJoin (reduct w t) ≤ S'.sup Subtype.val :=
    reduct_invariant_subset w'.2 (Or.inr (by rw [BooleanAlgebra.sup_atomsBelow]; exact le_top))
  have hperm := condPrevTerm_eq_sum_perm P k S' hS' (reduct w t) hinv
  let _ : Fintype (AtomOrder S' k) := Fintype.ofFinite (AtomOrder S' k)
  let _ : Fintype {π : AtomPerm A // firstAtom π = w} :=
    Fintype.ofFinite {π : AtomPerm A // firstAtom π = w}
  rw [randQty_def, hperm]
  let e : AtomOrder S' k ≃ {π : AtomPerm A // firstAtom π = w} :=
    { toFun := fun τ ↦
        ⟨AtomOrder.toAtomPerm ((Fin.castOrderIso hk).toEquiv.trans (consOrder w' τ)), by
          rw [firstAtom_def, AtomOrder.toAtomPerm_apply, Equiv.trans_apply,
            show (Fin.castOrderIso hk).toEquiv ⟨0, natCard_atom_pos A⟩ = (0 : Fin (k + 1)) from
              Fin.ext rfl,
            consOrder_zero_val]⟩
      invFun := fun π ↦
        (tailOrder (toSuccOrder hk π.1)).trans
          (Equiv.subtypeEquivRight fun x ↦ by
            rw [toSuccOrder_zero_val hk π.1, π.2])
      left_inv := fun τ ↦ by
        apply Equiv.ext
        intro j
        apply Subtype.ext
        rw [Equiv.trans_apply, Equiv.subtypeEquivRight_apply, Subtype.coe_mk, tailOrder_apply_val,
          toSuccOrder, Equiv.trans_apply, AtomPerm.toAtomOrder_apply_val,
          AtomOrder.toAtomPerm_apply, Equiv.trans_apply,
          show (Fin.castOrderIso hk).toEquiv ((Fin.castOrderIso hk.symm).toEquiv j.succ) = j.succ
            from Fin.ext rfl,
          consOrder_succ_val]
      right_inv := fun π ↦ by
        apply Subtype.ext
        apply Equiv.ext
        intro i
        obtain ⟨i_fin, hi⟩ := (Fin.castOrderIso hk.symm).surjective i
        subst hi
        cases i_fin using Fin.cases with
        | zero =>
          rw [AtomOrder.toAtomPerm_apply, Equiv.trans_apply,
            show (Fin.castOrderIso hk).toEquiv ((Fin.castOrderIso hk.symm) 0) = (0 : Fin (k + 1))
              from Fin.ext rfl,
            consOrder_zero_val]
          exact π.2.symm.trans (by rw [firstAtom_def]; exact congrArg π.1 (Fin.ext rfl))
        | succ j =>
          rw [AtomOrder.toAtomPerm_apply, Equiv.trans_apply,
            show (Fin.castOrderIso hk).toEquiv ((Fin.castOrderIso hk.symm) j.succ) = j.succ
              from Fin.ext rfl,
            consOrder_succ_val, Equiv.trans_apply, Equiv.subtypeEquivRight_apply, Subtype.coe_mk,
            tailOrder_apply_val, toSuccOrder, Equiv.trans_apply, AtomPerm.toAtomOrder_apply_val]
          exact congrArg π.1 (Fin.ext rfl) }
  have hsum_sub :
      (∑ τ : AtomOrder S' k, if evalLexOn τ (reduct w t) = true then permWeight P τ else 0) =
      ∑ π : {π : AtomPerm A // firstAtom π = w},
        if evalLex π.1 t = true then randQty P (omegaTerm π.1) w else 0 := by
    refine Fintype.sum_equiv e _ _ fun τ ↦ ?_
    let σ := consOrder w' τ
    have h_ord : (e τ).1.toAtomOrder = (Fin.castOrderIso hk).toEquiv.trans σ :=
      AtomOrder.toAtomPerm_toAtomOrder _
    have hs0 : (σ 0).1 = w := consOrder_zero_val w' τ
    have hev : evalLex (e τ).1 t = evalLexOn τ (reduct w t) := by
      rw [evalLex_def, h_ord, evalLexOn_cast hk σ t, ← evalLexOn_tailOrder_reduct σ t]
      have hred : reduct (σ 0).1 t = reduct w t := by rw [hs0]
      rw [hred]
      exact evalLexOn_congr_order (tailOrder σ) τ
        (fun j ↦ by rw [tailOrder_apply_val, consOrder_succ_val]) (reduct w t)
    have hwt : randQty P (omegaTerm (e τ).1) w = permWeight P τ := by
      have hσ : toSuccOrder hk (e τ).1 = σ := by
        ext i
        rw [toSuccOrder, h_ord, Equiv.trans_apply, Equiv.trans_apply,
          show (Fin.castOrderIso hk).toEquiv ((Fin.castOrderIso hk.symm).toEquiv i) = i from
            Fin.ext rfl]
      rw [randQty_def, omegaTerm, ← orderOmegaTerm_cast hk.symm (e τ).1.toAtomOrder]
      change condPrevTerm P (reduct w (orderOmegaTerm (toSuccOrder hk (e τ).1))) = permWeight P τ
      rw [hσ]
      have hred : reduct w (orderOmegaTerm σ) = reduct (σ 0).1 (orderOmegaTerm σ) := by rw [hs0]
      rw [hred, reduct_head_orderOmegaTerm]
      have hcard : (eraseAtom S (σ 0).1).card = k := by
        rw [card_eraseAtom_of_mem (σ 0).2, hS]; omega
      exact condPrevTerm_orderOmegaTerm P hcard (tailOrder σ) |>.trans
        (permWeight_congr (eraseAtom_congr hs0) P (tailOrder σ) τ
          fun j ↦ by rw [tailOrder_apply_val, consOrder_succ_val])
    rw [hev, hwt]
  rw [hsum_sub]
  have hfsub :
      ∑ π ∈ Finset.univ.filter (fun π : AtomPerm A ↦ firstAtom π = w),
          (if evalLex π t = true then randQty P (omegaTerm π) w else 0) =
      ∑ π : {π : AtomPerm A // firstAtom π = w},
          if evalLex π.1 t = true then randQty P (omegaTerm π.1) w else 0 :=
    Finset.sum_subtype (Finset.univ.filter fun π : AtomPerm A ↦ firstAtom π = w)
      (fun _ ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
      (fun π ↦ if evalLex π t = true then randQty P (omegaTerm π) w else 0)
  rw [← hfsub]
  refine Finset.sum_subset (Finset.subset_univ _) fun π _ hnot ↦ ?_
  rw [Finset.mem_filter, not_and] at hnot
  have hne : firstAtom π ≠ w := hnot (Finset.mem_univ π)
  rw [randQty_omegaTerm_ne P π hne.symm, ite_self]

/-- Conditional prevision expansion in terms of `omegaTerm`:
`\mathbb{P}^c(X_t) = \sum_{\pi : evalLex\;\pi\;t} \mathbb{P}^c(X_{\omega_\pi})`. -/
theorem condPrevTerm_eq_sum_omegaTerm [Finite A] [Nontrivial A] (P : CondProb A) (t : CondTerm A) :
    let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
    condPrevTerm P t =
      ∑ π : AtomPerm A,
        if evalLex π t = true then condPrevTerm P (omegaTerm π) else 0 := by
  intro _
  let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
  rw [condPrevTerm_eq_sum_atomPerm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [condPrevTerm_omegaTerm]

end Expansion

end Papers.arxiv_2204_14131
