module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "An Epistemic Interpretation of Tensor Disjunction",
arXiv:2203.13970 (v1), https://arxiv.org/abs/2203.13970. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_13970.Realizations

/-!
# Equal Expressivity of Propositional Dependence and Inquisitive Logics with General Tensors

Section 5.2 Corollary (`arXiv:2203.13970v1`, `arxivtensor.tex` lines 1482–1485): adding general
tensors $\otimes_n^k$ to $\mathbf{PD}$, $\mathbf{PDV}$, $\mathbf{PID}$, or $\mathbf{InqL}$ does
not increase their expressive power over propositional teams `PropTeam P`, and all eight logics
are mutually equally expressive via the Yang–Väänänen (2016) finite-team forbidding normal form
and inquisitive realizations (`Realizations.lean`), proved under standard Lean axioms.

## Main declarations

- Propositional dependence languages and team semantics: `PDFormula`, `PDGenFormula`,
  `PDVFormula`, `PDVGenFormula`, `PIDFormula`, `PIDGenFormula` with `TeamModels`,
  `TeamModels.anti`, `TeamModels.empty`, and `teamModels_genTensor_iff_exists`.
- Embeddings into `PLGenTensorFormula P` and `IntFormula P`: `PDFormula.toPDGen`,
  `PDFormula.toPDV`, `PDVFormula.toPDVGen`, `PDGenFormula.toPDVGen`, `PDVGenFormula.toPLGenTensor`,
  `IntFormula.toPID`, `PIDFormula.toPIDGen`, `PIDGenFormula.toPLGenTensor`,
  `PLGenTensorFormula.TeamModels`, `PLGenTensorFormula.toIntFormula`, and semantic preservation.
- Finite-team forbidding normal form (`InqL ≤ PD`): `projTeam`, `embedAssign`, `teamOfFinset`,
  `intFormula_teamModels_iff_projTeam`, `avoidChar`, `avoidAll`, `constAll`, `tensorWithCopies`,
  `forbid`, `teamModels_forbid_iff`, `intToPD`, `teamModels_intToPD_iff`.
- Equal expressivity across all eight team logics: `ExpressivelyLeOnTeams`,
  `EquallyExpressiveOnTeams`, `pd_equally_expressive_pdGen`, `pdv_equally_expressive_pdvGen`,
  `pid_equally_expressive_pidGen`, `inqL_equally_expressive_inqLGen`,
  `pd_pdv_pid_inqL_equally_expressive`, `adding_general_tensor_expressivity`,
  `all_eight_team_logics_equally_expressive`.

## Source correspondence

Corresponds to Section 5.2 (`arXiv:2203.13970v1`, `arxivtensor.tex` lines 1482–1485):
- Corollary ("Adding general tensors to $\mathbf{PD}$, $\mathbf{PDV}$, $\mathbf{PID}$ or
  $\mathbf{InqL}$ does not increase their expressive power"):
  `pd_equally_expressive_pdGen`, `pdv_equally_expressive_pdvGen`,
  `pid_equally_expressive_pidGen`, `inqL_equally_expressive_inqLGen`,
  `adding_general_tensor_expressivity`, `pd_pdv_pid_inqL_equally_expressive`,
  `all_eight_team_logics_equally_expressive`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13970

universe u v w

/-! ### Shared Cardinality and Generalized-Tensor Combinators -/

private lemma ncard_le_iff_exists_finset_card {n m : ℕ} (S : Set (Fin n)) :
    m ≤ S.ncard ↔ ∃ I : Finset (Fin n), I.card = m ∧ ∀ i ∈ I, i ∈ S := by
  refine ⟨fun hm ↦ ?_, fun ⟨I, hIc, hI⟩ ↦ ?_⟩
  · have hfin : S.Finite := Set.toFinite S
    rw [Set.ncard_eq_toFinset_card S hfin] at hm
    obtain ⟨I, hIS, hIc⟩ := Finset.exists_subset_card_eq hm
    exact ⟨I, hIc, fun i hi ↦ hfin.mem_toFinset.mp (hIS hi)⟩
  · rw [← hIc, ← Set.ncard_coe_finset I]
    exact Set.ncard_le_ncard hI (Set.toFinite S)

private lemma genTensor_two_one_iff_union {P : Type u} {t : PropTeam P}
    (Q : Fin 2 → PropTeam P → Prop) :
    (∃ ts : Fin 2 → PropTeam P, (∀ i, ts i ⊆ t) ∧ (∀ i, Q i (ts i)) ∧
      ∀ w ∈ t, ∃ I : Finset (Fin 2), I.card = 1 ∧ ∀ i ∈ I, w ∈ ts i) ↔
      ∃ u ⊆ t, ∃ v ⊆ t, u ∪ v = t ∧ Q 0 u ∧ Q 1 v := by
  refine ⟨fun ⟨ts, hsub, hQ, hcov⟩ ↦
      ⟨ts 0, hsub 0, ts 1, hsub 1, Set.Subset.antisymm
        (Set.union_subset (hsub 0) (hsub 1)) fun w hw ↦ ?_, hQ 0, hQ 1⟩,
    fun ⟨u, hut, v, hvt, huv, hu, hv⟩ ↦ ⟨![u, v], fun i ↦ by fin_cases i <;> assumption,
      fun i ↦ by fin_cases i <;> assumption, fun w hw ↦ ?_⟩⟩
  · obtain ⟨I, hIc, hI⟩ := hcov w hw
    rcases Finset.card_eq_one.mp hIc with ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl (hI 0 (Finset.mem_singleton_self 0))
    · exact Or.inr (hI 1 (Finset.mem_singleton_self 1))
  · rcases (huv.symm ▸ hw : w ∈ u ∪ v) with hwu | hwv
    · exact ⟨{0}, Finset.card_singleton 0,
        fun _ hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hwu⟩
    · exact ⟨{1}, Finset.card_singleton 1,
        fun _ hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hwv⟩

private lemma tensor_anti_helper {P : Type u} {s t : PropTeam P} {Q₁ Q₂ : PropTeam P → Prop}
    (hQ₁ : ∀ {u v : PropTeam P}, Q₁ v → u ⊆ v → Q₁ u)
    (hQ₂ : ∀ {u v : PropTeam P}, Q₂ v → u ⊆ v → Q₂ u)
    (h : ∃ u ⊆ t, ∃ v ⊆ t, u ∪ v = t ∧ Q₁ u ∧ Q₂ v) (hst : s ⊆ t) :
    ∃ u ⊆ s, ∃ v ⊆ s, u ∪ v = s ∧ Q₁ u ∧ Q₂ v := by
  rcases h with ⟨u, _, v, _, rfl, hu, hv⟩
  exact ⟨s ∩ u, Set.inter_subset_left, s ∩ v, Set.inter_subset_left,
    by rw [← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hst],
    hQ₁ hu Set.inter_subset_right, hQ₂ hv Set.inter_subset_right⟩

private lemma genTensor_anti_helper {P : Type u} {n k : ℕ} {s t : PropTeam P}
    {Q : Fin n → PropTeam P → Prop}
    (hQ : ∀ i, ∀ {u v : PropTeam P}, Q i v → u ⊆ v → Q i u)
    (h : ∃ ts : Fin n → PropTeam P, (∀ i, ts i ⊆ t) ∧ (∀ i, Q i (ts i)) ∧
      ∀ w ∈ t, k ≤ {i : Fin n | w ∈ ts i}.ncard) (hst : s ⊆ t) :
    ∃ ts : Fin n → PropTeam P, (∀ i, ts i ⊆ s) ∧ (∀ i, Q i (ts i)) ∧
      ∀ w ∈ s, k ≤ {i : Fin n | w ∈ ts i}.ncard := by
  rcases h with ⟨ts, _, hsupp, hcov⟩
  refine ⟨fun i ↦ s ∩ ts i, fun _ ↦ Set.inter_subset_left,
    fun i ↦ hQ i (hsupp i) Set.inter_subset_right, fun w hw ↦ ?_⟩
  obtain ⟨I, hIc, hI⟩ := (ncard_le_iff_exists_finset_card _).mp (hcov w (hst hw))
  exact (ncard_le_iff_exists_finset_card _).mpr ⟨I, hIc, fun i hi ↦ ⟨hw, hI i hi⟩⟩

private lemma genTensor_empty_helper {P : Type u} {n k : ℕ} {Q : Fin n → PropTeam P → Prop}
    (hQ : ∀ i, Q i ∅) :
    ∃ ts : Fin n → PropTeam P, (∀ i, ts i ⊆ ∅) ∧ (∀ i, Q i (ts i)) ∧
      ∀ w ∈ (∅ : PropTeam P), k ≤ {i : Fin n | w ∈ ts i}.ncard :=
  ⟨fun _ ↦ ∅, fun _ ↦ Set.Subset.rfl, hQ, fun _ hw ↦ hw.elim⟩

private lemma tensor_congr_helper {P : Type u} {t : PropTeam P}
    {Q₁ Q₂ R₁ R₂ : PropTeam P → Prop}
    (h₁ : ∀ u, Q₁ u ↔ R₁ u) (h₂ : ∀ v, Q₂ v ↔ R₂ v) :
    (∃ u ⊆ t, ∃ v ⊆ t, u ∪ v = t ∧ Q₁ u ∧ Q₂ v) ↔
      (∃ u ⊆ t, ∃ v ⊆ t, u ∪ v = t ∧ R₁ u ∧ R₂ v) :=
  exists_congr fun u ↦ and_congr_right fun _ ↦ exists_congr fun v ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr (h₁ u) (h₂ v)

/-! ### Syntax and Team Semantics of `PD`, `PDV`, `PID` and Their $\otimes_n^k$ Extensions -/

/-- Formulas of propositional dependence logic $\mathbf{PD}$ over propositional atoms `P`. -/
inductive PDFormula (P : Type u) : Type u where
  /-- Positive propositional literal `p`. -/ | var (p : P) : PDFormula P
  /-- Negative propositional literal `¬ p`. -/ | negVar (p : P) : PDFormula P
  /-- Falsum constant $\bot$. -/ | bot : PDFormula P
  /-- Verum constant $\top$. -/ | top : PDFormula P
  /-- Dependence atom $=(p_1, \dots, p_m, q)$. -/ | depAtom (ps : List P) (q : P) : PDFormula P
  /-- Conjunction $\varphi \land \psi$. -/ | and (φ ψ : PDFormula P) : PDFormula P
  /-- Binary tensor disjunction $\varphi \otimes \psi$. -/
  | tensor (φ ψ : PDFormula P) : PDFormula P

namespace PDFormula
variable {P : Type u}

/-- Team semantics `t ⊨ φ` for $\mathbf{PD}$-formulas on `t : PropTeam P`. -/
def TeamModels (t : PropTeam P) : PDFormula P → Prop
  | var p => ∀ w ∈ t, w p = true | negVar p => ∀ w ∈ t, w p = false
  | bot => t = ∅ | top => True
  | depAtom ps q => ∀ w₁ ∈ t, ∀ w₂ ∈ t, (∀ p ∈ ps, w₁ p = w₂ p) → w₁ q = w₂ q
  | and φ ψ => φ.TeamModels t ∧ ψ.TeamModels t
  | tensor φ ψ => ∃ u ⊆ t, ∃ v ⊆ t, u ∪ v = t ∧ φ.TeamModels u ∧ ψ.TeamModels v

@[simp, grind =] lemma teamModels_var (t : PropTeam P) (p : P) :
    (var p).TeamModels t ↔ ∀ w ∈ t, w p = true := Iff.rfl
@[simp, grind =] lemma teamModels_negVar (t : PropTeam P) (p : P) :
    (negVar p).TeamModels t ↔ ∀ w ∈ t, w p = false := Iff.rfl
@[simp, grind =] lemma teamModels_bot (t : PropTeam P) :
    (bot : PDFormula P).TeamModels t ↔ t = ∅ := Iff.rfl
@[simp, grind =] lemma teamModels_top (t : PropTeam P) :
    (top : PDFormula P).TeamModels t ↔ True := Iff.rfl
@[simp, grind =] lemma teamModels_depAtom (t : PropTeam P) (ps : List P) (q : P) :
    (depAtom ps q).TeamModels t ↔
      ∀ w₁ ∈ t, ∀ w₂ ∈ t, (∀ p ∈ ps, w₁ p = w₂ p) → w₁ q = w₂ q := Iff.rfl
@[simp, grind =] lemma teamModels_and (t : PropTeam P) (φ ψ : PDFormula P) :
    (φ.and ψ).TeamModels t ↔ φ.TeamModels t ∧ ψ.TeamModels t := Iff.rfl
@[simp, grind =] lemma teamModels_tensor (t : PropTeam P) (φ ψ : PDFormula P) :
    (φ.tensor ψ).TeamModels t ↔
      ∃ u ⊆ t, ∃ v ⊆ t, u ∪ v = t ∧ φ.TeamModels u ∧ ψ.TeamModels v := Iff.rfl

/-- Downward closure of $\mathbf{PD}$ team semantics. -/
theorem TeamModels.anti {φ : PDFormula P} {s t : PropTeam P}
    (h : φ.TeamModels t) (hst : s ⊆ t) : φ.TeamModels s := by
  induction φ generalizing s t with
  | var _ | negVar _ => exact fun w hw ↦ h w (hst hw)
  | bot => exact Set.subset_empty_iff.mp (h ▸ hst)
  | top => trivial
  | depAtom _ _ => exact fun w₁ hw₁ w₂ hw₂ ↦ h w₁ (hst hw₁) w₂ (hst hw₂)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hst, ih₂ h.2 hst⟩
  | tensor _ _ ih₁ ih₂ => exact tensor_anti_helper ih₁ ih₂ h hst

/-- Empty-team property for $\mathbf{PD}$. -/
@[simp] theorem TeamModels.empty (φ : PDFormula P) : φ.TeamModels ∅ := by
  induction φ with
  | var _ | negVar _ | depAtom _ _ => exact fun _ hw ↦ hw.elim
  | bot => rfl | top => trivial | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | tensor _ _ ih₁ ih₂ => exact ⟨∅, Set.Subset.rfl, ∅, Set.Subset.rfl, Set.empty_union ∅, ih₁, ih₂⟩

end PDFormula

/-- Formulas of $\mathbf{PD}^{\otimes_n^k}$ extending $\mathbf{PD}$ with generalized
$k$-of-$n$ tensors $\otimes_n^k$. -/
inductive PDGenFormula (P : Type u) : Type u where
  /-- Positive propositional literal `p`. -/ | var (p : P) : PDGenFormula P
  /-- Negative propositional literal `¬ p`. -/ | negVar (p : P) : PDGenFormula P
  /-- Falsum constant $\bot$. -/ | bot : PDGenFormula P
  /-- Verum constant $\top$. -/ | top : PDGenFormula P
  /-- Dependence atom $=(p_1, \dots, p_m, q)$. -/ | depAtom (ps : List P) (q : P) : PDGenFormula P
  /-- Conjunction $\varphi \land \psi$. -/ | and (φ ψ : PDGenFormula P) : PDGenFormula P
  /-- Binary tensor disjunction $\varphi \otimes \psi$. -/
  | tensor (φ ψ : PDGenFormula P) : PDGenFormula P
  /-- Generalized $k$-of-$n$ tensor $\otimes_n^k(\varphi_1, \dots, \varphi_n)$. -/
  | genTensor (n k : ℕ) (hn : 2 ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n)
      (args : Fin n → PDGenFormula P) : PDGenFormula P

namespace PDGenFormula
variable {P : Type u}

/-- Team semantics `t ⊨ φ` for $\mathbf{PD}^{\otimes_n^k}$-formulas on `t : PropTeam P`. -/
def TeamModels (t : PropTeam P) : PDGenFormula P → Prop
  | var p => ∀ w ∈ t, w p = true | negVar p => ∀ w ∈ t, w p = false
  | bot => t = ∅ | top => True
  | depAtom ps q => ∀ w₁ ∈ t, ∀ w₂ ∈ t, (∀ p ∈ ps, w₁ p = w₂ p) → w₁ q = w₂ q
  | and φ ψ => φ.TeamModels t ∧ ψ.TeamModels t
  | tensor φ ψ => ∃ u ⊆ t, ∃ v ⊆ t, u ∪ v = t ∧ φ.TeamModels u ∧ ψ.TeamModels v
  | genTensor n k _ _ _ args =>
      ∃ ts : Fin n → PropTeam P, (∀ i, ts i ⊆ t) ∧ (∀ i, (args i).TeamModels (ts i)) ∧
        ∀ w ∈ t, k ≤ {i : Fin n | w ∈ ts i}.ncard

@[simp, grind =] lemma teamModels_var (t : PropTeam P) (p : P) :
    (var p).TeamModels t ↔ ∀ w ∈ t, w p = true := Iff.rfl
@[simp, grind =] lemma teamModels_negVar (t : PropTeam P) (p : P) :
    (negVar p).TeamModels t ↔ ∀ w ∈ t, w p = false := Iff.rfl
@[simp, grind =] lemma teamModels_bot (t : PropTeam P) :
    (bot : PDGenFormula P).TeamModels t ↔ t = ∅ := Iff.rfl
@[simp, grind =] lemma teamModels_top (t : PropTeam P) :
    (top : PDGenFormula P).TeamModels t ↔ True := Iff.rfl
@[simp, grind =] lemma teamModels_depAtom (t : PropTeam P) (ps : List P) (q : P) :
    (depAtom ps q).TeamModels t ↔
      ∀ w₁ ∈ t, ∀ w₂ ∈ t, (∀ p ∈ ps, w₁ p = w₂ p) → w₁ q = w₂ q := Iff.rfl
@[simp, grind =] lemma teamModels_and (t : PropTeam P) (φ ψ : PDGenFormula P) :
    (φ.and ψ).TeamModels t ↔ φ.TeamModels t ∧ ψ.TeamModels t := Iff.rfl
@[simp, grind =] lemma teamModels_tensor (t : PropTeam P) (φ ψ : PDGenFormula P) :
    (φ.tensor ψ).TeamModels t ↔
      ∃ u ⊆ t, ∃ v ⊆ t, u ∪ v = t ∧ φ.TeamModels u ∧ ψ.TeamModels v := Iff.rfl
@[simp, grind =] lemma teamModels_genTensor (t : PropTeam P) (n k : ℕ) (hn : 2 ≤ n) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ n) (args : Fin n → PDGenFormula P) :
    (genTensor n k hn hk₁ hk₂ args).TeamModels t ↔
      ∃ ts : Fin n → PropTeam P, (∀ i, ts i ⊆ t) ∧ (∀ i, (args i).TeamModels (ts i)) ∧
        ∀ w ∈ t, k ≤ {i : Fin n | w ∈ ts i}.ncard := Iff.rfl

/-- Characterization of generalized tensor team semantics in `PDGenFormula` via `k`-element
index finsets. -/
theorem teamModels_genTensor_iff_exists (t : PropTeam P) {n k : ℕ} (hn : 2 ≤ n) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ n) (args : Fin n → PDGenFormula P) :
    (genTensor n k hn hk₁ hk₂ args).TeamModels t ↔
      ∃ ts : Fin n → PropTeam P, (∀ i, ts i ⊆ t) ∧ (∀ i, (args i).TeamModels (ts i)) ∧
        ∀ w ∈ t, ∃ I : Finset (Fin n), I.card = k ∧ ∀ i ∈ I, w ∈ ts i := by
  rw [teamModels_genTensor]
  exact exists_congr fun ts ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun w _ ↦ ncard_le_iff_exists_finset_card {i : Fin n | w ∈ ts i}

/-- Downward closure of $\mathbf{PD}^{\otimes_n^k}$ team semantics. -/
theorem TeamModels.anti {φ : PDGenFormula P} {s t : PropTeam P}
    (h : φ.TeamModels t) (hst : s ⊆ t) : φ.TeamModels s := by
  induction φ generalizing s t with
  | var _ | negVar _ => exact fun w hw ↦ h w (hst hw)
  | bot => exact Set.subset_empty_iff.mp (h ▸ hst)
  | top => trivial
  | depAtom _ _ => exact fun w₁ hw₁ w₂ hw₂ ↦ h w₁ (hst hw₁) w₂ (hst hw₂)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hst, ih₂ h.2 hst⟩
  | tensor _ _ ih₁ ih₂ => exact tensor_anti_helper ih₁ ih₂ h hst
  | genTensor _ _ _ _ _ _ ih => exact genTensor_anti_helper ih h hst

/-- Empty-team property for $\mathbf{PD}^{\otimes_n^k}$. -/
@[simp] theorem TeamModels.empty (φ : PDGenFormula P) : φ.TeamModels ∅ := by
  induction φ with
  | var _ | negVar _ | depAtom _ _ => exact fun _ hw ↦ hw.elim
  | bot => rfl | top => trivial | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | tensor _ _ ih₁ ih₂ => exact ⟨∅, Set.Subset.rfl, ∅, Set.Subset.rfl, Set.empty_union ∅, ih₁, ih₂⟩
  | genTensor _ _ _ _ _ args ih =>
    exact genTensor_empty_helper (Q := fun i s ↦ (args i).TeamModels s) ih

end PDGenFormula

/-- Formulas of propositional dependence logic with inquisitive disjunction $\mathbf{PDV}$. -/
inductive PDVFormula (P : Type u) : Type u where
  /-- Positive propositional literal `p`. -/ | var (p : P) : PDVFormula P
  /-- Negative propositional literal `¬ p`. -/ | negVar (p : P) : PDVFormula P
  /-- Falsum constant $\bot$. -/ | bot : PDVFormula P
  /-- Verum constant $\top$. -/ | top : PDVFormula P
  /-- Dependence atom $=(p_1, \dots, p_m, q)$. -/ | depAtom (ps : List P) (q : P) : PDVFormula P
  /-- Conjunction $\varphi \land \psi$. -/ | and (φ ψ : PDVFormula P) : PDVFormula P
  /-- Binary tensor disjunction $\varphi \otimes \psi$. -/
  | tensor (φ ψ : PDVFormula P) : PDVFormula P
  /-- Inquisitive disjunction $\varphi \lor \psi$. -/ | or (φ ψ : PDVFormula P) : PDVFormula P

namespace PDVFormula
variable {P : Type u}

/-- Team semantics `t ⊨ φ` for $\mathbf{PDV}$-formulas on `t : PropTeam P`. -/
def TeamModels (t : PropTeam P) : PDVFormula P → Prop
  | var p => ∀ w ∈ t, w p = true | negVar p => ∀ w ∈ t, w p = false
  | bot => t = ∅ | top => True
  | depAtom ps q => ∀ w₁ ∈ t, ∀ w₂ ∈ t, (∀ p ∈ ps, w₁ p = w₂ p) → w₁ q = w₂ q
  | and φ ψ => φ.TeamModels t ∧ ψ.TeamModels t
  | tensor φ ψ => ∃ u ⊆ t, ∃ v ⊆ t, u ∪ v = t ∧ φ.TeamModels u ∧ ψ.TeamModels v
  | or φ ψ => φ.TeamModels t ∨ ψ.TeamModels t

@[simp, grind =] lemma teamModels_var (t : PropTeam P) (p : P) :
    (var p).TeamModels t ↔ ∀ w ∈ t, w p = true := Iff.rfl
@[simp, grind =] lemma teamModels_negVar (t : PropTeam P) (p : P) :
    (negVar p).TeamModels t ↔ ∀ w ∈ t, w p = false := Iff.rfl
@[simp, grind =] lemma teamModels_bot (t : PropTeam P) :
    (bot : PDVFormula P).TeamModels t ↔ t = ∅ := Iff.rfl
@[simp, grind =] lemma teamModels_top (t : PropTeam P) :
    (top : PDVFormula P).TeamModels t ↔ True := Iff.rfl
@[simp, grind =] lemma teamModels_depAtom (t : PropTeam P) (ps : List P) (q : P) :
    (depAtom ps q).TeamModels t ↔
      ∀ w₁ ∈ t, ∀ w₂ ∈ t, (∀ p ∈ ps, w₁ p = w₂ p) → w₁ q = w₂ q := Iff.rfl
@[simp, grind =] lemma teamModels_and (t : PropTeam P) (φ ψ : PDVFormula P) :
    (φ.and ψ).TeamModels t ↔ φ.TeamModels t ∧ ψ.TeamModels t := Iff.rfl
@[simp, grind =] lemma teamModels_tensor (t : PropTeam P) (φ ψ : PDVFormula P) :
    (φ.tensor ψ).TeamModels t ↔
      ∃ u ⊆ t, ∃ v ⊆ t, u ∪ v = t ∧ φ.TeamModels u ∧ ψ.TeamModels v := Iff.rfl
@[simp, grind =] lemma teamModels_or (t : PropTeam P) (φ ψ : PDVFormula P) :
    (φ.or ψ).TeamModels t ↔ φ.TeamModels t ∨ ψ.TeamModels t := Iff.rfl

/-- Downward closure of $\mathbf{PDV}$ team semantics. -/
theorem TeamModels.anti {φ : PDVFormula P} {s t : PropTeam P}
    (h : φ.TeamModels t) (hst : s ⊆ t) : φ.TeamModels s := by
  induction φ generalizing s t with
  | var _ | negVar _ => exact fun w hw ↦ h w (hst hw)
  | bot => exact Set.subset_empty_iff.mp (h ▸ hst)
  | top => trivial
  | depAtom _ _ => exact fun w₁ hw₁ w₂ hw₂ ↦ h w₁ (hst hw₁) w₂ (hst hw₂)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hst, ih₂ h.2 hst⟩
  | tensor _ _ ih₁ ih₂ => exact tensor_anti_helper ih₁ ih₂ h hst
  | or _ _ ih₁ ih₂ => exact h.elim (fun h₁ ↦ Or.inl (ih₁ h₁ hst)) (fun h₂ ↦ Or.inr (ih₂ h₂ hst))

/-- Empty-team property for $\mathbf{PDV}$. -/
@[simp] theorem TeamModels.empty (φ : PDVFormula P) : φ.TeamModels ∅ := by
  induction φ with
  | var _ | negVar _ | depAtom _ _ => exact fun _ hw ↦ hw.elim
  | bot => rfl | top => trivial | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | tensor _ _ ih₁ ih₂ => exact ⟨∅, Set.Subset.rfl, ∅, Set.Subset.rfl, Set.empty_union ∅, ih₁, ih₂⟩
  | or _ _ ih₁ _ => exact Or.inl ih₁

end PDVFormula

/-- Formulas of $\mathbf{PDV}^{\otimes_n^k}$ extending $\mathbf{PDV}$ with generalized
$k$-of-$n$ tensors $\otimes_n^k$. -/
inductive PDVGenFormula (P : Type u) : Type u where
  /-- Positive propositional literal `p`. -/ | var (p : P) : PDVGenFormula P
  /-- Negative propositional literal `¬ p`. -/ | negVar (p : P) : PDVGenFormula P
  /-- Falsum constant $\bot$. -/ | bot : PDVGenFormula P
  /-- Verum constant $\top$. -/ | top : PDVGenFormula P
  /-- Dependence atom $=(p_1, \dots, p_m, q)$. -/ | depAtom (ps : List P) (q : P) : PDVGenFormula P
  /-- Conjunction $\varphi \land \psi$. -/ | and (φ ψ : PDVGenFormula P) : PDVGenFormula P
  /-- Binary tensor disjunction $\varphi \otimes \psi$. -/
  | tensor (φ ψ : PDVGenFormula P) : PDVGenFormula P
  /-- Inquisitive disjunction $\varphi \lor \psi$. -/ | or (φ ψ : PDVGenFormula P) : PDVGenFormula P
  /-- Generalized $k$-of-$n$ tensor $\otimes_n^k(\varphi_1, \dots, \varphi_n)$. -/
  | genTensor (n k : ℕ) (hn : 2 ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n)
      (args : Fin n → PDVGenFormula P) : PDVGenFormula P

namespace PDVGenFormula
variable {P : Type u}

/-- Team semantics `t ⊨ φ` for $\mathbf{PDV}^{\otimes_n^k}$-formulas on `t : PropTeam P`. -/
def TeamModels (t : PropTeam P) : PDVGenFormula P → Prop
  | var p => ∀ w ∈ t, w p = true | negVar p => ∀ w ∈ t, w p = false
  | bot => t = ∅ | top => True
  | depAtom ps q => ∀ w₁ ∈ t, ∀ w₂ ∈ t, (∀ p ∈ ps, w₁ p = w₂ p) → w₁ q = w₂ q
  | and φ ψ => φ.TeamModels t ∧ ψ.TeamModels t
  | tensor φ ψ => ∃ u ⊆ t, ∃ v ⊆ t, u ∪ v = t ∧ φ.TeamModels u ∧ ψ.TeamModels v
  | or φ ψ => φ.TeamModels t ∨ ψ.TeamModels t
  | genTensor n k _ _ _ args =>
      ∃ ts : Fin n → PropTeam P, (∀ i, ts i ⊆ t) ∧ (∀ i, (args i).TeamModels (ts i)) ∧
        ∀ w ∈ t, k ≤ {i : Fin n | w ∈ ts i}.ncard

@[simp, grind =] lemma teamModels_var (t : PropTeam P) (p : P) :
    (var p).TeamModels t ↔ ∀ w ∈ t, w p = true := Iff.rfl
@[simp, grind =] lemma teamModels_negVar (t : PropTeam P) (p : P) :
    (negVar p).TeamModels t ↔ ∀ w ∈ t, w p = false := Iff.rfl
@[simp, grind =] lemma teamModels_bot (t : PropTeam P) :
    (bot : PDVGenFormula P).TeamModels t ↔ t = ∅ := Iff.rfl
@[simp, grind =] lemma teamModels_top (t : PropTeam P) :
    (top : PDVGenFormula P).TeamModels t ↔ True := Iff.rfl
@[simp, grind =] lemma teamModels_depAtom (t : PropTeam P) (ps : List P) (q : P) :
    (depAtom ps q).TeamModels t ↔
      ∀ w₁ ∈ t, ∀ w₂ ∈ t, (∀ p ∈ ps, w₁ p = w₂ p) → w₁ q = w₂ q := Iff.rfl
@[simp, grind =] lemma teamModels_and (t : PropTeam P) (φ ψ : PDVGenFormula P) :
    (φ.and ψ).TeamModels t ↔ φ.TeamModels t ∧ ψ.TeamModels t := Iff.rfl
@[simp, grind =] lemma teamModels_tensor (t : PropTeam P) (φ ψ : PDVGenFormula P) :
    (φ.tensor ψ).TeamModels t ↔
      ∃ u ⊆ t, ∃ v ⊆ t, u ∪ v = t ∧ φ.TeamModels u ∧ ψ.TeamModels v := Iff.rfl
@[simp, grind =] lemma teamModels_or (t : PropTeam P) (φ ψ : PDVGenFormula P) :
    (φ.or ψ).TeamModels t ↔ φ.TeamModels t ∨ ψ.TeamModels t := Iff.rfl
@[simp, grind =] lemma teamModels_genTensor (t : PropTeam P) (n k : ℕ) (hn : 2 ≤ n) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ n) (args : Fin n → PDVGenFormula P) :
    (genTensor n k hn hk₁ hk₂ args).TeamModels t ↔
      ∃ ts : Fin n → PropTeam P, (∀ i, ts i ⊆ t) ∧ (∀ i, (args i).TeamModels (ts i)) ∧
        ∀ w ∈ t, k ≤ {i : Fin n | w ∈ ts i}.ncard := Iff.rfl

/-- Characterization of generalized tensor team semantics in `PDVGenFormula` via `k`-element
index finsets. -/
theorem teamModels_genTensor_iff_exists (t : PropTeam P) {n k : ℕ} (hn : 2 ≤ n) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ n) (args : Fin n → PDVGenFormula P) :
    (genTensor n k hn hk₁ hk₂ args).TeamModels t ↔
      ∃ ts : Fin n → PropTeam P, (∀ i, ts i ⊆ t) ∧ (∀ i, (args i).TeamModels (ts i)) ∧
        ∀ w ∈ t, ∃ I : Finset (Fin n), I.card = k ∧ ∀ i ∈ I, w ∈ ts i := by
  rw [teamModels_genTensor]
  exact exists_congr fun ts ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun w _ ↦ ncard_le_iff_exists_finset_card {i : Fin n | w ∈ ts i}

/-- Downward closure of $\mathbf{PDV}^{\otimes_n^k}$ team semantics. -/
theorem TeamModels.anti {φ : PDVGenFormula P} {s t : PropTeam P}
    (h : φ.TeamModels t) (hst : s ⊆ t) : φ.TeamModels s := by
  induction φ generalizing s t with
  | var _ | negVar _ => exact fun w hw ↦ h w (hst hw)
  | bot => exact Set.subset_empty_iff.mp (h ▸ hst)
  | top => trivial
  | depAtom _ _ => exact fun w₁ hw₁ w₂ hw₂ ↦ h w₁ (hst hw₁) w₂ (hst hw₂)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hst, ih₂ h.2 hst⟩
  | tensor _ _ ih₁ ih₂ => exact tensor_anti_helper ih₁ ih₂ h hst
  | or _ _ ih₁ ih₂ => exact h.elim (fun h₁ ↦ Or.inl (ih₁ h₁ hst)) (fun h₂ ↦ Or.inr (ih₂ h₂ hst))
  | genTensor _ _ _ _ _ _ ih => exact genTensor_anti_helper ih h hst

/-- Empty-team property for $\mathbf{PDV}^{\otimes_n^k}$. -/
@[simp] theorem TeamModels.empty (φ : PDVGenFormula P) : φ.TeamModels ∅ := by
  induction φ with
  | var _ | negVar _ | depAtom _ _ => exact fun _ hw ↦ hw.elim
  | bot => rfl | top => trivial | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | tensor _ _ ih₁ ih₂ => exact ⟨∅, Set.Subset.rfl, ∅, Set.Subset.rfl, Set.empty_union ∅, ih₁, ih₂⟩
  | or _ _ ih₁ _ => exact Or.inl ih₁
  | genTensor _ _ _ _ _ args ih =>
    exact genTensor_empty_helper (Q := fun i s ↦ (args i).TeamModels s) ih

end PDVGenFormula

/-- Formulas of propositional intuitionistic dependence logic $\mathbf{PID}$ over `P`. -/
inductive PIDFormula (P : Type u) : Type u where
  /-- Propositional variable `p`. -/ | var (p : P) : PIDFormula P
  /-- Falsum constant $\bot$. -/ | bot : PIDFormula P
  /-- Dependence atom $=(p_1, \dots, p_m, q)$. -/ | depAtom (ps : List P) (q : P) : PIDFormula P
  /-- Conjunction $\varphi \land \psi$. -/ | and (φ ψ : PIDFormula P) : PIDFormula P
  /-- Intuitionistic disjunction $\varphi \lor \psi$. -/ | or (φ ψ : PIDFormula P) : PIDFormula P
  /-- Intuitionistic implication $\varphi \to \psi$. -/ | imp (φ ψ : PIDFormula P) : PIDFormula P

namespace PIDFormula
variable {P : Type u}

/-- Derived verum $\top := \bot \to \bot$ in $\mathbf{PID}$. -/
def top : PIDFormula P := bot.imp bot
lemma top_def : (top : PIDFormula P) = bot.imp bot := rfl
/-- Derived negation $\neg \varphi := \varphi \to \bot$ in $\mathbf{PID}$. -/
def neg (φ : PIDFormula P) : PIDFormula P := φ.imp bot
lemma neg_def (φ : PIDFormula P) : φ.neg = φ.imp bot := rfl

/-- Team semantics `t ⊨ φ` for $\mathbf{PID}$-formulas on `t : PropTeam P`. -/
def TeamModels (t : PropTeam P) : PIDFormula P → Prop
  | var p => ∀ w ∈ t, w p = true | bot => t = ∅
  | depAtom ps q => ∀ w₁ ∈ t, ∀ w₂ ∈ t, (∀ p ∈ ps, w₁ p = w₂ p) → w₁ q = w₂ q
  | and φ ψ => φ.TeamModels t ∧ ψ.TeamModels t
  | or φ ψ => φ.TeamModels t ∨ ψ.TeamModels t
  | imp φ ψ => ∀ s ⊆ t, φ.TeamModels s → ψ.TeamModels s

@[simp, grind =] lemma teamModels_var (t : PropTeam P) (p : P) :
    (var p).TeamModels t ↔ ∀ w ∈ t, w p = true := Iff.rfl
@[simp, grind =] lemma teamModels_bot (t : PropTeam P) :
    (bot : PIDFormula P).TeamModels t ↔ t = ∅ := Iff.rfl
@[simp, grind =] lemma teamModels_depAtom (t : PropTeam P) (ps : List P) (q : P) :
    (depAtom ps q).TeamModels t ↔
      ∀ w₁ ∈ t, ∀ w₂ ∈ t, (∀ p ∈ ps, w₁ p = w₂ p) → w₁ q = w₂ q := Iff.rfl
@[simp, grind =] lemma teamModels_and (t : PropTeam P) (φ ψ : PIDFormula P) :
    (φ.and ψ).TeamModels t ↔ φ.TeamModels t ∧ ψ.TeamModels t := Iff.rfl
@[simp, grind =] lemma teamModels_or (t : PropTeam P) (φ ψ : PIDFormula P) :
    (φ.or ψ).TeamModels t ↔ φ.TeamModels t ∨ ψ.TeamModels t := Iff.rfl
@[simp, grind =] lemma teamModels_imp (t : PropTeam P) (φ ψ : PIDFormula P) :
    (φ.imp ψ).TeamModels t ↔ ∀ s ⊆ t, φ.TeamModels s → ψ.TeamModels s := Iff.rfl
@[simp, grind =] lemma teamModels_top (t : PropTeam P) :
    (top : PIDFormula P).TeamModels t ↔ True := by simp [top_def]
lemma teamModels_neg (t : PropTeam P) (φ : PIDFormula P) :
    φ.neg.TeamModels t ↔ ∀ s ⊆ t, φ.TeamModels s → s = ∅ := Iff.rfl

/-- Downward closure of $\mathbf{PID}$ team semantics. -/
theorem TeamModels.anti {φ : PIDFormula P} {s t : PropTeam P}
    (h : φ.TeamModels t) (hst : s ⊆ t) : φ.TeamModels s := by
  induction φ generalizing s t with
  | var _ => exact fun w hw ↦ h w (hst hw)
  | bot => exact Set.subset_empty_iff.mp (h ▸ hst)
  | depAtom _ _ => exact fun w₁ hw₁ w₂ hw₂ ↦ h w₁ (hst hw₁) w₂ (hst hw₂)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hst, ih₂ h.2 hst⟩
  | or _ _ ih₁ ih₂ => exact h.elim (fun h₁ ↦ Or.inl (ih₁ h₁ hst)) (fun h₂ ↦ Or.inr (ih₂ h₂ hst))
  | imp _ _ _ _ => exact fun r hrs hr ↦ h r (hrs.trans hst) hr

/-- Empty-team property for $\mathbf{PID}$. -/
@[simp] theorem TeamModels.empty (φ : PIDFormula P) : φ.TeamModels ∅ := by
  induction φ with
  | var _ | depAtom _ _ => exact fun _ hw ↦ hw.elim
  | bot => rfl | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩ | or _ _ ih₁ _ => exact Or.inl ih₁
  | imp _ _ _ ih₂ => exact fun _ hs _ ↦ (Set.subset_empty_iff.mp hs).symm ▸ ih₂

end PIDFormula

/-- Formulas of $\mathbf{PID}^{\otimes_n^k}$ extending $\mathbf{PID}$ with generalized
$k$-of-$n$ tensors $\otimes_n^k$. -/
inductive PIDGenFormula (P : Type u) : Type u where
  /-- Propositional variable `p`. -/ | var (p : P) : PIDGenFormula P
  /-- Falsum constant $\bot$. -/ | bot : PIDGenFormula P
  /-- Dependence atom $=(p_1, \dots, p_m, q)$. -/ | depAtom (ps : List P) (q : P) : PIDGenFormula P
  /-- Conjunction $\varphi \land \psi$. -/ | and (φ ψ : PIDGenFormula P) : PIDGenFormula P
  /-- Intuitionistic disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : PIDGenFormula P) : PIDGenFormula P
  /-- Intuitionistic implication $\varphi \to \psi$. -/
  | imp (φ ψ : PIDGenFormula P) : PIDGenFormula P
  /-- Generalized $k$-of-$n$ tensor $\otimes_n^k(\varphi_1, \dots, \varphi_n)$. -/
  | genTensor (n k : ℕ) (hn : 2 ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n)
      (args : Fin n → PIDGenFormula P) : PIDGenFormula P

namespace PIDGenFormula
variable {P : Type u}

/-- Derived verum $\top := \bot \to \bot$ in $\mathbf{PID}^{\otimes_n^k}$. -/
def top : PIDGenFormula P := bot.imp bot
lemma top_def : (top : PIDGenFormula P) = bot.imp bot := rfl
/-- Derived negation $\neg \varphi := \varphi \to \bot$ in $\mathbf{PID}^{\otimes_n^k}$. -/
def neg (φ : PIDGenFormula P) : PIDGenFormula P := φ.imp bot
lemma neg_def (φ : PIDGenFormula P) : φ.neg = φ.imp bot := rfl

/-- Team semantics `t ⊨ φ` for $\mathbf{PID}^{\otimes_n^k}$-formulas on `t : PropTeam P`. -/
def TeamModels (t : PropTeam P) : PIDGenFormula P → Prop
  | var p => ∀ w ∈ t, w p = true | bot => t = ∅
  | depAtom ps q => ∀ w₁ ∈ t, ∀ w₂ ∈ t, (∀ p ∈ ps, w₁ p = w₂ p) → w₁ q = w₂ q
  | and φ ψ => φ.TeamModels t ∧ ψ.TeamModels t
  | or φ ψ => φ.TeamModels t ∨ ψ.TeamModels t
  | imp φ ψ => ∀ s ⊆ t, φ.TeamModels s → ψ.TeamModels s
  | genTensor n k _ _ _ args =>
      ∃ ts : Fin n → PropTeam P, (∀ i, ts i ⊆ t) ∧ (∀ i, (args i).TeamModels (ts i)) ∧
        ∀ w ∈ t, k ≤ {i : Fin n | w ∈ ts i}.ncard

@[simp, grind =] lemma teamModels_var (t : PropTeam P) (p : P) :
    (var p).TeamModels t ↔ ∀ w ∈ t, w p = true := Iff.rfl
@[simp, grind =] lemma teamModels_bot (t : PropTeam P) :
    (bot : PIDGenFormula P).TeamModels t ↔ t = ∅ := Iff.rfl
@[simp, grind =] lemma teamModels_depAtom (t : PropTeam P) (ps : List P) (q : P) :
    (depAtom ps q).TeamModels t ↔
      ∀ w₁ ∈ t, ∀ w₂ ∈ t, (∀ p ∈ ps, w₁ p = w₂ p) → w₁ q = w₂ q := Iff.rfl
@[simp, grind =] lemma teamModels_and (t : PropTeam P) (φ ψ : PIDGenFormula P) :
    (φ.and ψ).TeamModels t ↔ φ.TeamModels t ∧ ψ.TeamModels t := Iff.rfl
@[simp, grind =] lemma teamModels_or (t : PropTeam P) (φ ψ : PIDGenFormula P) :
    (φ.or ψ).TeamModels t ↔ φ.TeamModels t ∨ ψ.TeamModels t := Iff.rfl
@[simp, grind =] lemma teamModels_imp (t : PropTeam P) (φ ψ : PIDGenFormula P) :
    (φ.imp ψ).TeamModels t ↔ ∀ s ⊆ t, φ.TeamModels s → ψ.TeamModels s := Iff.rfl
@[simp, grind =] lemma teamModels_top (t : PropTeam P) :
    (top : PIDGenFormula P).TeamModels t ↔ True := by simp [top_def]
lemma teamModels_neg (t : PropTeam P) (φ : PIDGenFormula P) :
    φ.neg.TeamModels t ↔ ∀ s ⊆ t, φ.TeamModels s → s = ∅ := Iff.rfl
@[simp, grind =] lemma teamModels_genTensor (t : PropTeam P) (n k : ℕ) (hn : 2 ≤ n) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ n) (args : Fin n → PIDGenFormula P) :
    (genTensor n k hn hk₁ hk₂ args).TeamModels t ↔
      ∃ ts : Fin n → PropTeam P, (∀ i, ts i ⊆ t) ∧ (∀ i, (args i).TeamModels (ts i)) ∧
        ∀ w ∈ t, k ≤ {i : Fin n | w ∈ ts i}.ncard := Iff.rfl

/-- Characterization of generalized tensor team semantics in `PIDGenFormula` via `k`-element
index finsets. -/
theorem teamModels_genTensor_iff_exists (t : PropTeam P) {n k : ℕ} (hn : 2 ≤ n) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ n) (args : Fin n → PIDGenFormula P) :
    (genTensor n k hn hk₁ hk₂ args).TeamModels t ↔
      ∃ ts : Fin n → PropTeam P, (∀ i, ts i ⊆ t) ∧ (∀ i, (args i).TeamModels (ts i)) ∧
        ∀ w ∈ t, ∃ I : Finset (Fin n), I.card = k ∧ ∀ i ∈ I, w ∈ ts i := by
  rw [teamModels_genTensor]
  exact exists_congr fun ts ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun w _ ↦ ncard_le_iff_exists_finset_card {i : Fin n | w ∈ ts i}

/-- Downward closure of $\mathbf{PID}^{\otimes_n^k}$ team semantics. -/
theorem TeamModels.anti {φ : PIDGenFormula P} {s t : PropTeam P}
    (h : φ.TeamModels t) (hst : s ⊆ t) : φ.TeamModels s := by
  induction φ generalizing s t with
  | var _ => exact fun w hw ↦ h w (hst hw)
  | bot => exact Set.subset_empty_iff.mp (h ▸ hst)
  | depAtom _ _ => exact fun w₁ hw₁ w₂ hw₂ ↦ h w₁ (hst hw₁) w₂ (hst hw₂)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hst, ih₂ h.2 hst⟩
  | or _ _ ih₁ ih₂ => exact h.elim (fun h₁ ↦ Or.inl (ih₁ h₁ hst)) (fun h₂ ↦ Or.inr (ih₂ h₂ hst))
  | imp _ _ _ _ => exact fun r hrs hr ↦ h r (hrs.trans hst) hr
  | genTensor _ _ _ _ _ _ ih => exact genTensor_anti_helper ih h hst

/-- Empty-team property for $\mathbf{PID}^{\otimes_n^k}$. -/
@[simp] theorem TeamModels.empty (φ : PIDGenFormula P) : φ.TeamModels ∅ := by
  induction φ with
  | var _ | depAtom _ _ => exact fun _ hw ↦ hw.elim
  | bot => rfl | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩ | or _ _ ih₁ _ => exact Or.inl ih₁
  | imp _ _ _ ih₂ => exact fun _ hs _ ↦ (Set.subset_empty_iff.mp hs).symm ▸ ih₂
  | genTensor _ _ _ _ _ args ih =>
    exact genTensor_empty_helper (Q := fun i s ↦ (args i).TeamModels s) ih

end PIDGenFormula

/-! ### Natural Embeddings and Upper Bounds into `PLGenTensorFormula` and `IntFormula` -/

section Embeddings
variable {P : Type u}

/-- Syntactic embedding `PDFormula P → PDGenFormula P` encoding binary `tensor` as
$\otimes_2^1$. -/
def PDFormula.toPDGen : PDFormula P → PDGenFormula P
  | .var p => .var p | .negVar p => .negVar p | .bot => .bot | .top => .top
  | .depAtom ps q => .depAtom ps q
  | .and φ ψ => (PDFormula.toPDGen φ).and (PDFormula.toPDGen ψ)
  | .tensor φ ψ => .genTensor 2 1 (Nat.le_refl 2) (Nat.le_refl 1) (Nat.le_succ 1)
      ![PDFormula.toPDGen φ, PDFormula.toPDGen ψ]

/-- Semantic preservation for `PDFormula.toPDGen` over `PropTeam P`. -/
@[simp] theorem PDFormula.teamModels_toPDGen_iff (t : PropTeam P) (φ : PDFormula P) :
    φ.toPDGen.TeamModels t ↔ φ.TeamModels t := by
  induction φ generalizing t with
  | var _ | negVar _ | bot | top | depAtom _ _ => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ t) (ih₂ t)
  | tensor φ ψ ih₁ ih₂ =>
    change (PDGenFormula.genTensor 2 1 (Nat.le_refl 2) (Nat.le_refl 1) (Nat.le_succ 1)
      ![φ.toPDGen, ψ.toPDGen]).TeamModels t ↔ _
    rw [PDGenFormula.teamModels_genTensor_iff_exists,
      genTensor_two_one_iff_union fun i s ↦ (![φ.toPDGen, ψ.toPDGen] i).TeamModels s,
      PDFormula.teamModels_tensor]
    exact tensor_congr_helper ih₁ ih₂

/-- Syntactic embedding `PDFormula P → PDVFormula P`. -/
def PDFormula.toPDV : PDFormula P → PDVFormula P
  | .var p => .var p | .negVar p => .negVar p | .bot => .bot | .top => .top
  | .depAtom ps q => .depAtom ps q
  | .and φ ψ => (PDFormula.toPDV φ).and (PDFormula.toPDV ψ)
  | .tensor φ ψ => (PDFormula.toPDV φ).tensor (PDFormula.toPDV ψ)

/-- Semantic preservation for `PDFormula.toPDV` over `PropTeam P`. -/
@[simp] theorem PDFormula.teamModels_toPDV_iff (t : PropTeam P) (φ : PDFormula P) :
    φ.toPDV.TeamModels t ↔ φ.TeamModels t := by
  induction φ generalizing t with
  | var _ | negVar _ | bot | top | depAtom _ _ => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ t) (ih₂ t)
  | tensor _ _ ih₁ ih₂ => exact tensor_congr_helper ih₁ ih₂

/-- Syntactic embedding `PDVFormula P → PDVGenFormula P`. -/
def PDVFormula.toPDVGen : PDVFormula P → PDVGenFormula P
  | .var p => .var p | .negVar p => .negVar p | .bot => .bot | .top => .top
  | .depAtom ps q => .depAtom ps q
  | .and φ ψ => (PDVFormula.toPDVGen φ).and (PDVFormula.toPDVGen ψ)
  | .tensor φ ψ => (PDVFormula.toPDVGen φ).tensor (PDVFormula.toPDVGen ψ)
  | .or φ ψ => (PDVFormula.toPDVGen φ).or (PDVFormula.toPDVGen ψ)

/-- Semantic preservation for `PDVFormula.toPDVGen` over `PropTeam P`. -/
@[simp] theorem PDVFormula.teamModels_toPDVGen_iff (t : PropTeam P) (φ : PDVFormula P) :
    φ.toPDVGen.TeamModels t ↔ φ.TeamModels t := by
  induction φ generalizing t with
  | var _ | negVar _ | bot | top | depAtom _ _ => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ t) (ih₂ t)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ t) (ih₂ t)
  | tensor _ _ ih₁ ih₂ => exact tensor_congr_helper ih₁ ih₂

/-- Syntactic embedding `PDGenFormula P → PDVGenFormula P`. -/
def PDGenFormula.toPDVGen : PDGenFormula P → PDVGenFormula P
  | .var p => .var p | .negVar p => .negVar p | .bot => .bot | .top => .top
  | .depAtom ps q => .depAtom ps q
  | .and φ ψ => (PDGenFormula.toPDVGen φ).and (PDGenFormula.toPDVGen ψ)
  | .tensor φ ψ => (PDGenFormula.toPDVGen φ).tensor (PDGenFormula.toPDVGen ψ)
  | .genTensor n k hn hk₁ hk₂ args =>
      .genTensor n k hn hk₁ hk₂ fun i ↦ PDGenFormula.toPDVGen (args i)

/-- Semantic preservation for `PDGenFormula.toPDVGen` over `PropTeam P`. -/
@[simp] theorem PDGenFormula.teamModels_toPDVGen_iff (t : PropTeam P) (φ : PDGenFormula P) :
    φ.toPDVGen.TeamModels t ↔ φ.TeamModels t := by
  induction φ generalizing t with
  | var _ | negVar _ | bot | top | depAtom _ _ => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ t) (ih₂ t)
  | tensor _ _ ih₁ ih₂ => exact tensor_congr_helper ih₁ ih₂
  | genTensor _ _ _ _ _ _ ih =>
    change (∃ ts : Fin _ → PropTeam P, _) ↔ (∃ ts : Fin _ → PropTeam P, _)
    exact exists_congr fun ts ↦ and_congr_right fun _ ↦
      and_congr_left fun _ ↦ forall_congr' fun i ↦ ih i (ts i)

/-- Syntactic translation `PDVGenFormula P → PLGenTensorFormula P` interpreting `depAtom ps q`
via `IntFormula.propDepAtom ps q`. -/
def PDVGenFormula.toPLGenTensor : PDVGenFormula P → PLGenTensorFormula P
  | .var p => .var p | .negVar p => (PLGenTensorFormula.var p).neg
  | .bot => .bot | .top => PLGenTensorFormula.top
  | .depAtom ps q => IntFormula.toPLGenTensor (IntFormula.propDepAtom ps q)
  | .and φ ψ => (PDVGenFormula.toPLGenTensor φ).and (PDVGenFormula.toPLGenTensor ψ)
  | .tensor φ ψ => (PDVGenFormula.toPLGenTensor φ).tensor (PDVGenFormula.toPLGenTensor ψ)
  | .or φ ψ => (PDVGenFormula.toPLGenTensor φ).or (PDVGenFormula.toPLGenTensor ψ)
  | .genTensor n k hn hk₁ hk₂ args =>
      .genTensor n k hn hk₁ hk₂ fun i ↦ PDVGenFormula.toPLGenTensor (args i)

/-- Semantic preservation for `PDVGenFormula.toPLGenTensor` on `teamEpistemicModel P`. -/
@[simp] theorem PDVGenFormula.supports_toPLGenTensor_iff (t : PropTeam P)
    (φ : PDVGenFormula P) :
    φ.toPLGenTensor.Supports (PLTensorFormula.teamEpistemicModel P) t ↔ φ.TeamModels t := by
  induction φ generalizing t with
  | var _ | bot => rfl
  | negVar p =>
    dsimp only [PDVGenFormula.toPLGenTensor]
    rw [PLGenTensorFormula.supports_neg_iff_forall_singleton
      (PLTensorFormula.teamEpistemicModel P) t]
    refine forall₂_congr fun w _ ↦ ⟨fun h ↦ Bool.eq_false_iff.mpr fun hw ↦ h ?_, fun h hs ↦ ?_⟩
    · intro u hu; exact (Set.mem_singleton_iff.mp hu).symm ▸ hw
    · exact Bool.false_ne_true (h.symm.trans (hs w (Set.mem_singleton w)))
  | top =>
    dsimp only [PDVGenFormula.toPLGenTensor]
    rw [PLGenTensorFormula.supports_top (PLTensorFormula.teamEpistemicModel P) t]; rfl
  | depAtom ps q =>
    dsimp only [PDVGenFormula.toPLGenTensor]
    rw [supports_toPLGenTensor_teamEpistemicModel_iff, IntFormula.teamModels_propDepAtom_iff,
      PDVGenFormula.teamModels_depAtom]
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ t) (ih₂ t)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ t) (ih₂ t)
  | tensor φ ψ ih₁ ih₂ =>
    dsimp only [PDVGenFormula.toPLGenTensor]
    rw [PLGenTensorFormula.supports_tensor_iff (PLTensorFormula.teamEpistemicModel P) t,
      PDVGenFormula.teamModels_tensor]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ exists_congr fun v ↦
      and_congr_right fun _ ↦
        ⟨fun ⟨hu, hv, huv⟩ ↦ ⟨huv, (ih₁ u).mp hu, (ih₂ v).mp hv⟩,
          fun ⟨huv, hu, hv⟩ ↦ ⟨(ih₁ u).mpr hu, (ih₂ v).mpr hv, huv⟩⟩
  | genTensor n k hn hk₁ hk₂ args ih =>
    dsimp only [PDVGenFormula.toPLGenTensor]
    rw [PLGenTensorFormula.supports_genTensor (PLTensorFormula.teamEpistemicModel P) t,
      PDVGenFormula.teamModels_genTensor]
    exact exists_congr fun ts ↦ and_congr_right fun _ ↦
      and_congr_left fun _ ↦ forall_congr' fun i ↦ ih i (ts i)

/-- Syntactic embedding `IntFormula P → PIDFormula P`. -/
def IntFormula.toPID : IntFormula P → PIDFormula P
  | .var p => .var p | .bot => .bot
  | .and φ ψ => (IntFormula.toPID φ).and (IntFormula.toPID ψ)
  | .or φ ψ => (IntFormula.toPID φ).or (IntFormula.toPID ψ)
  | .imp φ ψ => (IntFormula.toPID φ).imp (IntFormula.toPID ψ)

/-- Semantic preservation for `IntFormula.toPID` over `PropTeam P`. -/
@[simp] theorem IntFormula.teamModels_toPID_iff (t : PropTeam P) (φ : IntFormula P) :
    (IntFormula.toPID φ).TeamModels t ↔ φ.TeamModels t := by
  induction φ generalizing t with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ t) (ih₂ t)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ t) (ih₂ t)
  | imp _ _ ih₁ ih₂ =>
    change (∀ s ⊆ t, _) ↔ (∀ s ⊆ t, _)
    exact forall₂_congr fun s _ ↦ imp_congr (ih₁ s) (ih₂ s)

/-- Syntactic embedding `PIDFormula P → PIDGenFormula P`. -/
def PIDFormula.toPIDGen : PIDFormula P → PIDGenFormula P
  | .var p => .var p | .bot => .bot | .depAtom ps q => .depAtom ps q
  | .and φ ψ => (PIDFormula.toPIDGen φ).and (PIDFormula.toPIDGen ψ)
  | .or φ ψ => (PIDFormula.toPIDGen φ).or (PIDFormula.toPIDGen ψ)
  | .imp φ ψ => (PIDFormula.toPIDGen φ).imp (PIDFormula.toPIDGen ψ)

/-- Semantic preservation for `PIDFormula.toPIDGen` over `PropTeam P`. -/
@[simp] theorem PIDFormula.teamModels_toPIDGen_iff (t : PropTeam P) (φ : PIDFormula P) :
    φ.toPIDGen.TeamModels t ↔ φ.TeamModels t := by
  induction φ generalizing t with
  | var _ | bot | depAtom _ _ => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ t) (ih₂ t)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ t) (ih₂ t)
  | imp _ _ ih₁ ih₂ =>
    change (∀ s ⊆ t, _) ↔ (∀ s ⊆ t, _)
    exact forall₂_congr fun s _ ↦ imp_congr (ih₁ s) (ih₂ s)

/-- Syntactic translation `PIDGenFormula P → PLGenTensorFormula P` interpreting `depAtom ps q`
via `IntFormula.propDepAtom ps q`. -/
def PIDGenFormula.toPLGenTensor : PIDGenFormula P → PLGenTensorFormula P
  | .var p => .var p | .bot => .bot
  | .depAtom ps q => IntFormula.toPLGenTensor (IntFormula.propDepAtom ps q)
  | .and φ ψ => (PIDGenFormula.toPLGenTensor φ).and (PIDGenFormula.toPLGenTensor ψ)
  | .or φ ψ => (PIDGenFormula.toPLGenTensor φ).or (PIDGenFormula.toPLGenTensor ψ)
  | .imp φ ψ => (PIDGenFormula.toPLGenTensor φ).imp (PIDGenFormula.toPLGenTensor ψ)
  | .genTensor n k hn hk₁ hk₂ args =>
      .genTensor n k hn hk₁ hk₂ fun i ↦ PIDGenFormula.toPLGenTensor (args i)

/-- Semantic preservation for `PIDGenFormula.toPLGenTensor` on `teamEpistemicModel P`. -/
@[simp] theorem PIDGenFormula.supports_toPLGenTensor_iff (t : PropTeam P)
    (φ : PIDGenFormula P) :
    φ.toPLGenTensor.Supports (PLTensorFormula.teamEpistemicModel P) t ↔ φ.TeamModels t := by
  induction φ generalizing t with
  | var _ | bot => rfl
  | depAtom ps q =>
    dsimp only [PIDGenFormula.toPLGenTensor]
    rw [supports_toPLGenTensor_teamEpistemicModel_iff, IntFormula.teamModels_propDepAtom_iff,
      PIDGenFormula.teamModels_depAtom]
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ t) (ih₂ t)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ t) (ih₂ t)
  | imp _ _ ih₁ ih₂ =>
    change (∀ s ⊆ t, _) ↔ (∀ s ⊆ t, _)
    exact forall₂_congr fun s _ ↦ imp_congr (ih₁ s) (ih₂ s)
  | genTensor n k hn hk₁ hk₂ args ih =>
    dsimp only [PIDGenFormula.toPLGenTensor]
    rw [PLGenTensorFormula.supports_genTensor (PLTensorFormula.teamEpistemicModel P) t,
      PIDGenFormula.teamModels_genTensor]
    exact exists_congr fun ts ↦ and_congr_right fun _ ↦
      and_congr_left fun _ ↦ forall_congr' fun i ↦ ih i (ts i)

namespace PLGenTensorFormula

/-- Team semantics of $\mathbf{PL}^{\otimes_n^k}$ on `t : PropTeam P`, defined as support in
`PLTensorFormula.teamEpistemicModel P`. -/
def TeamModels (t : PropTeam P) (α : PLGenTensorFormula P) : Prop :=
  α.Supports (PLTensorFormula.teamEpistemicModel P) t

lemma teamModels_def (t : PropTeam P) (α : PLGenTensorFormula P) :
    α.TeamModels t = α.Supports (PLTensorFormula.teamEpistemicModel P) t := rfl

/-- Translation from $\mathbf{PL}^{\otimes_n^k}$ to `IntFormula P` via the inquisitive normal
form $\bigvee \mathcal{R}(\alpha)$ (`Realizations.lean`). -/
noncomputable def toIntFormula (α : PLGenTensorFormula P) : IntFormula P :=
  IntFormula.listOr α.realizations

lemma toIntFormula_def (α : PLGenTensorFormula P) :
    α.toIntFormula = IntFormula.listOr α.realizations := rfl

/-- Semantic preservation for `PLGenTensorFormula.toIntFormula` over `PropTeam P`. -/
@[simp] theorem teamModels_toIntFormula_iff (t : PropTeam P) (α : PLGenTensorFormula P) :
    α.toIntFormula.TeamModels t ↔ α.TeamModels t :=
  teamModels_listOr_realizations_iff t α

end PLGenTensorFormula
end Embeddings

/-! ### Yang–Väänänen Finite-Team Forbidding Normal Form (`InqL ≤ PD`) -/

section ForbiddingNormalForm
variable {P : Type u}

/-- Finite projection of a propositional team `t : PropTeam P` onto the atoms in `V`. -/
noncomputable def projTeam (V : List P) (t : PropTeam P) :
    Finset ({p : P // p ∈ V} → Bool) :=
  let : DecidableEq {p : P // p ∈ V} := Classical.decEq _
  let : Fintype {p : P // p ∈ V} :=
    ⟨V.attach.toFinset, fun a ↦ List.mem_toFinset.mpr (List.mem_attach V a)⟩
  let : DecidablePred (fun σ : {p : P // p ∈ V} → Bool ↦
      ∃ w ∈ t, ∀ a : {p : P // p ∈ V}, w a.1 = σ a) := Classical.decPred _
  Finset.univ.filter fun σ ↦ ∃ w ∈ t, ∀ a : {p : P // p ∈ V}, w a.1 = σ a

@[simp] theorem mem_projTeam_iff {V : List P} {t : PropTeam P} {σ : {p : P // p ∈ V} → Bool} :
    σ ∈ projTeam V t ↔ ∃ w ∈ t, ∀ a : {p : P // p ∈ V}, w a.1 = σ a := by
  classical
  simp [projTeam]

/-- Extend a restricted valuation `σ : {p : P // p ∈ V} → Bool` to `PropAssignment P`. -/
noncomputable def embedAssign (V : List P) (σ : {p : P // p ∈ V} → Bool) :
    PropAssignment P :=
  let : DecidablePred (· ∈ V) := Classical.decPred _
  fun p ↦ if hp : p ∈ V then σ ⟨p, hp⟩ else false

@[simp] theorem embedAssign_apply_mem {V : List P} (σ : {p : P // p ∈ V} → Bool) {p : P}
    (hp : p ∈ V) : embedAssign V σ p = σ ⟨p, hp⟩ := by
  classical
  dsimp only [embedAssign]; split_ifs; rfl

/-- Canonical `PropTeam P` represented by a finite set of restricted valuations `S`. -/
noncomputable def teamOfFinset (V : List P) (S : Finset ({p : P // p ∈ V} → Bool)) :
    PropTeam P :=
  embedAssign V '' (S : Set ({p : P // p ∈ V} → Bool))

@[simp] theorem teamOfFinset_empty (V : List P) :
    teamOfFinset V (∅ : Finset ({p : P // p ∈ V} → Bool)) = ∅ := by
  simp [teamOfFinset]

/-- Projecting `teamOfFinset V S` back onto `V` recovers `S`. -/
theorem projTeam_teamOfFinset (V : List P) (S : Finset ({p : P // p ∈ V} → Bool)) :
    projTeam V (teamOfFinset V S) = S := by
  ext σ
  simp only [mem_projTeam_iff, teamOfFinset, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨_, ⟨τ, hτ, rfl⟩, h⟩
    have hEq : τ = σ := funext fun a ↦ (embedAssign_apply_mem τ a.2).symm.trans (h a)
    exact hEq ▸ hτ
  · intro hσ
    exact ⟨embedAssign V σ, ⟨σ, hσ, rfl⟩, fun a ↦ embedAssign_apply_mem σ a.2⟩

/-- Invariance of `IntFormula.TeamModels` between teams having identical `V`-projections. -/
theorem intFormula_teamModels_iff_of_agree {φ : IntFormula P} {V : List P}
    (hV : φ.varSet ⊆ {p | p ∈ V}) {t₁ t₂ : PropTeam P}
    (h₁₂ : ∀ w ∈ t₁, ∃ u ∈ t₂, ∀ p ∈ V, w p = u p)
    (h₂₁ : ∀ u ∈ t₂, ∃ w ∈ t₁, ∀ p ∈ V, u p = w p) :
    φ.TeamModels t₁ ↔ φ.TeamModels t₂ := by
  induction φ generalizing t₁ t₂ with
  | var p =>
    have hp : p ∈ V := hV (Set.mem_singleton p)
    refine ⟨fun h u hu ↦ ?_, fun h w hw ↦ ?_⟩
    · obtain ⟨w, hw, hwEq⟩ := h₂₁ u hu; exact (hwEq p hp).trans (h w hw)
    · obtain ⟨u, hu, huEq⟩ := h₁₂ w hw; exact (huEq p hp).trans (h u hu)
  | bot =>
    simp only [IntFormula.teamModels_bot, Set.eq_empty_iff_forall_notMem]
    exact ⟨fun h u hu ↦ let ⟨w, hw, _⟩ := h₂₁ u hu; h w hw,
      fun h w hw ↦ let ⟨u, hu, _⟩ := h₁₂ w hw; h u hu⟩
  | and _ _ ih₁ ih₂ =>
    rw [IntFormula.varSet_and, Set.union_subset_iff] at hV
    exact and_congr (ih₁ hV.1 h₁₂ h₂₁) (ih₂ hV.2 h₁₂ h₂₁)
  | or _ _ ih₁ ih₂ =>
    rw [IntFormula.varSet_or, Set.union_subset_iff] at hV
    exact or_congr (ih₁ hV.1 h₁₂ h₂₁) (ih₂ hV.2 h₁₂ h₂₁)
  | imp ψ χ ih₁ ih₂ =>
    rw [IntFormula.varSet_imp, Set.union_subset_iff] at hV
    rw [IntFormula.teamModels_imp, IntFormula.teamModels_imp]
    refine ⟨fun h s₂ hs₂ hψ₂ ↦ ?_, fun h s₁ hs₁ hψ₁ ↦ ?_⟩
    · let s₁ : PropTeam P := {w ∈ t₁ | ∃ u ∈ s₂, ∀ p ∈ V, w p = u p}
      have hs₁₂ : ∀ w ∈ s₁, ∃ u ∈ s₂, ∀ p ∈ V, w p = u p := fun _ hw ↦ hw.2
      have hs₂₁ : ∀ u ∈ s₂, ∃ w ∈ s₁, ∀ p ∈ V, u p = w p := fun u hu ↦ by
        obtain ⟨w, hw, hwEq⟩ := h₂₁ u (hs₂ hu)
        exact ⟨w, ⟨hw, u, hu, fun p hp ↦ (hwEq p hp).symm⟩, hwEq⟩
      exact (ih₂ hV.2 hs₁₂ hs₂₁).mp
        (h s₁ (fun _ hw ↦ hw.1) ((ih₁ hV.1 hs₁₂ hs₂₁).mpr hψ₂))
    · let s₂ : PropTeam P := {u ∈ t₂ | ∃ w ∈ s₁, ∀ p ∈ V, u p = w p}
      have hs₁₂ : ∀ w ∈ s₁, ∃ u ∈ s₂, ∀ p ∈ V, w p = u p := fun w hw ↦ by
        obtain ⟨u, hu, huEq⟩ := h₁₂ w (hs₁ hw)
        exact ⟨u, ⟨hu, w, hw, fun p hp ↦ (huEq p hp).symm⟩, huEq⟩
      have hs₂₁ : ∀ u ∈ s₂, ∃ w ∈ s₁, ∀ p ∈ V, u p = w p := fun _ hw ↦ hw.2
      exact (ih₂ hV.2 hs₁₂ hs₂₁).mpr
        (h s₂ (fun _ hw ↦ hw.1) ((ih₁ hV.1 hs₁₂ hs₂₁).mp hψ₁))

/-- Support of `φ : IntFormula P` on any team `t` depends only on `projTeam φ.varList t`. -/
theorem intFormula_teamModels_iff_projTeam (φ : IntFormula P) (t : PropTeam P) :
    φ.TeamModels t ↔ φ.TeamModels (teamOfFinset φ.varList (projTeam φ.varList t)) := by
  refine intFormula_teamModels_iff_of_agree (fun _ hp ↦ IntFormula.mem_varList_iff.mpr hp)
    (fun w hw ↦ ?_) (fun u hu ↦ ?_)
  · let σ : {p : P // p ∈ φ.varList} → Bool := fun a ↦ w a.1
    refine ⟨embedAssign φ.varList σ, ⟨σ, ?_, rfl⟩, fun p hp ↦ ?_⟩
    · exact mem_projTeam_iff.mpr ⟨w, hw, fun _ ↦ rfl⟩
    · exact (embedAssign_apply_mem σ hp).symm
  · rcases hu with ⟨σ, hσ, rfl⟩
    obtain ⟨w, hw, hwEq⟩ := mem_projTeam_iff.mp (Finset.mem_coe.mp hσ)
    exact ⟨w, hw, fun p hp ↦ (embedAssign_apply_mem σ hp).trans (hwEq ⟨p, hp⟩).symm⟩

/-- Finite conjunction over a list of `PDFormula P` formulas. -/
def pdListAnd : List (PDFormula P) → PDFormula P
  | [] => .top | φ :: fs => φ.and (pdListAnd fs)

@[simp] lemma pdListAnd_nil : (pdListAnd ([] : List (PDFormula P))) = .top := rfl
@[simp] lemma pdListAnd_cons (φ : PDFormula P) (fs : List (PDFormula P)) :
    pdListAnd (φ :: fs) = φ.and (pdListAnd fs) := rfl

lemma teamModels_pdListAnd_iff (t : PropTeam P) (l : List (PDFormula P)) :
    (pdListAnd l).TeamModels t ↔ ∀ φ ∈ l, φ.TeamModels t := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- Auxiliary tensor disjunction disallowing valuation `σ` across a list of atoms in `V`. -/
def avoidList {V : List P} (σ : {p : P // p ∈ V} → Bool) :
    List {p : P // p ∈ V} → PDFormula P
  | [] => .bot
  | a :: l => (if σ a then PDFormula.negVar a.1 else PDFormula.var a.1).tensor (avoidList σ l)

private lemma teamModels_avoidList_iff {V : List P} (σ : {p : P // p ∈ V} → Bool)
    (l : List {p : P // p ∈ V}) (t : PropTeam P) :
    (avoidList σ l).TeamModels t ↔ ∀ w ∈ t, ∃ a ∈ l, w a.1 ≠ σ a := by
  induction l generalizing t with
  | nil => simp [avoidList, Set.eq_empty_iff_forall_notMem]
  | cons a l ih =>
    have hlit : ∀ u : PropTeam P,
        (if σ a then PDFormula.negVar a.1 else PDFormula.var a.1).TeamModels u ↔
          ∀ w ∈ u, w a.1 ≠ σ a := fun u ↦ by cases hσ : σ a <;> simp
    rw [avoidList, PDFormula.teamModels_tensor]
    constructor
    · rintro ⟨u, hut, v, hvt, huv, hu, hv⟩ w hw
      rcases (huv.symm ▸ hw : w ∈ u ∪ v) with hwu | hwv
      · exact ⟨a, List.mem_cons_self, (hlit u).mp hu w hwu⟩
      · obtain ⟨b, hb, hwb⟩ := (ih v).mp hv w hwv; exact ⟨b, List.mem_cons_of_mem a hb, hwb⟩
    · intro h
      refine ⟨{w ∈ t | w a.1 ≠ σ a}, fun _ hw ↦ hw.1,
        {w ∈ t | ∃ b ∈ l, w b.1 ≠ σ b}, fun _ hw ↦ hw.1,
        Set.Subset.antisymm (Set.union_subset (fun _ hw ↦ hw.1) (fun _ hw ↦ hw.1))
          fun w hw ↦ ?_,
        (hlit _).mpr fun _ hw ↦ hw.2, (ih _).mpr fun _ hw ↦ hw.2⟩
      obtain ⟨b, hb, hwb⟩ := h w hw
      rcases List.mem_cons.mp hb with rfl | hbl
      · exact Or.inl ⟨hw, hwb⟩
      · exact Or.inr ⟨hw, b, hbl, hwb⟩

/-- $\mathbf{PD}$-formula characterizing teams in which the assignment `σ` does not occur
on `V`. -/
def avoidChar (V : List P) (σ : {p : P // p ∈ V} → Bool) : PDFormula P :=
  avoidList σ V.attach

/-- Semantic characterization of `avoidChar V σ`. -/
theorem teamModels_avoidChar_iff (V : List P) (σ : {p : P // p ∈ V} → Bool) (t : PropTeam P) :
    (avoidChar V σ).TeamModels t ↔ ∀ w ∈ t, ∃ a : {p : P // p ∈ V}, w a.1 ≠ σ a := by
  rw [avoidChar, teamModels_avoidList_iff]; simp [List.mem_attach]

/-- Projection characterization of `avoidChar V σ`: holds on `t` iff `σ ∉ projTeam V t`. -/
theorem teamModels_avoidChar_iff_notMem_projTeam (V : List P) (σ : {p : P // p ∈ V} → Bool)
    (t : PropTeam P) : (avoidChar V σ).TeamModels t ↔ σ ∉ projTeam V t := by
  rw [teamModels_avoidChar_iff, mem_projTeam_iff]; push Not; rfl

/-- $\mathbf{PD}$-formula asserting that no valuation in `X` occurs in `projTeam V t`. -/
noncomputable def avoidAll (V : List P) (X : Finset ({p : P // p ∈ V} → Bool)) : PDFormula P :=
  pdListAnd (X.toList.map (avoidChar V))

/-- Semantic characterization of `avoidAll V X`. -/
theorem teamModels_avoidAll_iff (V : List P) (X : Finset ({p : P // p ∈ V} → Bool))
    (t : PropTeam P) : (avoidAll V X).TeamModels t ↔ ∀ σ ∈ X, σ ∉ projTeam V t := by
  rw [avoidAll, teamModels_pdListAnd_iff]
  simp only [List.mem_map, Finset.mem_toList, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun σ _ ↦ teamModels_avoidChar_iff_notMem_projTeam V σ t

/-- $\mathbf{PD}$-formula asserting that every atom in `V` is constant across the team. -/
def constAll : List P → PDFormula P
  | [] => .top | p :: ps => (PDFormula.depAtom [] p).and (constAll ps)

/-- Semantic characterization of `constAll V`. -/
theorem teamModels_constAll_iff (V : List P) (t : PropTeam P) :
    (constAll V).TeamModels t ↔ ∀ p ∈ V, ∀ w₁ ∈ t, ∀ w₂ ∈ t, w₁ p = w₂ p := by
  induction V with
  | nil => simp [constAll]
  | cons p ps ih =>
    simp only [constAll, PDFormula.teamModels_and, PDFormula.teamModels_depAtom, ih,
      List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun w₁ hw₁ w₂ hw₂ ↦ h₁ w₁ hw₁ w₂ hw₂ (fun _ h ↦ by cases h), h₂⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨fun w₁ hw₁ w₂ hw₂ _ ↦ h₁ w₁ hw₁ w₂ hw₂, h₂⟩⟩

/-- Every team modeling `constAll V` has at most one `V`-projection. -/
theorem card_projTeam_le_one_of_constAll {V : List P} {u : PropTeam P}
    (hu : (constAll V).TeamModels u) : (projTeam V u).card ≤ 1 := by
  rw [teamModels_constAll_iff] at hu
  refine Finset.card_le_one.mpr fun σ₁ h₁ σ₂ h₂ ↦ funext fun a ↦ ?_
  obtain ⟨w₁, hw₁, hσ₁⟩ := mem_projTeam_iff.mp h₁
  obtain ⟨w₂, hw₂, hσ₂⟩ := mem_projTeam_iff.mp h₂
  exact (hσ₁ a).symm.trans ((hu a.1 a.2 w₁ hw₁ w₂ hw₂).trans (hσ₂ a))

/-- Right-tensoring `base` with `k` copies of `copy` in $\mathbf{PD}$. -/
def tensorWithCopies (base copy : PDFormula P) : ℕ → PDFormula P
  | 0 => base | k + 1 => (tensorWithCopies base copy k).tensor copy

private lemma projTeam_union {V : List P} [DecidableEq ({p : P // p ∈ V} → Bool)]
    (u v : PropTeam P) : projTeam V (u ∪ v) = projTeam V u ∪ projTeam V v := by
  ext σ
  simp only [mem_projTeam_iff, Finset.mem_union, Set.mem_union]
  exact ⟨fun ⟨w, hw, hσ⟩ ↦ hw.elim (fun hwu ↦ Or.inl ⟨w, hwu, hσ⟩)
      (fun hwv ↦ Or.inr ⟨w, hwv, hσ⟩),
    fun h ↦ h.elim (fun ⟨w, hwu, hσ⟩ ↦ ⟨w, Or.inl hwu, hσ⟩)
      (fun ⟨w, hwv, hσ⟩ ↦ ⟨w, Or.inr hwv, hσ⟩)⟩

private lemma teamModels_tensorWithCopies_iff (V : List P)
    [DecidableEq ({p : P // p ∈ V} → Bool)]
    (X : Finset ({p : P // p ∈ V} → Bool)) (k : ℕ) (t : PropTeam P) :
    (tensorWithCopies (avoidAll V X) (constAll V) k).TeamModels t ↔
      (projTeam V t ∩ X).card ≤ k := by
  induction k generalizing t with
  | zero =>
    rw [tensorWithCopies, teamModels_avoidAll_iff, Nat.le_zero, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    exact ⟨fun h σ hmem ↦ let ⟨ht, hx⟩ := Finset.mem_inter.mp hmem; h σ hx ht,
      fun h σ hx ht ↦ h σ (Finset.mem_inter.mpr ⟨ht, hx⟩)⟩
  | succ k ih =>
    rw [tensorWithCopies, PDFormula.teamModels_tensor]
    constructor
    · rintro ⟨u, _, v, _, rfl, hu, hv⟩
      have hku : (projTeam V u ∩ X).card ≤ k := (ih u).mp hu
      have hkv : (projTeam V v ∩ X).card ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (card_projTeam_le_one_of_constAll hv)
      rw [projTeam_union, Finset.union_inter_distrib_right]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hku hkv)
    · intro hcard
      rcases (projTeam V t ∩ X).eq_empty_or_nonempty with hempty | ⟨σ, hσ⟩
      · refine ⟨t, Set.Subset.rfl, ∅, Set.empty_subset t, Set.union_empty t,
          (ih t).mpr (by rw [hempty, Finset.card_empty]; exact Nat.zero_le k),
          PDFormula.TeamModels.empty (constAll V)⟩
      · let v : PropTeam P := {w ∈ t | ∀ a : {p : P // p ∈ V}, w a.1 = σ a}
        let u : PropTeam P := {w ∈ t | ¬ ∀ a : {p : P // p ∈ V}, w a.1 = σ a}
        have huv : u ∪ v = t := Set.Subset.antisymm
          (Set.union_subset (fun _ hw ↦ hw.1) (fun _ hw ↦ hw.1)) fun w hw ↦
            by_cases (fun h ↦ Or.inr ⟨hw, h⟩) (fun h ↦ Or.inl ⟨hw, h⟩)
        have hv : (constAll V).TeamModels v := (teamModels_constAll_iff V v).mpr
          fun p hp w₁ hw₁ w₂ hw₂ ↦ (hw₁.2 ⟨p, hp⟩).trans (hw₂.2 ⟨p, hp⟩).symm
        have hsub : projTeam V u ∩ X ⊆ (projTeam V t ∩ X).erase σ := by
          intro τ hτ
          rcases Finset.mem_inter.mp hτ with ⟨hτu, hτX⟩
          obtain ⟨w, hwu, hwτ⟩ := mem_projTeam_iff.mp hτu
          refine Finset.mem_erase.mpr ⟨fun heq ↦ hwu.2 fun a ↦ ?_,
            Finset.mem_inter.mpr ⟨mem_projTeam_iff.mpr ⟨w, hwu.1, hwτ⟩, hτX⟩⟩
          exact (hwτ a).trans (congrFun heq a)
        have hku : (projTeam V u ∩ X).card ≤ k := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hσ] at h1; omega
        exact ⟨u, fun _ hw ↦ hw.1, v, fun _ hw ↦ hw.1, huv, (ih u).mpr hku, hv⟩

/-- Yang–Väänänen forbidding formula for a nonempty set `X` of `V`-assignments: holds on `t`
iff `X` is not contained in `projTeam V t`. -/
noncomputable def forbid (V : List P) (X : Finset ({p : P // p ∈ V} → Bool)) : PDFormula P :=
  tensorWithCopies (avoidAll V X) (constAll V) (X.card - 1)

/-- Fundamental lemma for `forbid V X`: when `X` is nonempty, `t ⊨ forbid V X` iff `X` is not
a subset of `projTeam V t`. -/
theorem teamModels_forbid_iff (V : List P) {X : Finset ({p : P // p ∈ V} → Bool)}
    (hX : X.Nonempty) (t : PropTeam P) :
    (forbid V X).TeamModels t ↔ ¬ ((X : Set ({p : P // p ∈ V} → Bool)) ⊆ projTeam V t) := by
  classical
  rw [forbid, teamModels_tensorWithCopies_iff]
  have hpos : 0 < X.card := hX.card_pos
  have hcard : (projTeam V t ∩ X).card ≤ X.card - 1 ↔ (projTeam V t ∩ X).card < X.card := by
    omega
  rw [hcard]
  constructor
  · intro hlt hsub
    have heq : projTeam V t ∩ X = X := Finset.inter_eq_right.mpr (Finset.coe_subset.mp hsub)
    rw [heq] at hlt; exact (Nat.lt_irrefl _ hlt).elim
  · intro hnot
    obtain ⟨σ, hσX, hσt⟩ := Finset.not_subset.mp (fun h ↦ hnot (Finset.coe_subset.mpr h))
    have hssub : projTeam V t ∩ X ⊂ X := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_right, fun heq ↦ hσt ((Finset.mem_inter.mp (heq ▸ hσX)).1)⟩
    exact Finset.card_lt_card hssub

/-- Yang–Väänänen forbidding normal form translating `φ : IntFormula P` into an
equivalent `PDFormula P` formula. -/
noncomputable def intToPD (φ : IntFormula P) : PDFormula P :=
  let V := φ.varList
  let : DecidableEq {p : P // p ∈ V} := Classical.decEq _
  let : Fintype {p : P // p ∈ V} :=
    ⟨V.attach.toFinset, fun a ↦ List.mem_toFinset.mpr (List.mem_attach V a)⟩
  let : DecidableEq ({p : P // p ∈ V} → Bool) := Classical.decEq _
  let : DecidablePred (fun X : Finset ({p : P // p ∈ V} → Bool) ↦
      X.Nonempty ∧ ¬ φ.TeamModels (teamOfFinset V X)) := Classical.decPred _
  let badTeams : Finset (Finset ({p : P // p ∈ V} → Bool)) :=
    Finset.univ.filter fun X ↦ X.Nonempty ∧ ¬ φ.TeamModels (teamOfFinset V X)
  pdListAnd (badTeams.toList.map (forbid V))

/-- Exact semantic preservation for `intToPD` over `PropTeam P`. -/
theorem teamModels_intToPD_iff (φ : IntFormula P) (t : PropTeam P) :
    (intToPD φ).TeamModels t ↔ φ.TeamModels t := by
  classical
  let V := φ.varList
  rw [intFormula_teamModels_iff_projTeam φ t]
  dsimp only [intToPD]; rw [teamModels_pdListAnd_iff]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
    forall_exists_index, and_imp]
  constructor
  · intro h
    rcases (projTeam V t).eq_empty_or_nonempty with hempty | hne
    · rw [hempty, teamOfFinset_empty]; exact IntFormula.TeamModels.empty φ
    · by_contra hnot
      exact (teamModels_forbid_iff V hne t).mp
        (h (forbid V (projTeam V t)) (projTeam V t) hne hnot rfl) Set.Subset.rfl
  · intro h _ X hXne hXnot rfl
    rw [teamModels_forbid_iff V hXne t]
    exact fun hsub ↦ hXnot (h.anti (Set.image_mono hsub))

end ForbiddingNormalForm

/-! ### Equal Expressivity Across $\mathbf{PD}$, $\mathbf{PDV}$, $\mathbf{PID}$, $\mathbf{InqL}$
and Their $\otimes_n^k$ Extensions -/

section EqualExpressivity
variable {P : Type u}

/-- Expressive-power preorder `sat₁ ≤ₜ sat₂` over propositional teams `PropTeam P`: every
formula under `sat₁` is team-equivalent to some formula under `sat₂`. -/
def ExpressivelyLeOnTeams {F₁ : Type v} {F₂ : Type w} (sat₁ : PropTeam P → F₁ → Prop)
    (sat₂ : PropTeam P → F₂ → Prop) : Prop :=
  ∀ φ : F₁, ∃ ψ : F₂, ∀ t : PropTeam P, sat₁ t φ ↔ sat₂ t ψ

/-- Equal expressive power `sat₁ ≡ₜ sat₂` over propositional teams `PropTeam P`. -/
def EquallyExpressiveOnTeams {F₁ : Type v} {F₂ : Type w} (sat₁ : PropTeam P → F₁ → Prop)
    (sat₂ : PropTeam P → F₂ → Prop) : Prop :=
  ExpressivelyLeOnTeams sat₁ sat₂ ∧ ExpressivelyLeOnTeams sat₂ sat₁

/-- Reflexivity of `ExpressivelyLeOnTeams`. -/
theorem ExpressivelyLeOnTeams.refl {F : Type v} (sat : PropTeam P → F → Prop) :
    ExpressivelyLeOnTeams sat sat := fun φ ↦ ⟨φ, fun _ ↦ Iff.rfl⟩

/-- Transitivity of `ExpressivelyLeOnTeams`. -/
theorem ExpressivelyLeOnTeams.trans {F₁ : Type v} {F₂ : Type w} {F₃ : Type*}
    {sat₁ : PropTeam P → F₁ → Prop} {sat₂ : PropTeam P → F₂ → Prop}
    {sat₃ : PropTeam P → F₃ → Prop}
    (h₁₂ : ExpressivelyLeOnTeams sat₁ sat₂) (h₂₃ : ExpressivelyLeOnTeams sat₂ sat₃) :
    ExpressivelyLeOnTeams sat₁ sat₃ := fun φ ↦ by
  obtain ⟨ψ, hψ⟩ := h₁₂ φ; obtain ⟨χ, hχ⟩ := h₂₃ ψ; exact ⟨χ, fun t ↦ (hψ t).trans (hχ t)⟩

/-- Reflexivity of `EquallyExpressiveOnTeams`. -/
theorem EquallyExpressiveOnTeams.refl {F : Type v} (sat : PropTeam P → F → Prop) :
    EquallyExpressiveOnTeams sat sat :=
  ⟨ExpressivelyLeOnTeams.refl sat, ExpressivelyLeOnTeams.refl sat⟩

/-- Symmetry of `EquallyExpressiveOnTeams`. -/
theorem EquallyExpressiveOnTeams.symm {F₁ : Type v} {F₂ : Type w}
    {sat₁ : PropTeam P → F₁ → Prop} {sat₂ : PropTeam P → F₂ → Prop}
    (h : EquallyExpressiveOnTeams sat₁ sat₂) : EquallyExpressiveOnTeams sat₂ sat₁ :=
  ⟨h.2, h.1⟩

/-- Transitivity of `EquallyExpressiveOnTeams`. -/
theorem EquallyExpressiveOnTeams.trans {F₁ : Type v} {F₂ : Type w} {F₃ : Type*}
    {sat₁ : PropTeam P → F₁ → Prop} {sat₂ : PropTeam P → F₂ → Prop}
    {sat₃ : PropTeam P → F₃ → Prop}
    (h₁₂ : EquallyExpressiveOnTeams sat₁ sat₂) (h₂₃ : EquallyExpressiveOnTeams sat₂ sat₃) :
    EquallyExpressiveOnTeams sat₁ sat₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- $\mathbf{PD} \le \mathbf{PD}^{\otimes_n^k}$ on `PropTeam P`. -/
theorem pd_expressivelyLe_pdGen :
    ExpressivelyLeOnTeams (PDFormula.TeamModels (P := P)) (PDGenFormula.TeamModels (P := P)) :=
  fun φ ↦ ⟨φ.toPDGen, fun t ↦ (PDFormula.teamModels_toPDGen_iff t φ).symm⟩

/-- $\mathbf{PD} \le \mathbf{PDV}$ on `PropTeam P`. -/
theorem pd_expressivelyLe_pdv :
    ExpressivelyLeOnTeams (PDFormula.TeamModels (P := P)) (PDVFormula.TeamModels (P := P)) :=
  fun φ ↦ ⟨φ.toPDV, fun t ↦ (PDFormula.teamModels_toPDV_iff t φ).symm⟩

/-- $\mathbf{PDV} \le \mathbf{PDV}^{\otimes_n^k}$ on `PropTeam P`. -/
theorem pdv_expressivelyLe_pdvGen :
    ExpressivelyLeOnTeams (PDVFormula.TeamModels (P := P)) (PDVGenFormula.TeamModels (P := P)) :=
  fun φ ↦ ⟨φ.toPDVGen, fun t ↦ (PDVFormula.teamModels_toPDVGen_iff t φ).symm⟩

/-- $\mathbf{PD}^{\otimes_n^k} \le \mathbf{PDV}^{\otimes_n^k}$ on `PropTeam P`. -/
theorem pdGen_expressivelyLe_pdvGen :
    ExpressivelyLeOnTeams (PDGenFormula.TeamModels (P := P))
      (PDVGenFormula.TeamModels (P := P)) :=
  fun φ ↦ ⟨φ.toPDVGen, fun t ↦ (PDGenFormula.teamModels_toPDVGen_iff t φ).symm⟩

/-- $\mathbf{PDV}^{\otimes_n^k} \le \mathbf{InqL}^{\otimes_n^k}$ on `PropTeam P`. -/
theorem pdvGen_expressivelyLe_inqLGen :
    ExpressivelyLeOnTeams (PDVGenFormula.TeamModels (P := P))
      (PLGenTensorFormula.TeamModels (P := P)) :=
  fun φ ↦ ⟨φ.toPLGenTensor, fun t ↦ (PDVGenFormula.supports_toPLGenTensor_iff t φ).symm⟩

/-- $\mathbf{InqL} \le \mathbf{PID}$ on `PropTeam P`. -/
theorem inqL_expressivelyLe_pid :
    ExpressivelyLeOnTeams (IntFormula.TeamModels (P := P)) (PIDFormula.TeamModels (P := P)) :=
  fun φ ↦ ⟨IntFormula.toPID φ, fun t ↦ (IntFormula.teamModels_toPID_iff t φ).symm⟩

/-- $\mathbf{PID} \le \mathbf{PID}^{\otimes_n^k}$ on `PropTeam P`. -/
theorem pid_expressivelyLe_pidGen :
    ExpressivelyLeOnTeams (PIDFormula.TeamModels (P := P)) (PIDGenFormula.TeamModels (P := P)) :=
  fun φ ↦ ⟨φ.toPIDGen, fun t ↦ (PIDFormula.teamModels_toPIDGen_iff t φ).symm⟩

/-- $\mathbf{PID}^{\otimes_n^k} \le \mathbf{InqL}^{\otimes_n^k}$ on `PropTeam P`. -/
theorem pidGen_expressivelyLe_inqLGen :
    ExpressivelyLeOnTeams (PIDGenFormula.TeamModels (P := P))
      (PLGenTensorFormula.TeamModels (P := P)) :=
  fun φ ↦ ⟨φ.toPLGenTensor, fun t ↦ (PIDGenFormula.supports_toPLGenTensor_iff t φ).symm⟩

/-- $\mathbf{InqL} \le \mathbf{InqL}^{\otimes_n^k}$ on `PropTeam P`. -/
theorem inqL_expressivelyLe_inqLGen :
    ExpressivelyLeOnTeams (IntFormula.TeamModels (P := P))
      (PLGenTensorFormula.TeamModels (P := P)) :=
  fun φ ↦ ⟨IntFormula.toPLGenTensor φ, fun t ↦
    (supports_toPLGenTensor_teamEpistemicModel_iff t φ).symm⟩

/-- $\mathbf{InqL}^{\otimes_n^k} \le \mathbf{InqL}$ on `PropTeam P`. -/
theorem inqLGen_expressivelyLe_inqL :
    ExpressivelyLeOnTeams (PLGenTensorFormula.TeamModels (P := P))
      (IntFormula.TeamModels (P := P)) :=
  fun α ↦ ⟨α.toIntFormula, fun t ↦ (PLGenTensorFormula.teamModels_toIntFormula_iff t α).symm⟩

/-- $\mathbf{InqL} \le \mathbf{PD}$ on `PropTeam P` via `intToPD`. -/
theorem inqL_expressivelyLe_pd :
    ExpressivelyLeOnTeams (IntFormula.TeamModels (P := P)) (PDFormula.TeamModels (P := P)) :=
  fun φ ↦ ⟨intToPD φ, fun t ↦ (teamModels_intToPD_iff φ t).symm⟩

/-- $\mathbf{PD} \equiv \mathbf{PD}^{\otimes_n^k}$: adding general tensors to $\mathbf{PD}$
does not increase expressive power over propositional teams. -/
theorem pd_equally_expressive_pdGen :
    EquallyExpressiveOnTeams (PDFormula.TeamModels (P := P))
      (PDGenFormula.TeamModels (P := P)) :=
  ⟨pd_expressivelyLe_pdGen, pdGen_expressivelyLe_pdvGen.trans
    (pdvGen_expressivelyLe_inqLGen.trans
      (inqLGen_expressivelyLe_inqL.trans inqL_expressivelyLe_pd))⟩

/-- $\mathbf{PDV} \equiv \mathbf{PDV}^{\otimes_n^k}$: adding general tensors to $\mathbf{PDV}$
does not increase expressive power over propositional teams. -/
theorem pdv_equally_expressive_pdvGen :
    EquallyExpressiveOnTeams (PDVFormula.TeamModels (P := P))
      (PDVGenFormula.TeamModels (P := P)) :=
  ⟨pdv_expressivelyLe_pdvGen, pdvGen_expressivelyLe_inqLGen.trans
    (inqLGen_expressivelyLe_inqL.trans (inqL_expressivelyLe_pd.trans pd_expressivelyLe_pdv))⟩

/-- $\mathbf{PID} \equiv \mathbf{PID}^{\otimes_n^k}$: adding general tensors to $\mathbf{PID}$
does not increase expressive power over propositional teams. -/
theorem pid_equally_expressive_pidGen :
    EquallyExpressiveOnTeams (PIDFormula.TeamModels (P := P))
      (PIDGenFormula.TeamModels (P := P)) :=
  ⟨pid_expressivelyLe_pidGen,
    pidGen_expressivelyLe_inqLGen.trans (inqLGen_expressivelyLe_inqL.trans inqL_expressivelyLe_pid)⟩

/-- $\mathbf{InqL} \equiv \mathbf{InqL}^{\otimes_n^k}$ over propositional teams `PropTeam P`. -/
theorem inqL_equally_expressive_inqLGen :
    EquallyExpressiveOnTeams (IntFormula.TeamModels (P := P))
      (PLGenTensorFormula.TeamModels (P := P)) :=
  ⟨inqL_expressivelyLe_inqLGen, inqLGen_expressivelyLe_inqL⟩

/-- Yang–Väänänen (2016) equal expressivity across the base logics $\mathbf{PD}$,
$\mathbf{PDV}$, $\mathbf{PID}$, and $\mathbf{InqL}$. -/
theorem pd_pdv_pid_inqL_equally_expressive :
    EquallyExpressiveOnTeams (PDFormula.TeamModels (P := P)) (PDVFormula.TeamModels (P := P)) ∧
    EquallyExpressiveOnTeams (PDVFormula.TeamModels (P := P)) (PIDFormula.TeamModels (P := P)) ∧
    EquallyExpressiveOnTeams (PIDFormula.TeamModels (P := P)) (IntFormula.TeamModels (P := P)) ∧
    EquallyExpressiveOnTeams (PDFormula.TeamModels (P := P)) (IntFormula.TeamModels (P := P)) := by
  have hpd_inqL : EquallyExpressiveOnTeams (PDFormula.TeamModels (P := P))
      (IntFormula.TeamModels (P := P)) :=
    ⟨pd_expressivelyLe_pdv.trans (pdv_expressivelyLe_pdvGen.trans
        (pdvGen_expressivelyLe_inqLGen.trans inqLGen_expressivelyLe_inqL)),
      inqL_expressivelyLe_pd⟩
  have hpdv_inqL : EquallyExpressiveOnTeams (PDVFormula.TeamModels (P := P))
      (IntFormula.TeamModels (P := P)) :=
    ⟨pdv_expressivelyLe_pdvGen.trans
        (pdvGen_expressivelyLe_inqLGen.trans inqLGen_expressivelyLe_inqL),
      inqL_expressivelyLe_pd.trans pd_expressivelyLe_pdv⟩
  have hpid_inqL : EquallyExpressiveOnTeams (PIDFormula.TeamModels (P := P))
      (IntFormula.TeamModels (P := P)) :=
    ⟨pid_expressivelyLe_pidGen.trans
        (pidGen_expressivelyLe_inqLGen.trans inqLGen_expressivelyLe_inqL),
      inqL_expressivelyLe_pid⟩
  exact ⟨hpd_inqL.trans hpdv_inqL.symm, hpdv_inqL.trans hpid_inqL.symm, hpid_inqL, hpd_inqL⟩

/-- **Corollary (Section 5.2, `arxivtensor.tex` lines 1482–1485)**: adding general tensors
$\otimes_n^k$ to $\mathbf{PD}$, $\mathbf{PDV}$, $\mathbf{PID}$, or $\mathbf{InqL}$ does not
increase their expressive power over propositional teams `PropTeam P`. -/
theorem adding_general_tensor_expressivity :
    EquallyExpressiveOnTeams (PDFormula.TeamModels (P := P))
      (PDGenFormula.TeamModels (P := P)) ∧
    EquallyExpressiveOnTeams (PDVFormula.TeamModels (P := P))
      (PDVGenFormula.TeamModels (P := P)) ∧
    EquallyExpressiveOnTeams (PIDFormula.TeamModels (P := P))
      (PIDGenFormula.TeamModels (P := P)) ∧
    EquallyExpressiveOnTeams (IntFormula.TeamModels (P := P))
      (PLGenTensorFormula.TeamModels (P := P)) :=
  ⟨pd_equally_expressive_pdGen, pdv_equally_expressive_pdvGen,
    pid_equally_expressive_pidGen, inqL_equally_expressive_inqLGen⟩

/-- Unified expressivity theorem: all eight logics ($\mathbf{PD}$, $\mathbf{PD}^{\otimes_n^k}$,
$\mathbf{PDV}$, $\mathbf{PDV}^{\otimes_n^k}$, $\mathbf{PID}$, $\mathbf{PID}^{\otimes_n^k}$,
$\mathbf{InqL}$, $\mathbf{InqL}^{\otimes_n^k}$) are equally expressive over `PropTeam P`. -/
theorem all_eight_team_logics_equally_expressive :
    EquallyExpressiveOnTeams (PDFormula.TeamModels (P := P)) (IntFormula.TeamModels (P := P)) ∧
    EquallyExpressiveOnTeams (PDGenFormula.TeamModels (P := P)) (IntFormula.TeamModels (P := P)) ∧
    EquallyExpressiveOnTeams (PDVFormula.TeamModels (P := P)) (IntFormula.TeamModels (P := P)) ∧
    EquallyExpressiveOnTeams (PDVGenFormula.TeamModels (P := P))
      (IntFormula.TeamModels (P := P)) ∧
    EquallyExpressiveOnTeams (PIDFormula.TeamModels (P := P)) (IntFormula.TeamModels (P := P)) ∧
    EquallyExpressiveOnTeams (PIDGenFormula.TeamModels (P := P))
      (IntFormula.TeamModels (P := P)) ∧
    EquallyExpressiveOnTeams (PLGenTensorFormula.TeamModels (P := P))
      (IntFormula.TeamModels (P := P)) :=
  ⟨pd_pdv_pid_inqL_equally_expressive.2.2.2,
    pd_equally_expressive_pdGen.symm.trans pd_pdv_pid_inqL_equally_expressive.2.2.2,
    pd_pdv_pid_inqL_equally_expressive.1.symm.trans pd_pdv_pid_inqL_equally_expressive.2.2.2,
    pdv_equally_expressive_pdvGen.symm.trans
      (pd_pdv_pid_inqL_equally_expressive.1.symm.trans pd_pdv_pid_inqL_equally_expressive.2.2.2),
    pd_pdv_pid_inqL_equally_expressive.2.2.1,
    pid_equally_expressive_pidGen.symm.trans pd_pdv_pid_inqL_equally_expressive.2.2.1,
    inqL_equally_expressive_inqLGen.symm⟩

end EqualExpressivity

end Papers.arxiv_2203_13970
