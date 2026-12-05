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
# Uniform Definability Preliminaries and Tensor Padding Reductions

First half of Section 5.3 (`\label{T23}`) of `arXiv:2203.13970v1`: reduction properties of
generalized tensors (`prop.TBred`, including the $k = 1$ boundary with $\top$ and iterated
padding to $\otimes_3^2$), contexts, simultaneous finite substitution (`PLTensorFormula.substFin`),
uniform definability (`IsUniformlyDefinableInPLTensor`), and relativized equivalence
(`RelEquivOn`, $\equiv_s$) with its congruence properties (proved under standard Lean axioms).
The 6-world countermodel, classification lemma (`lem.T23`), and main theorem (`thm.definegt`) are
formalized in `DefinabilityClassification.lean`.

## Main declarations

- `Fin` conjunction/tensor helpers & padding: `snocLast`, `PLGenTensorFormula.listAnd`,
  `PLGenTensorFormula.finAnd`, `PLTensorFormula.listAnd`, `PLTensorFormula.finAnd`,
  `PLTensorFormula.finTensor`, `padGenArgs`, `padPLArgs`.
- Generalized tensor reductions (`prop.TBred`):
  `PLGenTensorFormula.supports_genTensor_one_iff`,
  `PLGenTensorFormula.supports_genTensor_self_iff`,
  `PLGenTensorFormula.supports_genTensor_one_split_iff`,
  `PLGenTensorFormula.supports_genTensor_top_last_iff`,
  `PLGenTensorFormula.supports_genTensor_top_last_one_iff`,
  `PLGenTensorFormula.supports_genTensor_bot_last_iff`,
  `PLGenTensorFormula.supports_genTensor_padGenArgs_iff`.
- Contexts, uniform definability, and relativized equivalence:
  `PLTensorFormula.substFin`, `PLTensorFormula.substSingle_substFin_const_var`,
  `PLTensorFormula.varSet_substFin_const_var_subset`, `PLTensorFormula.substFin_padPLArgs`,
  `IsUniformlyDefinableInPLTensor`, `PLGenTensorFormula.RelEquivOn`,
  `PLTensorFormula.RelEquivOn` + congruence lemmas.
-/

@[expose] public section

namespace Papers.arxiv_2203_13970

universe u w

/-! ### `Fin` Conjunction, Tensor, and Padding Helpers -/

section FinHelpers
variable {P : Type u}

/-- Append a final element `last` at index `Fin.last n` after `args : Fin n → α`. -/
def snocLast {α : Type*} {n : ℕ} (args : Fin n → α) (last : α) : Fin (n + 1) → α :=
  fun i ↦ if h : i.1 < n then args ⟨i.1, h⟩ else last

@[simp] lemma snocLast_castSucc {α : Type*} {n : ℕ} (args : Fin n → α) (last : α)
    (i : Fin n) : snocLast args last i.castSucc = args i := by
  dsimp only [snocLast]
  exact dite_eq_left (by simp [i.isLt])

@[simp] lemma snocLast_last {α : Type*} {n : ℕ} (args : Fin n → α) (last : α) :
    snocLast args last (Fin.last n) = last := by
  dsimp only [snocLast]
  exact dite_eq_right (Nat.lt_irrefl n)

lemma snocLast_of_lt {α : Type*} {n : ℕ} (args : Fin n → α) (last : α)
    {i : Fin (n + 1)} (hi : i.1 < n) : snocLast args last i = args ⟨i.1, hi⟩ := by
  dsimp only [snocLast]
  exact dite_eq_left hi

lemma snocLast_of_eq {α : Type*} {n : ℕ} (args : Fin n → α) (last : α)
    {i : Fin (n + 1)} (hi : ¬ i.1 < n) : snocLast args last i = last := by
  dsimp only [snocLast]
  exact dite_eq_right hi

namespace PLGenTensorFormula

/-- Finite conjunction over a list of $\mathbf{PL}^{\otimes_n^k}$-formulas. -/
def listAnd : List (PLGenTensorFormula P) → PLGenTensorFormula P
  | [] => top
  | α :: l => α.and (listAnd l)

@[simp, grind =] lemma listAnd_nil : (listAnd ([] : List (PLGenTensorFormula P))) = top := rfl
@[simp, grind =] lemma listAnd_cons (α : PLGenTensorFormula P) (l : List (PLGenTensorFormula P)) :
    listAnd (α :: l) = α.and (listAnd l) := rfl

@[simp] theorem supports_listAnd (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (l : List (PLGenTensorFormula P)) :
    (listAnd l).Supports M s ↔ ∀ α ∈ l, α.Supports M s := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- Finite conjunction $\bigwedge_{i : \mathrm{Fin}\, n} \alpha_i$ in
$\mathbf{PL}^{\otimes_n^k}$. -/
def finAnd {n : ℕ} (args : Fin n → PLGenTensorFormula P) : PLGenTensorFormula P :=
  listAnd (List.ofFn args)

lemma finAnd_def {n : ℕ} (args : Fin n → PLGenTensorFormula P) :
    finAnd args = listAnd (List.ofFn args) := rfl

@[simp] theorem supports_finAnd (M : EpistemicModel.{u, w} P) (s : Set M.World)
    {n : ℕ} (args : Fin n → PLGenTensorFormula P) :
    (finAnd args).Supports M s ↔ ∀ i : Fin n, (args i).Supports M s := by
  simp [finAnd]

end PLGenTensorFormula

namespace PLTensorFormula

/-- Finite conjunction over a list of $\mathbf{PL}^\otimes$-formulas. -/
def listAnd : List (PLTensorFormula P) → PLTensorFormula P
  | [] => top
  | α :: l => α.and (listAnd l)

@[simp, grind =] lemma listAnd_nil : (listAnd ([] : List (PLTensorFormula P))) = top := rfl
@[simp, grind =] lemma listAnd_cons (α : PLTensorFormula P) (l : List (PLTensorFormula P)) :
    listAnd (α :: l) = α.and (listAnd l) := rfl

@[simp] theorem supports_listAnd (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (l : List (PLTensorFormula P)) :
    (listAnd l).Supports M s ↔ ∀ α ∈ l, α.Supports M s := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- Finite conjunction $\bigwedge_{i : \mathrm{Fin}\, n} \alpha_i$ in $\mathbf{PL}^\otimes$. -/
def finAnd {n : ℕ} (args : Fin n → PLTensorFormula P) : PLTensorFormula P :=
  listAnd (List.ofFn args)

lemma finAnd_def {n : ℕ} (args : Fin n → PLTensorFormula P) :
    finAnd args = listAnd (List.ofFn args) := rfl

@[simp] theorem supports_finAnd (M : EpistemicModel.{u, w} P) (s : Set M.World)
    {n : ℕ} (args : Fin n → PLTensorFormula P) :
    (finAnd args).Supports M s ↔ ∀ i : Fin n, (args i).Supports M s := by
  simp [finAnd]

/-- Left-associated $n$-ary tensor disjunction in $\mathbf{PL}^\otimes$. -/
def finTensor : {n : ℕ} → (Fin n → PLTensorFormula P) → PLTensorFormula P
  | 0, _ => bot
  | 1, args => args 0
  | _ + 2, args => (finTensor fun i ↦ args i.castSucc).tensor (args (Fin.last _))

@[simp] lemma finTensor_two (args : Fin 2 → PLTensorFormula P) :
    finTensor args = (args 0).tensor (args 1) := rfl

@[simp] lemma finTensor_succ_succ {n : ℕ} (args : Fin (n + 2) → PLTensorFormula P) :
    finTensor args = (finTensor fun i ↦ args i.castSucc).tensor (args (Fin.last (n + 1))) := rfl

end PLTensorFormula
end FinHelpers

/-! ### Reduction Properties of Generalized Tensors (`prop.TBred`) -/

namespace PLGenTensorFormula
section Reductions
variable {P : Type u}

/-- Characterization of $\otimes_n^1$ support via state covering. -/
theorem supports_genTensor_one_iff (M : EpistemicModel.{u, w} P) (s : Set M.World)
    {n : ℕ} (hn : 2 ≤ n) (args : Fin n → PLGenTensorFormula P) :
    (genTensor n 1 hn le_rfl (by omega) args).Supports M s ↔
      ∃ ts : Fin n → Set M.World, (∀ i, ts i ⊆ s) ∧
        (∀ i, (args i).Supports M (ts i)) ∧ ∀ w ∈ s, ∃ i : Fin n, w ∈ ts i := by
  rw [supports_genTensor_iff_exists]
  refine exists_congr fun ts ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun w _ ↦ ?_
  exact ⟨fun ⟨I, hIc, hI⟩ ↦ let ⟨i, hi⟩ := Finset.card_eq_one.mp hIc;
      ⟨i, hI i (hi ▸ Finset.mem_singleton_self i)⟩,
    fun ⟨i, hi⟩ ↦ ⟨{i}, Finset.card_singleton i, fun j hj ↦
      by rw [Finset.mem_singleton.mp hj]; exact hi⟩⟩

/-- **Proposition (`\label{prop.TBred}` (1))**: for $n \ge 2$, $\otimes_n^n(\alpha_1, \dots,
\alpha_n)$ is semantically equivalent to $\bigwedge_{i=1}^n \alpha_i$. -/
theorem supports_genTensor_self_iff (M : EpistemicModel.{u, w} P) (s : Set M.World)
    {n : ℕ} (hn : 2 ≤ n) (args : Fin n → PLGenTensorFormula P) :
    (genTensor n n hn (by omega) le_rfl args).Supports M s ↔
      ∀ i : Fin n, (args i).Supports M s := by
  rw [supports_genTensor]
  refine ⟨fun ⟨ts, hsub, hsupp, hcov⟩ i ↦ ?_,
    fun h ↦ ⟨fun _ ↦ s, fun _ ↦ Set.Subset.rfl, h, fun w hw ↦ ?_⟩⟩
  · have heq : ts i = s := Set.Subset.antisymm (hsub i) fun w hw ↦ by
      have hcard := hcov w hw
      have hsub_univ : {j : Fin n | w ∈ ts j} ⊆ (Set.univ : Set (Fin n)) := Set.subset_univ _
      have hle : (Set.univ : Set (Fin n)).ncard ≤ {j : Fin n | w ∈ ts j}.ncard := by
        simpa [Set.ncard_univ, Nat.card_fin] using hcard
      have heq_univ := Set.eq_of_subset_of_ncard_le hsub_univ hle (Set.toFinite _)
      exact (Set.ext_iff.mp heq_univ i).mpr trivial
    exact heq ▸ hsupp i
  · have hset : {i : Fin n | w ∈ s} = Set.univ := by ext; simp [hw]
    rw [hset, Set.ncard_univ, Nat.card_fin]

/-- Corollary of `\label{prop.TBred}` (1) in terms of `PLGenTensorFormula.finAnd`. -/
theorem supports_genTensor_self_iff_finAnd (M : EpistemicModel.{u, w} P) (s : Set M.World)
    {n : ℕ} (hn : 2 ≤ n) (args : Fin n → PLGenTensorFormula P) :
    (genTensor n n hn (by omega) le_rfl args).Supports M s ↔
      (finAnd args).Supports M s :=
  (supports_genTensor_self_iff M s hn args).trans (supports_finAnd M s args).symm

/-- **Proposition (`\label{prop.TBred}` (2))**: for $n \ge 3$, $\otimes_n^1(\alpha_1, \dots,
\alpha_n)$ reduces to $\otimes_2^1(\otimes_{n-1}^1(\alpha_1, \dots, \alpha_{n-1}), \alpha_n)$. -/
theorem supports_genTensor_one_split_iff (M : EpistemicModel.{u, w} P) (s : Set M.World)
    {n : ℕ} (hn : 3 ≤ n) (args : Fin n → PLGenTensorFormula P) :
    (genTensor n 1 (by omega) le_rfl (by omega) args).Supports M s ↔
      ((genTensor (n - 1) 1 (by omega) le_rfl (by omega)
        fun i ↦ args ⟨i.1, by omega⟩).tensor (args ⟨n - 1, by omega⟩)).Supports M s := by
  rw [supports_genTensor_one_iff, supports_tensor_iff]
  refine ⟨fun ⟨ts, hsub, hsupp, hcov⟩ ↦ ?_, fun ⟨t, hts, t', ht's, ht, ht', hu⟩ ↦ ?_⟩
  · refine ⟨⋃ i : Fin (n - 1), ts ⟨i.1, by omega⟩, Set.iUnion_subset fun i ↦ hsub _,
      ts ⟨n - 1, by omega⟩, hsub _, ?_, hsupp _, Set.Subset.antisymm
        (Set.union_subset (Set.iUnion_subset fun i ↦ hsub _) (hsub _)) fun w hw ↦ ?_⟩
    · rw [supports_genTensor_one_iff]
      refine ⟨fun i ↦ ts ⟨i.1, by omega⟩, fun i _ hw ↦ Set.mem_iUnion.mpr ⟨i, hw⟩,
        fun i ↦ hsupp _, fun w hw ↦ Set.mem_iUnion.mp hw⟩
    · obtain ⟨i, hi⟩ := hcov w hw
      have hin : i.1 < n := i.2
      by_cases hlt : i.1 < n - 1
      · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨i.1, hlt⟩, hi⟩)
      · have heq : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.1 = n - 1 by omega)
        exact Or.inr (heq ▸ hi)
  · rw [supports_genTensor_one_iff] at ht
    rcases ht with ⟨ts', hsub', hsupp', hcov'⟩
    refine ⟨fun i ↦ if h : i.1 < n - 1 then ts' ⟨i.1, h⟩ else t', fun i ↦ ?_,
      fun i ↦ ?_, fun w hw ↦ ?_⟩
    · dsimp only
      split_ifs with hlt
      · exact (hsub' _).trans hts
      · exact ht's
    · dsimp only
      split_ifs with hlt
      · exact hsupp' ⟨i.1, hlt⟩
      · have hin : i.1 < n := i.2
        have heq : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.1 = n - 1 by omega)
        exact heq ▸ ht'
    · rcases (hu.symm ▸ hw : w ∈ t ∪ t') with hwt | hwt'
      · obtain ⟨i, hi⟩ := hcov' w hwt
        refine ⟨⟨i.1, by omega⟩, ?_⟩
        dsimp only
        rw [dite_eq_left i.2]
        exact hi
      · refine ⟨⟨n - 1, by omega⟩, ?_⟩
        dsimp only
        rw [dite_eq_right (Nat.lt_irrefl _)]
        exact hwt'

/-- `snocLast` form of `\label{prop.TBred}` (3) for $2 \le k \le n + 1$. -/
theorem supports_genTensor_snocLast_top_iff (M : EpistemicModel.{u, w} P) (s : Set M.World)
    {n k : ℕ} (hn : 2 ≤ n) (hk₁ : 2 ≤ k) (hk₂ : k ≤ n + 1)
    (αs : Fin n → PLGenTensorFormula P) :
    (genTensor (n + 1) k (by omega) (by omega) hk₂ (snocLast αs top)).Supports M s ↔
      (genTensor n (k - 1) hn (by omega) (by omega) αs).Supports M s := by
  rw [supports_genTensor, supports_genTensor]
  refine ⟨fun ⟨ts, hsub, hsupp, hcov⟩ ↦ ?_, fun ⟨ts', hsub', hsupp', hcov'⟩ ↦ ?_⟩
  · refine ⟨fun i ↦ ts i.castSucc, fun i ↦ hsub i.castSucc, fun i ↦ ?_, fun w hw ↦ ?_⟩
    · have h := hsupp i.castSucc; rwa [snocLast_castSucc] at h
    · have hsub_set : {j : Fin (n + 1) | w ∈ ts j} ⊆
          insert (Fin.last n) (Fin.castSucc '' {i : Fin n | w ∈ ts i.castSucc}) := by
        intro j hj
        have hjn : j.1 < n + 1 := j.2
        by_cases hlt : j.1 < n
        · exact Or.inr ⟨⟨j.1, hlt⟩, hj, rfl⟩
        · have heq : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
          exact Or.inl heq
      have hcard := (hcov w hw).trans (Set.ncard_le_ncard hsub_set (Set.toFinite _))
      have hle := hcard.trans (Set.ncard_insert_le _ _)
      rw [Set.ncard_image_of_injective _ (Fin.castSucc_injective n)] at hle
      have hle' : k ≤ {i : Fin n | w ∈ ts i.castSucc}.ncard + 1 := hle
      dsimp only
      omega
  · refine ⟨snocLast ts' s, fun i ↦ ?_, fun i ↦ ?_, fun w hw ↦ ?_⟩
    · by_cases hlt : i.1 < n
      · rw [snocLast_of_lt _ _ hlt]; exact hsub' _
      · rw [snocLast_of_eq _ _ hlt]
    · by_cases hlt : i.1 < n
      · rw [snocLast_of_lt _ _ hlt, snocLast_of_lt _ _ hlt]; exact hsupp' _
      · rw [snocLast_of_eq _ _ hlt, snocLast_of_eq _ _ hlt]; exact (supports_top M s).mpr trivial
    · have hnot : Fin.last n ∉ Fin.castSucc '' {i : Fin n | w ∈ ts' i} := by
        rintro ⟨i, _, hi⟩
        have hv := congrArg Fin.val hi
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        omega
      have hsub_set : insert (Fin.last n) (Fin.castSucc '' {i : Fin n | w ∈ ts' i}) ⊆
          {j : Fin (n + 1) | w ∈ snocLast ts' s j} := by
        rintro j (rfl | ⟨i, hi, rfl⟩)
        · simpa using hw
        · simpa using hi
      have hle := Set.ncard_le_ncard hsub_set (Set.toFinite _)
      rw [Set.ncard_insert_of_notMem hnot,
        Set.ncard_image_of_injective _ (Fin.castSucc_injective n)] at hle
      have hc := hcov' w hw
      omega

/-- **Proposition (`\label{prop.TBred}` (3))**: for $n \ge 3$ and $2 \le k \le n$, replacing the
last argument of $\otimes_n^k$ with $\top$ reduces it to $\otimes_{n-1}^{k-1}$. -/
theorem supports_genTensor_top_last_iff (M : EpistemicModel.{u, w} P) (s : Set M.World)
    {n k : ℕ} (hn : 3 ≤ n) (hk₁ : 2 ≤ k) (hk₂ : k ≤ n)
    (αs : Fin (n - 1) → PLGenTensorFormula P) :
    (genTensor n k (by omega) (by omega) hk₂
      fun i ↦ if h : i.1 < n - 1 then αs ⟨i.1, h⟩ else top).Supports M s ↔
      (genTensor (n - 1) (k - 1) (by omega) (by omega) (by omega) αs).Supports M s := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  exact supports_genTensor_snocLast_top_iff M s (by omega) hk₁ hk₂ αs

/-- Boundary case ($k = 1$) of `\label{prop.TBred}` (3): for $n \ge 3$, $\otimes_n^1(\alpha_1,
\dots, \alpha_{n-1}, \top)$ is equivalent to $\top$. -/
theorem supports_genTensor_snocLast_top_one_iff (M : EpistemicModel.{u, w} P) (s : Set M.World)
    {n : ℕ} (hn : 2 ≤ n) (αs : Fin n → PLGenTensorFormula P) :
    (genTensor (n + 1) 1 (by omega) le_rfl (by omega) (snocLast αs top)).Supports M s ↔
      top.Supports M s := by
  rw [supports_top, iff_true, supports_genTensor_one_iff]
  refine ⟨snocLast (fun _ ↦ ∅) s, fun i ↦ ?_, fun i ↦ ?_, fun w hw ↦ ?_⟩
  · by_cases hlt : i.1 < n
    · rw [snocLast_of_lt _ _ hlt]; exact Set.empty_subset _
    · rw [snocLast_of_eq _ _ hlt]
  · by_cases hlt : i.1 < n
    · rw [snocLast_of_lt _ _ hlt, snocLast_of_lt _ _ hlt]; exact Supports.empty M _
    · rw [snocLast_of_eq _ _ hlt, snocLast_of_eq _ _ hlt]; exact (supports_top M s).mpr trivial
  · exact ⟨Fin.last n, by simpa using hw⟩

/-- `n ≥ 3` form of the $k = 1$ boundary of `\label{prop.TBred}` (3). -/
theorem supports_genTensor_top_last_one_iff (M : EpistemicModel.{u, w} P) (s : Set M.World)
    {n : ℕ} (hn : 3 ≤ n) (αs : Fin (n - 1) → PLGenTensorFormula P) :
    (genTensor n 1 (by omega) le_rfl (by omega)
      fun i ↦ if h : i.1 < n - 1 then αs ⟨i.1, h⟩ else top).Supports M s ↔
      top.Supports M s := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  exact supports_genTensor_snocLast_top_one_iff M s (by omega) αs

/-- `snocLast` form of `\label{prop.TBred}` (4) for $1 \le k \le n$. -/
theorem supports_genTensor_snocLast_bot_iff (M : EpistemicModel.{u, w} P) (s : Set M.World)
    {n k : ℕ} (hn : 2 ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n)
    (αs : Fin n → PLGenTensorFormula P) :
    (genTensor (n + 1) k (by omega) hk₁ (by omega) (snocLast αs bot)).Supports M s ↔
      (genTensor n k hn hk₁ hk₂ αs).Supports M s := by
  rw [supports_genTensor, supports_genTensor]
  refine ⟨fun ⟨ts, hsub, hsupp, hcov⟩ ↦ ?_, fun ⟨ts', hsub', hsupp', hcov'⟩ ↦ ?_⟩
  · have hlast_empty : ts (Fin.last n) = ∅ := by
      have h := hsupp (Fin.last n)
      rwa [snocLast_last, supports_bot] at h
    refine ⟨fun i ↦ ts i.castSucc, fun i ↦ hsub i.castSucc, fun i ↦ ?_, fun w hw ↦ ?_⟩
    · have h := hsupp i.castSucc; rwa [snocLast_castSucc] at h
    · have hsub_set : {j : Fin (n + 1) | w ∈ ts j} ⊆
          Fin.castSucc '' {i : Fin n | w ∈ ts i.castSucc} := by
        intro j hj
        have hjn : j.1 < n + 1 := j.2
        by_cases hlt : j.1 < n
        · exact ⟨⟨j.1, hlt⟩, hj, rfl⟩
        · have heq : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
          rw [heq] at hj
          exact False.elim (by simp only [Set.mem_ofPred_eq, hlast_empty] at hj; exact hj)
      have hcard := (hcov w hw).trans (Set.ncard_le_ncard hsub_set (Set.toFinite _))
      rwa [Set.ncard_image_of_injective _ (Fin.castSucc_injective n)] at hcard
  · refine ⟨snocLast ts' ∅, fun i ↦ ?_, fun i ↦ ?_, fun w hw ↦ ?_⟩
    · by_cases hlt : i.1 < n
      · rw [snocLast_of_lt _ _ hlt]; exact hsub' _
      · rw [snocLast_of_eq _ _ hlt]; exact Set.empty_subset _
    · by_cases hlt : i.1 < n
      · rw [snocLast_of_lt _ _ hlt, snocLast_of_lt _ _ hlt]; exact hsupp' _
      · rw [snocLast_of_eq _ _ hlt, snocLast_of_eq _ _ hlt]; exact (supports_bot M ∅).mpr rfl
    · have hsub_set : Fin.castSucc '' {i : Fin n | w ∈ ts' i} ⊆
          {j : Fin (n + 1) | w ∈ snocLast ts' ∅ j} := by
        rintro _ ⟨i, hi, rfl⟩
        simpa using hi
      have hle := Set.ncard_le_ncard hsub_set (Set.toFinite _)
      rw [Set.ncard_image_of_injective _ (Fin.castSucc_injective n)] at hle
      exact (hcov' w hw).trans hle

/-- **Proposition (`\label{prop.TBred}` (4))**: for $n \ge 3$ and $1 \le k \le n - 1$, replacing
the last argument of $\otimes_n^k$ with $\bot$ reduces it to $\otimes_{n-1}^k$. -/
theorem supports_genTensor_bot_last_iff (M : EpistemicModel.{u, w} P) (s : Set M.World)
    {n k : ℕ} (hn : 3 ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1)
    (αs : Fin (n - 1) → PLGenTensorFormula P) :
    (genTensor n k (by omega) hk₁ (by omega)
      fun i ↦ if h : i.1 < n - 1 then αs ⟨i.1, h⟩ else bot).Supports M s ↔
      (genTensor (n - 1) k (by omega) hk₁ hk₂ αs).Supports M s := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  exact supports_genTensor_snocLast_bot_iff M s (by omega) hk₁ hk₂ αs

/-- Padding tuple placing `χ₀, χ₁, χ₂` in the first 3 positions, `.top` in positions
`3 ≤ i < k + 1` ($k - 2$ slots), and `.bot` in positions `k + 1 ≤ i < n` ($n - k - 1$ slots). -/
def padGenArgs (k : ℕ) (χ₀ χ₁ χ₂ : PLGenTensorFormula P) {n : ℕ} (i : Fin n) :
    PLGenTensorFormula P :=
  if i.1 = 0 then χ₀
  else if i.1 = 1 then χ₁
  else if i.1 = 2 then χ₂
  else if i.1 < k + 1 then top
  else bot

private lemma padGenArgs_succ_bot {k n : ℕ} (hk_low : 2 ≤ k) (hk : k + 1 ≤ n)
    (χ₀ χ₁ χ₂ : PLGenTensorFormula P) :
    (padGenArgs k χ₀ χ₁ χ₂ : Fin (n + 1) → PLGenTensorFormula P) =
      snocLast (padGenArgs k χ₀ χ₁ χ₂) bot := by
  funext i
  by_cases hlt : i.1 < n
  · rw [snocLast_of_lt _ _ hlt]; rfl
  · have hi : i.1 = n := by have h := i.2; omega
    rw [snocLast_of_eq _ _ hlt]
    simp [padGenArgs, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega,
      show i.1 ≠ 2 by omega, show ¬ i.1 < k + 1 by omega]

private lemma padGenArgs_succ_top {k : ℕ} (hk : 3 ≤ k)
    (χ₀ χ₁ χ₂ : PLGenTensorFormula P) :
    (padGenArgs k χ₀ χ₁ χ₂ : Fin (k + 1) → PLGenTensorFormula P) =
      snocLast (padGenArgs (k - 1) χ₀ χ₁ χ₂) top := by
  funext i
  by_cases hlt : i.1 < k
  · rw [snocLast_of_lt _ _ hlt]
    simp [padGenArgs, show i.1 < k + 1 by omega, show i.1 < (k - 1) + 1 by omega]
  · have hi : i.1 = k := by have h := i.2; omega
    rw [snocLast_of_eq _ _ hlt]
    simp [padGenArgs, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega,
      show i.1 ≠ 2 by omega, show i.1 < k + 1 by omega]

private lemma padGenArgs_three (χ₀ χ₁ χ₂ : PLGenTensorFormula P) :
    (padGenArgs 2 χ₀ χ₁ χ₂ : Fin 3 → PLGenTensorFormula P) = ![χ₀, χ₁, χ₂] := by
  funext i; fin_cases i <;> rfl

private lemma supports_genTensor_cast_nk {M : EpistemicModel.{u, w} P}
    {s : Set M.World} {n n' k k' : ℕ} (hn : 2 ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n)
    (hn' : 2 ≤ n') (hk₁' : 1 ≤ k') (hk₂' : k' ≤ n') (hnn : n = n') (hkk : k = k')
    {args : Fin n → PLGenTensorFormula P} {args' : Fin n' → PLGenTensorFormula P}
    (hargs : ∀ (i : Fin n) (i' : Fin n'), i.1 = i'.1 → args i = args' i') :
    (genTensor n k hn hk₁ hk₂ args).Supports M s ↔
      (genTensor n' k' hn' hk₁' hk₂' args').Supports M s := by
  subst hnn; subst hkk
  have heq : args = args' := funext fun i ↦ hargs i i rfl
  subst heq; rfl

/-- Iterated reduction of `genTensor n k` padded with `k - 2` copies of `.top` and `n - k - 1`
copies of `.bot` down to `genTensor 3 2` for any $2 \le k \le n - 1$. -/
theorem supports_genTensor_padGenArgs_iff (M : EpistemicModel.{u, w} P) (s : Set M.World)
    {n k : ℕ} (hn : 2 ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n) (hk_low : 2 ≤ k) (hk_high : k ≤ n - 1)
    (χ₀ χ₁ χ₂ : PLGenTensorFormula P) :
    (genTensor n k hn hk₁ hk₂ (padGenArgs k χ₀ χ₁ χ₂)).Supports M s ↔
      (genTensor 3 2 (by decide) (by decide) (by decide) ![χ₀, χ₁, χ₂]).Supports M s := by
  have hbot : ∀ m : ℕ,
      (genTensor (k + 1 + m) k (by omega) hk₁ (by omega) (padGenArgs k χ₀ χ₁ χ₂)).Supports M s ↔
        (genTensor (k + 1) k (by omega) hk₁ (by omega) (padGenArgs k χ₀ χ₁ χ₂)).Supports M s := by
    intro m
    induction m with
    | zero => rfl
    | succ d ih =>
      have heq := congrArg
        (fun f ↦ (genTensor (k + 1 + d + 1) k (by omega) hk₁ (by omega) f).Supports M s)
        (padGenArgs_succ_bot (k := k) (n := k + 1 + d) hk_low (by omega) χ₀ χ₁ χ₂)
      change (genTensor (k + 1 + d + 1) k (by omega) hk₁ (by omega)
        (padGenArgs k χ₀ χ₁ χ₂)).Supports M s ↔ _
      rw [heq, supports_genTensor_snocLast_bot_iff M s (by omega) hk₁ (by omega)]
      exact ih
  have htop : ∀ d : ℕ,
      (genTensor (2 + d + 1) (2 + d) (by omega) (by omega) (by omega)
        (padGenArgs (2 + d) χ₀ χ₁ χ₂)).Supports M s ↔
        (genTensor 3 2 (by decide) (by decide) (by decide) ![χ₀, χ₁, χ₂]).Supports M s := by
    intro d
    induction d with
    | zero => rw [← padGenArgs_three χ₀ χ₁ χ₂]
    | succ r ih =>
      have heq := congrArg (fun f ↦
        (genTensor (2 + r + 1 + 1) (2 + r + 1) (by omega) (by omega) (by omega) f).Supports M s)
        (padGenArgs_succ_top (k := 2 + r + 1) (by omega) χ₀ χ₁ χ₂)
      change (genTensor (2 + r + 1 + 1) (2 + r + 1) (by omega) (by omega) (by omega)
        (padGenArgs (2 + r + 1) χ₀ χ₁ χ₂)).Supports M s ↔ _
      rw [heq, supports_genTensor_snocLast_top_iff M s (by omega) (by omega) (by omega)]
      simpa using ih
  have h1 := supports_genTensor_cast_nk (M := M) (s := s) hn hk₁ hk₂
    (by omega : 2 ≤ k + 1 + (n - (k + 1))) hk₁ (by omega : k ≤ k + 1 + (n - (k + 1)))
    (by omega) rfl (args := padGenArgs k χ₀ χ₁ χ₂) (args' := padGenArgs k χ₀ χ₁ χ₂)
    fun i j hij ↦ by
      dsimp only [padGenArgs]; simp only [hij]
  have h2 := supports_genTensor_cast_nk (M := M) (s := s)
    (by omega : 2 ≤ k + 1) hk₁ (by omega : k ≤ k + 1)
    (by omega : 2 ≤ 2 + (k - 2) + 1) (by omega : 1 ≤ 2 + (k - 2))
    (by omega : 2 + (k - 2) ≤ 2 + (k - 2) + 1) (by omega) (by omega)
    (args := padGenArgs k χ₀ χ₁ χ₂) (args' := padGenArgs (2 + (k - 2)) χ₀ χ₁ χ₂)
    fun i j hij ↦ by
      dsimp only [padGenArgs]; rw [hij, show k + 1 = 2 + (k - 2) + 1 by omega]
  exact h1.trans ((hbot (n - (k + 1))).trans (h2.trans (htop (k - 2))))

end Reductions
end PLGenTensorFormula

/-- $\mathbf{PL}^\otimes$-variant of `padGenArgs` for building reduced contexts. -/
def padPLArgs {P : Type u} (k : ℕ) (χ₀ χ₁ χ₂ : PLTensorFormula P) {n : ℕ} (i : Fin n) :
    PLTensorFormula P :=
  if i.1 = 0 then χ₀
  else if i.1 = 1 then χ₁
  else if i.1 = 2 then χ₂
  else if i.1 < k + 1 then .top
  else .bot

@[simp] lemma toPLGenTensor_padPLArgs {P : Type u} (k : ℕ) (χ₀ χ₁ χ₂ : PLTensorFormula P)
    {n : ℕ} (i : Fin n) :
    (padPLArgs k χ₀ χ₁ χ₂ i).toPLGenTensor =
      PLGenTensorFormula.padGenArgs k χ₀.toPLGenTensor χ₁.toPLGenTensor χ₂.toPLGenTensor i := by
  dsimp only [padPLArgs, PLGenTensorFormula.padGenArgs]
  split_ifs <;> rfl

/-! ### Contexts, Uniform Definability, and Relativized Equivalence -/

namespace PLTensorFormula
section Substitution
variable {P : Type u}

/-- Simultaneous finite substitution $\zeta(\chi_1/p_1, \dots, \chi_n/p_n)$ on
$\mathbf{PL}^\otimes$-formulas. -/
noncomputable def substFin {n : ℕ} (ps : Fin n → P) (χs : Fin n → PLTensorFormula P) :
    PLTensorFormula P → PLTensorFormula P
  | var q => by
      classical
      exact if h : ∃ i : Fin n, ps i = q then χs h.choose else var q
  | bot => bot
  | and α β => (α.substFin ps χs).and (β.substFin ps χs)
  | or α β => (α.substFin ps χs).or (β.substFin ps χs)
  | imp α β => (α.substFin ps χs).imp (β.substFin ps χs)
  | tensor α β => (α.substFin ps χs).tensor (β.substFin ps χs)

@[simp] lemma substFin_bot {n : ℕ} (ps : Fin n → P) (χs : Fin n → PLTensorFormula P) :
    (bot : PLTensorFormula P).substFin ps χs = bot := rfl
@[simp] lemma substFin_and {n : ℕ} (ps : Fin n → P) (χs : Fin n → PLTensorFormula P)
    (α β : PLTensorFormula P) :
    (α.and β).substFin ps χs = (α.substFin ps χs).and (β.substFin ps χs) := rfl
@[simp] lemma substFin_or {n : ℕ} (ps : Fin n → P) (χs : Fin n → PLTensorFormula P)
    (α β : PLTensorFormula P) :
    (α.or β).substFin ps χs = (α.substFin ps χs).or (β.substFin ps χs) := rfl
@[simp] lemma substFin_imp {n : ℕ} (ps : Fin n → P) (χs : Fin n → PLTensorFormula P)
    (α β : PLTensorFormula P) :
    (α.imp β).substFin ps χs = (α.substFin ps χs).imp (β.substFin ps χs) := rfl
@[simp] lemma substFin_tensor {n : ℕ} (ps : Fin n → P) (χs : Fin n → PLTensorFormula P)
    (α β : PLTensorFormula P) :
    (α.tensor β).substFin ps χs = (α.substFin ps χs).tensor (β.substFin ps χs) := rfl
@[simp] lemma substFin_top {n : ℕ} (ps : Fin n → P) (χs : Fin n → PLTensorFormula P) :
    (top : PLTensorFormula P).substFin ps χs = top := rfl

lemma substFin_var_apply {n : ℕ} {ps : Fin n → P} (hinj : Function.Injective ps)
    (χs : Fin n → PLTensorFormula P) (i : Fin n) :
    (var (ps i)).substFin ps χs = χs i := by
  classical
  have hex : ∃ j : Fin n, ps j = ps i := ⟨i, rfl⟩
  change (if h : ∃ j : Fin n, ps j = ps i then χs h.choose else var (ps i)) = χs i
  rw [dite_eq_left hex, hinj hex.choose_spec]

lemma substFin_var_of_notMem {n : ℕ} (ps : Fin n → P) (χs : Fin n → PLTensorFormula P)
    {q : P} (hq : ∀ i : Fin n, ps i ≠ q) : (var q).substFin ps χs = var q := by
  classical
  have hnex : ¬ ∃ i : Fin n, ps i = q := fun ⟨i, hi⟩ ↦ hq i hi
  change (if h : ∃ i : Fin n, ps i = q then χs h.choose else var q) = var q
  exact dite_eq_right hnex

@[simp] lemma substFin_listAnd {n : ℕ} (ps : Fin n → P) (χs : Fin n → PLTensorFormula P)
    (l : List (PLTensorFormula P)) :
    (listAnd l).substFin ps χs = listAnd (l.map (substFin ps χs)) := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih]

lemma substFin_finAnd_var {n : ℕ} {ps : Fin n → P} (hinj : Function.Injective ps)
    (χs : Fin n → PLTensorFormula P) :
    (finAnd fun i ↦ var (ps i)).substFin ps χs = finAnd χs := by
  simp [finAnd, List.map_ofFn, Function.comp_def, substFin_var_apply hinj]

private lemma substFin_finTensor_map {n : ℕ} {ps : Fin n → P} (hinj : Function.Injective ps)
    (χs : Fin n → PLTensorFormula P) :
    ∀ {m : ℕ} (f : Fin m → Fin n),
      (finTensor fun i ↦ var (ps (f i))).substFin ps χs = finTensor fun i ↦ χs (f i)
  | 0, _ => rfl
  | 1, f => substFin_var_apply hinj χs (f 0)
  | _ + 2, f => by
    rw [finTensor_succ_succ, substFin_tensor, substFin_finTensor_map hinj χs,
      substFin_var_apply hinj χs]
    rfl

lemma substFin_finTensor_var {n : ℕ} {ps : Fin n → P} (hinj : Function.Injective ps)
    (χs : Fin n → PLTensorFormula P) :
    (finTensor fun i ↦ var (ps i)).substFin ps χs = finTensor χs :=
  substFin_finTensor_map hinj χs id

/-- Replacing `ps` with fresh atom `p₀ ∉ ζ.varSet` and then substituting `χ` for `p₀` equals
directly substituting `χ` for every `ps i`. -/
theorem substSingle_substFin_const_var {n : ℕ} {ps : Fin n → P} (hinj : Function.Injective ps)
    {p₀ : P} {ζ : PLTensorFormula P} (hp₀ : p₀ ∉ ζ.varSet) (χ : PLTensorFormula P) :
    PLTensorFormula.substSingle p₀ χ (ζ.substFin ps (fun _ ↦ var p₀)) =
      ζ.substFin ps (fun _ ↦ χ) := by
  classical
  induction ζ with
  | var q =>
    by_cases hq : ∃ i : Fin n, ps i = q
    · obtain ⟨i, rfl⟩ := hq
      rw [substFin_var_apply hinj, substSingle_var_self, substFin_var_apply hinj]
    · have hneq : ∀ i : Fin n, ps i ≠ q := fun i hi ↦ hq ⟨i, hi⟩
      have hqp : q ≠ p₀ := fun h ↦ hp₀ (by simp [h])
      have h1 : (var q).substFin ps (fun _ ↦ var p₀) = var q := substFin_var_of_notMem ps _ hneq
      have h2 : (var q).substFin ps (fun _ ↦ χ) = var q := substFin_var_of_notMem ps _ hneq
      rw [h1, h2, substSingle_var_of_ne hqp]
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ =>
    simp only [varSet_and, varSet_or, varSet_imp, varSet_tensor, Set.mem_union, not_or] at hp₀
    simp [ih₁ hp₀.1, ih₂ hp₀.2]

/-- Atoms of `ζ.substFin ps (fun _ ↦ var p₀)` lie in `insert p₀ ζ.varSet`. -/
lemma varSet_substFin_const_var_subset {n : ℕ} (ps : Fin n → P) (p₀ : P)
    (ζ : PLTensorFormula P) :
    (ζ.substFin ps (fun _ ↦ var p₀)).varSet ⊆ insert p₀ ζ.varSet := by
  classical
  induction ζ with
  | var q =>
    change (if h : ∃ i : Fin n, ps i = q then var p₀ else var q).varSet ⊆ insert p₀ {q}
    split_ifs
    · simp
    · intro x hx; exact Or.inr hx
  | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ =>
    intro x hx
    rcases hx with hx₁ | hx₂
    · rcases ih₁ hx₁ with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h)
    · rcases ih₂ hx₂ with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)

/-- Composing `padPLArgs` on `var (ps 0), var (ps 1), var (ps 2)` with a 3-ary substitution along
`ps3 := fun i ↦ ps ⟨i.1, _⟩` yields `padPLArgs` on `χs`. -/
lemma substFin_padPLArgs {n k : ℕ} (hn : 3 ≤ n) {ps : Fin n → P} (hinj : Function.Injective ps)
    (ζ : PLTensorFormula P) (χs : Fin 3 → PLTensorFormula P) :
    let ps3 : Fin 3 → P := fun i ↦ ps ⟨i.1, by omega⟩
    (ζ.substFin ps (padPLArgs k (var (ps ⟨0, by omega⟩))
      (var (ps ⟨1, by omega⟩)) (var (ps ⟨2, by omega⟩)))).substFin ps3 χs =
      ζ.substFin ps (padPLArgs k (χs 0) (χs 1) (χs 2)) := by
  intro ps3
  have hinj3 : Function.Injective ps3 := fun i j hij ↦
    Fin.ext (by simpa using congrArg Fin.val (hinj hij))
  classical
  induction ζ with
  | var q =>
    by_cases hq : ∃ i : Fin n, ps i = q
    · obtain ⟨i, rfl⟩ := hq
      have h1 := substFin_var_apply hinj
        (padPLArgs k (var (ps ⟨0, by omega⟩)) (var (ps ⟨1, by omega⟩)) (var (ps ⟨2, by omega⟩)))
        i
      have h2 := substFin_var_apply hinj (padPLArgs k (χs 0) (χs 1) (χs 2)) i
      rw [h1, h2]
      dsimp only [padPLArgs]
      by_cases h0 : i.1 = 0
      · simp only [h0, ↓reduceIte]
        exact substFin_var_apply hinj3 χs 0
      · by_cases h1' : i.1 = 1
        · simp only [h1', ↓reduceIte]
          exact substFin_var_apply hinj3 χs 1
        · by_cases h2' : i.1 = 2
          · simp only [h2', ↓reduceIte]
            exact substFin_var_apply hinj3 χs 2
          · by_cases hk : i.1 < k + 1
            · simp [h0, h1', h2', hk]
            · simp [h0, h1', h2', hk]
    · have hneq : ∀ i : Fin n, ps i ≠ q := fun i hi ↦ hq ⟨i, hi⟩
      have hneq3 : ∀ j : Fin 3, ps3 j ≠ q := fun j hj ↦ hneq ⟨j.1, by omega⟩ hj
      have ha := substFin_var_of_notMem ps (padPLArgs k (var (ps ⟨0, by omega⟩))
        (var (ps ⟨1, by omega⟩)) (var (ps ⟨2, by omega⟩))) hneq
      have hb := substFin_var_of_notMem ps3 χs hneq3
      have hc := substFin_var_of_notMem ps (padPLArgs k (χs 0) (χs 1) (χs 2)) hneq
      rw [ha, hb, hc]
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ =>
    simp [ih₁, ih₂]

end Substitution
end PLTensorFormula

/-- Uniform definability of the generalized tensor connective $\otimes_n^k$ in
$\mathbf{PL}^\otimes$: there exist pairwise distinct atoms `ps : Fin n → P` and a context
`ζ : PLTensorFormula P` such that `ζ(χ₁/p₁, …, χₙ/pₙ)` is support-equivalent to
$\otimes_n^k(\chi_1, \dots, \chi_n)$ for all tuples `χs : Fin n → PLTensorFormula P`. -/
def IsUniformlyDefinableInPLTensor (P : Type u) (n k : ℕ)
    (hn : 2 ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n) : Prop :=
  ∃ (ps : Fin n → P) (ζ : PLTensorFormula P), Function.Injective ps ∧
    ∀ (χs : Fin n → PLTensorFormula P) (M : EpistemicModel.{u, w} P) (s : Set M.World),
      (PLGenTensorFormula.genTensor n k hn hk₁ hk₂
        fun i ↦ (χs i).toPLGenTensor).Supports M s ↔
      (ζ.substFin ps χs).Supports M s

lemma isUniformlyDefinableInPLTensor_def (P : Type u) (n k : ℕ)
    (hn : 2 ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n) :
    IsUniformlyDefinableInPLTensor.{u, w} P n k hn hk₁ hk₂ =
      (∃ (ps : Fin n → P) (ζ : PLTensorFormula P), Function.Injective ps ∧
        ∀ (χs : Fin n → PLTensorFormula P) (M : EpistemicModel.{u, w} P) (s : Set M.World),
          (PLGenTensorFormula.genTensor n k hn hk₁ hk₂
            fun i ↦ (χs i).toPLGenTensor).Supports M s ↔
          (ζ.substFin ps χs).Supports M s) := rfl

section RelEquiv
variable {P : Type u}

/-- Equivalence relativized to a state `s` ($\varphi \equiv_s \psi$) in
$\mathbf{PL}^{\otimes_n^k}$: `φ` and `ψ` have the same support on all substates `t ⊆ s`. -/
def PLGenTensorFormula.RelEquivOn (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (φ ψ : PLGenTensorFormula P) : Prop :=
  ∀ t ⊆ s, φ.Supports M t ↔ ψ.Supports M t

lemma PLGenTensorFormula.relEquivOn_def (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (φ ψ : PLGenTensorFormula P) :
    φ.RelEquivOn M s ψ = ∀ t ⊆ s, φ.Supports M t ↔ ψ.Supports M t := rfl

lemma PLGenTensorFormula.RelEquivOn.refl {M : EpistemicModel.{u, w} P} {s : Set M.World}
    (φ : PLGenTensorFormula P) : φ.RelEquivOn M s φ := fun _ _ ↦ Iff.rfl

lemma PLGenTensorFormula.RelEquivOn.symm {M : EpistemicModel.{u, w} P} {s : Set M.World}
    {φ ψ : PLGenTensorFormula P} (h : φ.RelEquivOn M s ψ) : ψ.RelEquivOn M s φ :=
  fun t ht ↦ (h t ht).symm

lemma PLGenTensorFormula.RelEquivOn.trans {M : EpistemicModel.{u, w} P} {s : Set M.World}
    {φ ψ χ : PLGenTensorFormula P} (h₁ : φ.RelEquivOn M s ψ) (h₂ : ψ.RelEquivOn M s χ) :
    φ.RelEquivOn M s χ :=
  fun t ht ↦ (h₁ t ht).trans (h₂ t ht)

/-- Equivalence relativized to a state `s` ($\varphi \equiv_s \psi$) in
$\mathbf{PL}^\otimes$. -/
def PLTensorFormula.RelEquivOn (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (φ ψ : PLTensorFormula P) : Prop :=
  ∀ t ⊆ s, φ.Supports M t ↔ ψ.Supports M t

lemma PLTensorFormula.relEquivOn_def (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (φ ψ : PLTensorFormula P) :
    φ.RelEquivOn M s ψ = ∀ t ⊆ s, φ.Supports M t ↔ ψ.Supports M t := rfl

lemma PLTensorFormula.RelEquivOn.refl {M : EpistemicModel.{u, w} P} {s : Set M.World}
    (φ : PLTensorFormula P) : φ.RelEquivOn M s φ := fun _ _ ↦ Iff.rfl

lemma PLTensorFormula.RelEquivOn.symm {M : EpistemicModel.{u, w} P} {s : Set M.World}
    {φ ψ : PLTensorFormula P} (h : φ.RelEquivOn M s ψ) : ψ.RelEquivOn M s φ :=
  fun t ht ↦ (h t ht).symm

lemma PLTensorFormula.RelEquivOn.trans {M : EpistemicModel.{u, w} P} {s : Set M.World}
    {φ ψ χ : PLTensorFormula P} (h₁ : φ.RelEquivOn M s ψ) (h₂ : ψ.RelEquivOn M s χ) :
    φ.RelEquivOn M s χ :=
  fun t ht ↦ (h₁ t ht).trans (h₂ t ht)

lemma PLTensorFormula.relEquivOn_iff_toPLGenTensor (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (φ ψ : PLTensorFormula P) :
    φ.RelEquivOn M s ψ ↔ φ.toPLGenTensor.RelEquivOn M s ψ.toPLGenTensor := by
  simp only [PLTensorFormula.relEquivOn_def, PLGenTensorFormula.relEquivOn_def,
    PLTensorFormula.supports_toPLGenTensor_iff]

lemma PLTensorFormula.RelEquivOn.and {M : EpistemicModel.{u, w} P} {s : Set M.World}
    {φ₁ φ₂ ψ₁ ψ₂ : PLTensorFormula P} (h₁ : φ₁.RelEquivOn M s ψ₁)
    (h₂ : φ₂.RelEquivOn M s ψ₂) : (φ₁.and φ₂).RelEquivOn M s (ψ₁.and ψ₂) :=
  fun t ht ↦ and_congr (h₁ t ht) (h₂ t ht)

lemma PLTensorFormula.RelEquivOn.or {M : EpistemicModel.{u, w} P} {s : Set M.World}
    {φ₁ φ₂ ψ₁ ψ₂ : PLTensorFormula P} (h₁ : φ₁.RelEquivOn M s ψ₁)
    (h₂ : φ₂.RelEquivOn M s ψ₂) : (φ₁.or φ₂).RelEquivOn M s (ψ₁.or ψ₂) :=
  fun t ht ↦ or_congr (h₁ t ht) (h₂ t ht)

lemma PLTensorFormula.RelEquivOn.imp {M : EpistemicModel.{u, w} P} {s : Set M.World}
    {φ₁ φ₂ ψ₁ ψ₂ : PLTensorFormula P} (h₁ : φ₁.RelEquivOn M s ψ₁)
    (h₂ : φ₂.RelEquivOn M s ψ₂) : (φ₁.imp φ₂).RelEquivOn M s (ψ₁.imp ψ₂) :=
  fun _ ht ↦ forall₂_congr fun u hut ↦ imp_congr (h₁ u (hut.trans ht)) (h₂ u (hut.trans ht))

lemma PLTensorFormula.RelEquivOn.tensor {M : EpistemicModel.{u, w} P} {s : Set M.World}
    {φ₁ φ₂ ψ₁ ψ₂ : PLTensorFormula P} (h₁ : φ₁.RelEquivOn M s ψ₁)
    (h₂ : φ₂.RelEquivOn M s ψ₂) : (φ₁.tensor φ₂).RelEquivOn M s (ψ₁.tensor ψ₂) := by
  intro t ht
  rw [PLTensorFormula.supports_tensor, PLTensorFormula.supports_tensor]
  exact exists_congr fun u ↦ and_congr_right fun hut ↦ exists_congr fun v ↦
    and_congr_right fun hvt ↦
      and_congr (h₁ u (hut.trans ht)) (and_congr_left fun _ ↦ h₂ v (hvt.trans ht))

end RelEquiv

end Papers.arxiv_2203_13970

