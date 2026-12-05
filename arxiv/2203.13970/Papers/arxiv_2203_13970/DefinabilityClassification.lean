module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "An Epistemic Interpretation of Tensor Disjunction",
arXiv:2203.13970 (v1), https://arxiv.org/abs/2203.13970. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_13970.Undefinability

/-!
# Definability Classification of Generalized Tensors ($\otimes_n^k$)

Second half of Section 5.3 (`\label{T23}`) of `arXiv:2203.13970v1`: the 6-world countermodel
`sixWorldModel`, four-class relativized equivalence classification (`lem.T23`), non-definability of
$\otimes_3^2$ in $\mathbf{InqL}^\otimes$, and complete characterization `thm.definegt` showing that
$\otimes_n^k$ ($n \ge 2$, $1 \le k \le n$) is uniformly definable in $\mathbf{PL}^\otimes$ iff
$k = 1$ or $k = n$ (proved under standard Lean axioms).

## Main declarations

- Countermodel and test formula: `World6`, `sixWorldModel`, `psi6`.
- Classification (`lem.T23`): `classFormula`, `supports_classFormula_mono`,
  `relEquivOn_substSingle_of_notMem`.
- Non-definability of $\otimes_3^2$ & main theorem (`thm.definegt`):
  `not_isUniformlyDefinable_three_two`, `isUniformlyDefinable_one`, `isUniformlyDefinable_self`,
  `isUniformlyDefinableInPLTensor_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13970

universe u w

/-! ### The 6-World Countermodel and Support Characterizations -/

section SixWorldModel

/-- Six-element world type indexing two-element subsets `{i, j} ⊆ Fin 4` (`i < j`). -/
abbrev World6 : Type w := ULift.{w} {p : Fin 4 × Fin 4 // p.1 < p.2}

private lemma world6_mem_cases (w : World6.{w}) :
    w.down.1.1 = 0 ∨ w.down.1.1 = 1 ∨ w.down.1.1 = 2 := by
  have h1 : w.down.1.1.1 < w.down.1.2.1 := w.down.2
  have h2 : w.down.1.2.1 < 4 := w.down.1.2.2
  have hval : w.down.1.1.1 = 0 ∨ w.down.1.1.1 = 1 ∨ w.down.1.1.1 = 2 := by omega
  rcases hval with h0 | h1' | h2'
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Or.inl (Fin.ext h1'))
  · exact Or.inr (Or.inr (Fin.ext h2'))

/-- The 6-world epistemic model where at world `w = {i, j}`, exactly atoms `qs i` and `qs j`
hold. -/
def sixWorldModel {P : Type u} (qs : Fin 4 → P) : EpistemicModel.{u, w} P where
  World := World6.{w}
  nonempty := ⟨ULift.up ⟨(0, 1), by decide⟩⟩
  val r := {w : World6.{w} | ∃ k : Fin 4, qs k = r ∧ (k = w.down.1.1 ∨ k = w.down.1.2)}

/-- Disjunction $\psi = q_0 \lor q_1 \lor q_2 \lor q_3$ of the four atoms `qs`. -/
def psi6 {P : Type u} (qs : Fin 4 → P) : PLTensorFormula P :=
  (PLTensorFormula.var (qs 0)).or
    ((PLTensorFormula.var (qs 1)).or
      ((PLTensorFormula.var (qs 2)).or (PLTensorFormula.var (qs 3))))

private def wPair (i j : Fin 4) (hij : i < j) : World6.{w} := ULift.up ⟨(i, j), hij⟩

private lemma mem_sixWorldModel_val_apply {P : Type u} {qs : Fin 4 → P}
    (hinj : Function.Injective qs) (k : Fin 4) (w : World6.{w}) :
    w ∈ (sixWorldModel.{u, w} qs).val (qs k) ↔ k = w.down.1.1 ∨ k = w.down.1.2 := by
  refine ⟨fun ⟨k', hk', hmem⟩ ↦ ?_, fun h ↦ ⟨k, rfl, h⟩⟩
  rw [← hinj hk']; exact hmem

private lemma sixWorldModel_val_of_notMem {P : Type u} {qs : Fin 4 → P} {r : P}
    (hr : ∀ k : Fin 4, r ≠ qs k) :
    (sixWorldModel.{u, w} qs).val r = ∅ := by
  ext w; change (∃ k : Fin 4, qs k = r ∧ _) ↔ False
  exact ⟨fun ⟨k, hk, _⟩ ↦ hr k hk.symm, False.elim⟩

private lemma supports_psi6_iff {P : Type u} {qs : Fin 4 → P} (hinj : Function.Injective qs)
    (t : Set (sixWorldModel.{u, w} qs).World) :
    (psi6 qs).Supports (sixWorldModel qs) t ↔
      ∃ k : Fin 4, ∀ w ∈ t, k = w.down.1.1 ∨ k = w.down.1.2 := by
  have hvar : ∀ k : Fin 4,
      (PLTensorFormula.var (qs k)).Supports (sixWorldModel qs) t ↔
        ∀ w ∈ t, k = w.down.1.1 ∨ k = w.down.1.2 := fun k ↦ by
    change (∀ w ∈ t, w ∈ (sixWorldModel qs).val (qs k)) ↔ _
    exact forall₂_congr fun w _ ↦ mem_sixWorldModel_val_apply hinj k w
  dsimp only [psi6]
  simp only [PLTensorFormula.supports_or, hvar]
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rcases h with h0 | h1 | h2 | h3
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
  · fin_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr (Or.inl hk))
    · exact Or.inr (Or.inr (Or.inr hk))

private lemma supports_psi6_singleton {P : Type u} (qs : Fin 4 → P) (w : World6.{w}) :
    (psi6 qs).Supports (sixWorldModel qs) {w} := by
  refine Or.elim (world6_mem_cases w) (fun h0 ↦ ?_) fun h12 ↦
    Or.elim h12 (fun h1 ↦ ?_) (fun h2 ↦ ?_)
  · exact Or.inl fun _ hx ↦ by
      rcases Set.mem_singleton_iff.mp hx with rfl; exact ⟨0, rfl, Or.inl h0.symm⟩
  · exact Or.inr (Or.inl fun _ hx ↦ by
      rcases Set.mem_singleton_iff.mp hx with rfl; exact ⟨1, rfl, Or.inl h1.symm⟩)
  · exact Or.inr (Or.inr (Or.inl fun _ hx ↦ by
      rcases Set.mem_singleton_iff.mp hx with rfl; exact ⟨2, rfl, Or.inl h2.symm⟩))

private lemma supports_psi6_tensor_self_iff {P : Type u} {qs : Fin 4 → P}
    (hinj : Function.Injective qs) (t : Set (sixWorldModel.{u, w} qs).World) :
    ((psi6 qs).tensor (psi6 qs)).Supports (sixWorldModel qs) t ↔
      ∃ k₁ k₂ : Fin 4, ∀ w ∈ t,
        (k₁ = w.down.1.1 ∨ k₁ = w.down.1.2) ∨ (k₂ = w.down.1.1 ∨ k₂ = w.down.1.2) := by
  rw [PLTensorFormula.supports_tensor_iff_union]
  refine ⟨fun ⟨t₁, t₂, htt', ht₁, ht₂⟩ ↦ ?_, fun ⟨k₁, k₂, hcov⟩ ↦ ?_⟩
  · obtain ⟨k₁, hk₁⟩ := (supports_psi6_iff hinj t₁).mp ht₁
    obtain ⟨k₂, hk₂⟩ := (supports_psi6_iff hinj t₂).mp ht₂
    refine ⟨k₁, k₂, fun w hw ↦ ?_⟩
    rcases (htt'.symm ▸ hw : w ∈ t₁ ∪ t₂) with hw₁ | hw₂
    · exact Or.inl (hk₁ w hw₁)
    · exact Or.inr (hk₂ w hw₂)
  · refine ⟨{w ∈ t | k₁ = w.down.1.1 ∨ k₁ = w.down.1.2},
      {w ∈ t | k₂ = w.down.1.1 ∨ k₂ = w.down.1.2}, Set.Subset.antisymm
        (Set.union_subset (fun _ hw ↦ hw.1) (fun _ hw ↦ hw.1)) fun w hw ↦ ?_,
      (supports_psi6_iff hinj _).mpr ⟨k₁, fun _ hw ↦ hw.2⟩,
      (supports_psi6_iff hinj _).mpr ⟨k₂, fun _ hw ↦ hw.2⟩⟩
    exact (hcov w hw).elim (fun h1 ↦ Or.inl ⟨hw, h1⟩) (fun h2 ↦ Or.inr ⟨hw, h2⟩)

end SixWorldModel

/-! ### Four-Class Relativized Equivalence Classification (`lem.T23`) -/

section LemmaT23

/-- Representative formulas for the four `equiv_univ` classes on `sixWorldModel`:
`0 ↦ ⊥`, `1 ↦ ψ`, `2 ↦ ψ ⊗ ψ`, `3 ↦ ⊤`. -/
def classFormula {P : Type u} (qs : Fin 4 → P) : Fin 4 → PLTensorFormula P
  | 0 => .bot
  | 1 => psi6 qs
  | 2 => (psi6 qs).tensor (psi6 qs)
  | 3 => .top

@[simp] lemma classFormula_zero {P : Type u} (qs : Fin 4 → P) :
    classFormula qs 0 = .bot := rfl
@[simp] lemma classFormula_one {P : Type u} (qs : Fin 4 → P) :
    classFormula qs 1 = psi6 qs := rfl
@[simp] lemma classFormula_two {P : Type u} (qs : Fin 4 → P) :
    classFormula qs 2 = (psi6 qs).tensor (psi6 qs) := rfl
@[simp] lemma classFormula_three {P : Type u} (qs : Fin 4 → P) :
    classFormula qs 3 = .top := rfl

/-- Monotonicity chain $\bot \Rightarrow \psi \Rightarrow \psi \otimes \psi \Rightarrow \top$
across all states on `sixWorldModel`. -/
theorem supports_classFormula_mono {P : Type u} {qs : Fin 4 → P} {i j : Fin 4} (hij : i ≤ j)
    (t : Set (sixWorldModel.{u, w} qs).World) :
    (classFormula qs i).Supports (sixWorldModel qs) t →
      (classFormula qs j).Supports (sixWorldModel qs) t := by
  intro hi
  have h01 : (classFormula qs 0).Supports (sixWorldModel qs) t →
      (classFormula qs 1).Supports (sixWorldModel qs) t := by
    intro hbot; change t = ∅ at hbot; rw [hbot]; exact PLTensorFormula.Supports.empty _ _
  have h12 : (classFormula qs 1).Supports (sixWorldModel qs) t →
      (classFormula qs 2).Supports (sixWorldModel qs) t := fun hψ ↦ by
    change (psi6 qs |>.tensor (psi6 qs)).Supports (sixWorldModel qs) t
    rw [PLTensorFormula.supports_tensor_iff_union]
    exact ⟨t, ∅, Set.union_empty t, hψ, PLTensorFormula.Supports.empty _ _⟩
  have h23 : (classFormula qs 2).Supports (sixWorldModel qs) t →
      (classFormula qs 3).Supports (sixWorldModel qs) t := fun _ ↦
    (PLTensorFormula.supports_top _ _).mpr trivial
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | exact hi
    | exact h01 hi
    | exact h12 (h01 hi)
    | exact h23 (h12 (h01 hi))
    | exact h12 hi
    | exact h23 (h12 hi)
    | exact h23 hi

private lemma relEquivOn_class_and {P : Type u} {qs : Fin 4 → P} (i j : Fin 4) :
    ((classFormula qs i).and (classFormula qs j)).RelEquivOn (sixWorldModel.{u, w} qs) Set.univ
      (classFormula qs (min i j)) := by
  intro t _
  rcases le_total i j with hij | hji
  · rw [min_eq_left hij, PLTensorFormula.supports_and]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, supports_classFormula_mono hij t h⟩⟩
  · rw [min_eq_right hji, PLTensorFormula.supports_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨supports_classFormula_mono hji t h, h⟩⟩

private lemma relEquivOn_class_or {P : Type u} {qs : Fin 4 → P} (i j : Fin 4) :
    ((classFormula qs i).or (classFormula qs j)).RelEquivOn (sixWorldModel.{u, w} qs) Set.univ
      (classFormula qs (max i j)) := by
  intro t _
  rcases le_total i j with hij | hji
  · rw [max_eq_right hij, PLTensorFormula.supports_or]
    exact ⟨fun h ↦ h.elim (supports_classFormula_mono hij t) id, Or.inr⟩
  · rw [max_eq_left hji, PLTensorFormula.supports_or]
    exact ⟨fun h ↦ h.elim id (supports_classFormula_mono hji t), Or.inl⟩

private lemma relEquivOn_psi6_tensor_psi6_tensor_psi6 {P : Type u} (qs : Fin 4 → P) :
    ((psi6 qs).tensor ((psi6 qs).tensor (psi6 qs))).RelEquivOn (sixWorldModel.{u, w} qs) Set.univ
      .top := by
  intro t _
  rw [PLTensorFormula.supports_top, iff_true, PLTensorFormula.supports_tensor_iff_union]
  let t₀ : Set World6.{w} := {w ∈ t | w.down.1.1 = 0}
  let t₁ : Set World6.{w} := {w ∈ t | w.down.1.1 = 1}
  let t₂ : Set World6.{w} := {w ∈ t | w.down.1.1 = 2}
  have ht₀ : (psi6 qs).Supports (sixWorldModel qs) t₀ :=
    Or.inl fun w hw ↦ ⟨0, rfl, Or.inl hw.2.symm⟩
  have ht₁ : (psi6 qs).Supports (sixWorldModel qs) t₁ :=
    Or.inr (Or.inl fun w hw ↦ ⟨1, rfl, Or.inl hw.2.symm⟩)
  have ht₂ : (psi6 qs).Supports (sixWorldModel qs) t₂ :=
    Or.inr (Or.inr (Or.inl fun w hw ↦ ⟨2, rfl, Or.inl hw.2.symm⟩))
  refine ⟨t₀, t₁ ∪ t₂, Set.Subset.antisymm
      (Set.union_subset (fun _ hw ↦ hw.1) (Set.union_subset (fun _ hw ↦ hw.1) (fun _ hw ↦ hw.1)))
      fun w hw ↦ ?_,
    ht₀, ?_⟩
  · rcases world6_mem_cases w with h0 | h1 | h2
    · exact Or.inl ⟨hw, h0⟩
    · exact Or.inr (Or.inl ⟨hw, h1⟩)
    · exact Or.inr (Or.inr ⟨hw, h2⟩)
  · rw [PLTensorFormula.supports_tensor_iff_union]
    exact ⟨t₁, t₂, rfl, ht₁, ht₂⟩

private lemma relEquivOn_class_tensor {P : Type u} {qs : Fin 4 → P} (i j : Fin 4) :
    ∃ m : Fin 4, ((classFormula qs i).tensor (classFormula qs j)).RelEquivOn
      (sixWorldModel.{u, w} qs) Set.univ (classFormula qs m) := by
  have hsymm : ∀ (α β : PLTensorFormula P) t,
      (α.tensor β).Supports (sixWorldModel.{u, w} qs) t ↔
        (β.tensor α).Supports (sixWorldModel.{u, w} qs) t := fun α β t ↦ by
    simp only [PLTensorFormula.supports_tensor_iff_union]
    exact ⟨fun ⟨u, v, huv, hu, hv⟩ ↦ ⟨v, u, Set.union_comm u v ▸ huv, hv, hu⟩,
      fun ⟨v, u, hvu, hv, hu⟩ ↦ ⟨u, v, Set.union_comm v u ▸ hvu, hu, hv⟩⟩
  have hbot : ∀ γ : PLTensorFormula P,
      (PLTensorFormula.bot.tensor γ).RelEquivOn (sixWorldModel.{u, w} qs) Set.univ γ := by
    intro γ t _
    rw [PLTensorFormula.supports_tensor_iff_union]
    refine ⟨fun ⟨u, v, huv, hu, hv⟩ ↦ ?_, fun hγ ↦ ?_⟩
    · rw [PLTensorFormula.supports_bot] at hu
      subst hu; rw [Set.empty_union] at huv; rw [← huv]; exact hv
    · exact ⟨∅, t, Set.empty_union t, rfl, hγ⟩
  have htop : ∀ γ : PLTensorFormula P,
      (PLTensorFormula.top.tensor γ).RelEquivOn (sixWorldModel.{u, w} qs) Set.univ .top := by
    intro γ t _
    rw [PLTensorFormula.supports_top, iff_true, PLTensorFormula.supports_tensor_iff_union]
    exact ⟨t, ∅, Set.union_empty t, (PLTensorFormula.supports_top _ _).mpr trivial,
      PLTensorFormula.Supports.empty _ _⟩
  fin_cases i <;> fin_cases j
  · exact ⟨0, hbot _⟩
  · exact ⟨1, hbot _⟩
  · exact ⟨2, hbot _⟩
  · exact ⟨3, hbot _⟩
  · exact ⟨1, fun t ht ↦ (hsymm _ _ t).trans (hbot _ t ht)⟩
  · exact ⟨2, PLTensorFormula.RelEquivOn.refl _⟩
  · exact ⟨3, relEquivOn_psi6_tensor_psi6_tensor_psi6 qs⟩
  · exact ⟨3, fun t ht ↦ (hsymm _ _ t).trans (htop _ t ht)⟩
  · exact ⟨2, fun t ht ↦ (hsymm _ _ t).trans (hbot _ t ht)⟩
  · exact ⟨3, fun t ht ↦ (hsymm _ _ t).trans (relEquivOn_psi6_tensor_psi6_tensor_psi6 qs t ht)⟩
  · refine ⟨3, fun t _ ↦ ?_⟩
    rw [classFormula_three, PLTensorFormula.supports_top, iff_true,
      PLTensorFormula.supports_tensor_iff_union]
    have h12 := (relEquivOn_psi6_tensor_psi6_tensor_psi6 qs t (Set.subset_univ t)).mpr
      ((PLTensorFormula.supports_top _ _).mpr trivial)
    rw [PLTensorFormula.supports_tensor_iff_union] at h12
    rcases h12 with ⟨u, v, huv, hu, hv⟩
    exact ⟨u, v, huv, supports_classFormula_mono (qs := qs) (i := 1) (j := 2) (by decide) u hu, hv⟩
  · exact ⟨3, fun t ht ↦ (hsymm _ _ t).trans (htop _ t ht)⟩
  · exact ⟨3, htop _⟩
  · exact ⟨3, htop _⟩
  · exact ⟨3, htop _⟩
  · exact ⟨3, htop _⟩

private lemma relEquivOn_psi6_imp_bot {P : Type u} (qs : Fin 4 → P) :
    ((psi6 qs).imp .bot).RelEquivOn (sixWorldModel.{u, w} qs) Set.univ .bot := by
  intro t _
  rw [PLTensorFormula.supports_imp, PLTensorFormula.supports_bot]
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_,
    fun ht u hu _ ↦ Set.subset_empty_iff.mp (ht ▸ hu)⟩
  exact Set.singleton_ne_empty w
    (h {w} (Set.singleton_subset_iff.mpr hw) (supports_psi6_singleton qs w))

private lemma relEquivOn_psi6_tensor_imp_psi6 {P : Type u} {qs : Fin 4 → P}
    (hinj : Function.Injective qs) :
    (((psi6 qs).tensor (psi6 qs)).imp (psi6 qs)).RelEquivOn
      (sixWorldModel.{u, w} qs) Set.univ (psi6 qs) := by
  intro t _
  rw [PLTensorFormula.supports_imp]
  refine ⟨fun h ↦ ?_, fun ht u hu _ ↦ ht.anti hu⟩
  by_contra hnot
  have hne : t.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; subst hemp
    exact hnot (PLTensorFormula.Supports.empty _ _)
  obtain ⟨w₁, hw₁⟩ := hne
  let k₁ : Fin 4 := w₁.down.1.1
  let k₂ : Fin 4 := w₁.down.1.2
  have hk₁_fail : ∃ w₂ ∈ t, ¬ (k₁ = w₂.down.1.1 ∨ k₁ = w₂.down.1.2) := by
    by_contra hall; push Not at hall
    exact hnot ((supports_psi6_iff hinj t).mpr ⟨k₁, hall⟩)
  have hk₂_fail : ∃ w₃ ∈ t, ¬ (k₂ = w₃.down.1.1 ∨ k₂ = w₃.down.1.2) := by
    by_contra hall; push Not at hall
    exact hnot ((supports_psi6_iff hinj t).mpr ⟨k₂, hall⟩)
  obtain ⟨w₂, hw₂, hnot₁⟩ := hk₁_fail
  obtain ⟨w₃, hw₃, hnot₂⟩ := hk₂_fail
  by_cases hshare : k₁ = w₃.down.1.1 ∨ k₁ = w₃.down.1.2
  · let u : Set (sixWorldModel.{u, w} qs).World := {w₁, w₂, w₃}
    have hus : u ⊆ t := fun x hx ↦ by
      rcases hx with rfl | rfl | rfl
      exacts [hw₁, hw₂, hw₃]
    have h13 : (psi6 qs).Supports (sixWorldModel qs) {w₁, w₃} :=
      (supports_psi6_iff hinj _).mpr ⟨k₁, fun x hx ↦ by
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact hshare⟩
    have hutens : ((psi6 qs).tensor (psi6 qs)).Supports (sixWorldModel qs) u := by
      rw [PLTensorFormula.supports_tensor_iff_union]
      refine ⟨{w₁, w₃}, {w₂}, ?_, h13, supports_psi6_singleton qs w₂⟩
      ext x; change (x = w₁ ∨ x = w₃) ∨ x = w₂ ↔ x = w₁ ∨ x = w₂ ∨ x = w₃; tauto
    obtain ⟨k, hk⟩ := (supports_psi6_iff hinj u).mp (h u hus hutens)
    have hkw₁ := hk w₁ (Or.inl rfl)
    rcases hkw₁ with hk_eq | hk_eq
    · have hsub := hk w₂ (Or.inr (Or.inl rfl))
      rw [hk_eq] at hsub
      exact hnot₁ hsub
    · have hsub := hk w₃ (Or.inr (Or.inr rfl))
      rw [hk_eq] at hsub
      exact hnot₂ hsub
  · let u : Set (sixWorldModel.{u, w} qs).World := {w₁, w₃}
    have hus : u ⊆ t := fun x hx ↦ by
      rcases hx with rfl | rfl
      exacts [hw₁, hw₃]
    have hutens : ((psi6 qs).tensor (psi6 qs)).Supports (sixWorldModel qs) u := by
      rw [PLTensorFormula.supports_tensor_iff_union]
      exact ⟨{w₁}, {w₃}, rfl, supports_psi6_singleton qs w₁, supports_psi6_singleton qs w₃⟩
    obtain ⟨k, hk⟩ := (supports_psi6_iff hinj u).mp (h u hus hutens)
    rcases hk w₁ (Or.inl rfl) with hk_eq | hk_eq
    · have hsub := hk w₃ (Or.inr rfl)
      rw [hk_eq] at hsub
      exact hshare hsub
    · have hsub := hk w₃ (Or.inr rfl)
      rw [hk_eq] at hsub
      exact hnot₂ hsub

private lemma relEquivOn_class_imp {P : Type u} {qs : Fin 4 → P}
    (hinj : Function.Injective qs) (i j : Fin 4) :
    ∃ m : Fin 4, ((classFormula qs i).imp (classFormula qs j)).RelEquivOn
      (sixWorldModel.{u, w} qs) Set.univ (classFormula qs m) := by
  by_cases hij : i ≤ j
  · refine ⟨3, fun t _ ↦ ?_⟩
    rw [classFormula_three, PLTensorFormula.supports_top, iff_true, PLTensorFormula.supports_imp]
    exact fun u _ hu ↦ supports_classFormula_mono hij u hu
  · have htop_imp : ∀ γ : PLTensorFormula P,
        (PLTensorFormula.top.imp γ).RelEquivOn (sixWorldModel.{u, w} qs) Set.univ γ := by
      intro γ t _
      rw [PLTensorFormula.supports_imp]
      exact ⟨fun h ↦ h t Set.Subset.rfl ((PLTensorFormula.supports_top _ _).mpr trivial),
        fun hγ u hu _ ↦ hγ.anti hu⟩
    fin_cases i <;> fin_cases j <;> (try exact absurd (by decide) hij) <;> dsimp only
    · exact ⟨0, relEquivOn_psi6_imp_bot qs⟩
    · refine ⟨0, fun t _ ↦ ?_⟩
      change ((classFormula qs 2).imp (classFormula qs 0)).Supports (sixWorldModel qs) t ↔
        (classFormula qs 0).Supports (sixWorldModel qs) t
      rw [classFormula_two, classFormula_zero, PLTensorFormula.supports_imp,
        PLTensorFormula.supports_bot]
      exact ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦
          Set.singleton_ne_empty w (h {w} (Set.singleton_subset_iff.mpr hw)
            (supports_classFormula_mono (qs := qs) (i := 1) (j := 2) (by decide) {w}
              (supports_psi6_singleton qs w))),
        fun ht u hu _ ↦ Set.subset_empty_iff.mp (ht ▸ hu)⟩
    · exact ⟨1, relEquivOn_psi6_tensor_imp_psi6 hinj⟩
    · refine ⟨0, fun t _ ↦ ?_⟩
      change ((classFormula qs 3).imp (classFormula qs 0)).Supports (sixWorldModel qs) t ↔
        (classFormula qs 0).Supports (sixWorldModel qs) t
      rw [classFormula_three, classFormula_zero, PLTensorFormula.supports_imp,
        PLTensorFormula.supports_bot]
      exact ⟨fun h ↦ h t Set.Subset.rfl ((PLTensorFormula.supports_top _ _).mpr trivial),
        fun ht u hu _ ↦ Set.subset_empty_iff.mp (ht ▸ hu)⟩
    · exact ⟨1, htop_imp _⟩
    · exact ⟨2, htop_imp _⟩

/-- **Lemma (`lem.T23`)**: For any $\mathbf{PL}^\otimes$-context $\varphi$ avoiding the four
atoms `qs 0, qs 1, qs 2, qs 3`, substituting $\psi = q_0 \lor q_1 \lor q_2 \lor q_3$ for $p_0$
yields a formula equivalent relativized to `Set.univ` in `sixWorldModel qs` to one of
$\bot, \psi, \psi \otimes \psi, \top$. -/
theorem relEquivOn_substSingle_of_notMem {P : Type u} {qs : Fin 4 → P}
    (hinj : Function.Injective qs) (p₀ : P) {φ : PLTensorFormula P}
    (hnot : ∀ k : Fin 4, qs k ∉ φ.varSet) :
    ∃ m : Fin 4, (PLTensorFormula.substSingle p₀ (psi6 qs) φ).RelEquivOn
      (sixWorldModel.{u, w} qs) Set.univ (classFormula qs m) := by
  induction φ with
  | var r =>
    by_cases hrp : r = p₀
    · subst hrp; rw [PLTensorFormula.substSingle_var_self]
      exact ⟨1, PLTensorFormula.RelEquivOn.refl _⟩
    · rw [PLTensorFormula.substSingle_var_of_ne hrp]
      refine ⟨0, fun t _ ↦ ?_⟩
      have hne : ∀ k : Fin 4, r ≠ qs k := fun k heq ↦ hnot k (by simp [heq])
      rw [PLTensorFormula.supports_var, sixWorldModel_val_of_notMem hne,
        classFormula_zero, PLTensorFormula.supports_bot, Set.eq_empty_iff_forall_notMem]
      exact Iff.rfl
  | bot => exact ⟨0, PLTensorFormula.RelEquivOn.refl _⟩
  | and α β ih₁ ih₂ =>
    have h₁ : ∀ k : Fin 4, qs k ∉ α.varSet := fun k h ↦ hnot k (Or.inl h)
    have h₂ : ∀ k : Fin 4, qs k ∉ β.varSet := fun k h ↦ hnot k (Or.inr h)
    obtain ⟨m₁, hm₁⟩ := ih₁ h₁; obtain ⟨m₂, hm₂⟩ := ih₂ h₂
    rw [PLTensorFormula.substSingle_and]
    exact ⟨min m₁ m₂, (hm₁.and hm₂).trans (relEquivOn_class_and m₁ m₂)⟩
  | or α β ih₁ ih₂ =>
    have h₁ : ∀ k : Fin 4, qs k ∉ α.varSet := fun k h ↦ hnot k (Or.inl h)
    have h₂ : ∀ k : Fin 4, qs k ∉ β.varSet := fun k h ↦ hnot k (Or.inr h)
    obtain ⟨m₁, hm₁⟩ := ih₁ h₁; obtain ⟨m₂, hm₂⟩ := ih₂ h₂
    rw [PLTensorFormula.substSingle_or]
    exact ⟨max m₁ m₂, (hm₁.or hm₂).trans (relEquivOn_class_or m₁ m₂)⟩
  | imp α β ih₁ ih₂ =>
    have h₁ : ∀ k : Fin 4, qs k ∉ α.varSet := fun k h ↦ hnot k (Or.inl h)
    have h₂ : ∀ k : Fin 4, qs k ∉ β.varSet := fun k h ↦ hnot k (Or.inr h)
    obtain ⟨m₁, hm₁⟩ := ih₁ h₁; obtain ⟨m₂, hm₂⟩ := ih₂ h₂
    obtain ⟨m, hm⟩ := relEquivOn_class_imp hinj m₁ m₂
    rw [PLTensorFormula.substSingle_imp]
    exact ⟨m, (hm₁.imp hm₂).trans hm⟩
  | tensor α β ih₁ ih₂ =>
    have h₁ : ∀ k : Fin 4, qs k ∉ α.varSet := fun k h ↦ hnot k (Or.inl h)
    have h₂ : ∀ k : Fin 4, qs k ∉ β.varSet := fun k h ↦ hnot k (Or.inr h)
    obtain ⟨m₁, hm₁⟩ := ih₁ h₁; obtain ⟨m₂, hm₂⟩ := ih₂ h₂
    obtain ⟨m, hm⟩ := relEquivOn_class_tensor m₁ m₂
    rw [PLTensorFormula.substSingle_tensor]
    exact ⟨m, (hm₁.tensor hm₂).trans hm⟩

end LemmaT23

/-! ### Non-Definability of $\otimes_3^2$ and Main Classification Theorem (`thm.definegt`) -/

section Classification

private lemma genTensor32_not_relEquivOn_class {P : Type u} {qs : Fin 4 → P}
    (hinj : Function.Injective qs) (m : Fin 4) :
    ¬ (PLGenTensorFormula.genTensor 3 2 (by decide) (by decide) (by decide)
        (fun _ ↦ (psi6 qs).toPLGenTensor)).RelEquivOn
      (sixWorldModel.{u, w} qs) Set.univ (classFormula qs m).toPLGenTensor := by
  intro heq
  let w01 : (sixWorldModel.{u, w} qs).World := wPair 0 1 (by decide)
  let w02 : (sixWorldModel.{u, w} qs).World := wPair 0 2 (by decide)
  let w12 : (sixWorldModel.{u, w} qs).World := wPair 1 2 (by decide)
  let w23 : (sixWorldModel.{u, w} qs).World := wPair 2 3 (by decide)
  have hgt_w01 : (PLGenTensorFormula.genTensor 3 2 (by decide) (by decide) (by decide)
      (fun _ ↦ (psi6 qs).toPLGenTensor)).Supports (sixWorldModel.{u, w} qs) {w01} := by
    rw [PLGenTensorFormula.supports_genTensor]
    refine ⟨![{w01}, {w01}, (∅ : Set (sixWorldModel.{u, w} qs).World)],
      fun i ↦ by fin_cases i <;> simp, fun i ↦ ?_, fun w hw ↦ ?_⟩
    · fin_cases i
      · exact (PLTensorFormula.supports_toPLGenTensor_iff _ _ _).mpr
          (supports_psi6_singleton qs w01)
      · exact (PLTensorFormula.supports_toPLGenTensor_iff _ _ _).mpr
          (supports_psi6_singleton qs w01)
      · exact PLGenTensorFormula.Supports.empty _ _
    · rcases Set.mem_singleton_iff.mp hw with rfl
      have hsub : ({0, 1} : Set (Fin 3)) ⊆
          {i : Fin 3 | w01 ∈ ![{w01}, {w01}, (∅ : Set (sixWorldModel.{u, w} qs).World)] i} := by
        intro i hi; rcases hi with rfl | rfl <;> simp
      have hcard : ({0, 1} : Set (Fin 3)).ncard = 2 := by
        rw [Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
      exact hcard.symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
  have hgt_tri : (PLGenTensorFormula.genTensor 3 2 (by decide) (by decide) (by decide)
      (fun _ ↦ (psi6 qs).toPLGenTensor)).Supports (sixWorldModel.{u, w} qs) {w01, w02, w12} := by
    rw [PLGenTensorFormula.supports_genTensor]
    let t0 : Set (sixWorldModel.{u, w} qs).World := {w01, w02}
    let t1 : Set (sixWorldModel.{u, w} qs).World := {w01, w12}
    let t2 : Set (sixWorldModel.{u, w} qs).World := {w02, w12}
    have ht0 : (psi6 qs).Supports (sixWorldModel qs) t0 :=
      (supports_psi6_iff hinj t0).mpr
        ⟨0, fun w hw ↦ by rcases hw with rfl | rfl <;> exact Or.inl rfl⟩
    have ht1 : (psi6 qs).Supports (sixWorldModel qs) t1 :=
      (supports_psi6_iff hinj t1).mpr ⟨1, fun w hw ↦ by
        rcases hw with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl⟩
    have ht2 : (psi6 qs).Supports (sixWorldModel qs) t2 :=
      (supports_psi6_iff hinj t2).mpr
        ⟨2, fun w hw ↦ by rcases hw with rfl | rfl <;> exact Or.inr rfl⟩
    refine ⟨![t0, t1, t2], fun i w hw ↦ ?_, fun i ↦ ?_, fun w hw ↦ ?_⟩
    · fin_cases i <;> rcases hw with rfl | rfl <;> simp
    · fin_cases i <;> rw [PLTensorFormula.supports_toPLGenTensor_iff]
      exacts [ht0, ht1, ht2]
    · rcases hw with rfl | rfl | rfl
      · have hs : ({0, 1} : Set (Fin 3)) ⊆ {i : Fin 3 | w01 ∈ ![t0, t1, t2] i} := by
          intro i hi; rcases hi with rfl | rfl <;> simp [t0, t1]
        have hc : ({0, 1} : Set (Fin 3)).ncard = 2 := by
          rw [Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
        exact hc.symm.trans_le (Set.ncard_le_ncard hs (Set.toFinite _))
      · have hs : ({0, 2} : Set (Fin 3)) ⊆ {i : Fin 3 | w02 ∈ ![t0, t1, t2] i} := by
          intro i hi; rcases hi with rfl | rfl <;> simp [t0, t2]
        have hc : ({0, 2} : Set (Fin 3)).ncard = 2 := by
          rw [Set.ncard_pair (by decide : (0 : Fin 3) ≠ 2)]
        exact hc.symm.trans_le (Set.ncard_le_ncard hs (Set.toFinite _))
      · have hs : ({1, 2} : Set (Fin 3)) ⊆ {i : Fin 3 | w12 ∈ ![t0, t1, t2] i} := by
          intro i hi; rcases hi with rfl | rfl <;> simp [t1, t2]
        have hc : ({1, 2} : Set (Fin 3)).ncard = 2 := by
          rw [Set.ncard_pair (by decide : (1 : Fin 3) ≠ 2)]
        exact hc.symm.trans_le (Set.ncard_le_ncard hs (Set.toFinite _))
  have hgt_disj : ¬ (PLGenTensorFormula.genTensor 3 2 (by decide) (by decide) (by decide)
      (fun _ ↦ (psi6 qs).toPLGenTensor)).Supports (sixWorldModel.{u, w} qs) {w01, w23} := by
    rw [PLGenTensorFormula.supports_genTensor]
    rintro ⟨ts, _, hsupp, hcov⟩
    let A : Set (Fin 3) := {i : Fin 3 | w01 ∈ ts i}
    let B : Set (Fin 3) := {i : Fin 3 | w23 ∈ ts i}
    have hdisj : A ∩ B = ∅ := by
      ext i; refine ⟨fun ⟨hiA, hiB⟩ ↦ ?_, False.elim⟩
      have hsi : (psi6 qs).Supports (sixWorldModel qs) (ts i) :=
        (PLTensorFormula.supports_toPLGenTensor_iff _ _ _).mp (hsupp i)
      obtain ⟨k, hk⟩ := (supports_psi6_iff hinj (ts i)).mp hsi
      have h01 := hk w01 hiA; have h23 := hk w23 hiB
      fin_cases k <;> simp [w01, w23, wPair] at h01 h23
    have hsum : A.ncard + B.ncard = (A ∪ B).ncard := by
      rw [← Set.ncard_union_add_ncard_inter A B (Set.toFinite A) (Set.toFinite B), hdisj,
        Set.ncard_empty, add_zero]
    have hAB : (A ∪ B).ncard ≤ 3 := by
      calc (A ∪ B).ncard ≤ (Set.univ : Set (Fin 3)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = 3 := by rw [Set.ncard_univ, Nat.card_fin]
    have hA : 2 ≤ A.ncard := hcov w01 (Or.inl rfl)
    have hB : 2 ≤ B.ncard := hcov w23 (Or.inr rfl)
    omega
  fin_cases m <;> dsimp only at heq
  · have hbot : ((classFormula qs 0).toPLGenTensor).Supports (sixWorldModel qs) {w01} :=
      (heq {w01} (Set.subset_univ _)).mp hgt_w01
    rw [classFormula_zero, PLTensorFormula.supports_toPLGenTensor_iff,
      PLTensorFormula.supports_bot] at hbot
    exact Set.singleton_ne_empty w01 hbot
  · have hpsi : ((classFormula qs 1).toPLGenTensor).Supports
        (sixWorldModel qs) {w01, w02, w12} :=
      (heq {w01, w02, w12} (Set.subset_univ _)).mp hgt_tri
    rw [classFormula_one, PLTensorFormula.supports_toPLGenTensor_iff,
      supports_psi6_iff hinj] at hpsi
    obtain ⟨k, hk⟩ := hpsi
    have h01 := hk w01 (Or.inl rfl)
    have h02 := hk w02 (Or.inr (Or.inl rfl))
    have h12 := hk w12 (Or.inr (Or.inr rfl))
    fin_cases k <;> simp [w01, w02, w12, wPair] at h01 h02 h12
  · have htens : ((classFormula qs 2).toPLGenTensor).Supports (sixWorldModel qs) {w01, w23} := by
      rw [classFormula_two, PLTensorFormula.supports_toPLGenTensor_iff,
        supports_psi6_tensor_self_iff hinj]
      refine ⟨0, 2, fun w hw ↦ ?_⟩
      rcases hw with rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
    exact hgt_disj ((heq {w01, w23} (Set.subset_univ _)).mpr htens)
  · have htop : ((classFormula qs 3).toPLGenTensor).Supports (sixWorldModel qs) {w01, w23} := by
      rw [classFormula_three, PLTensorFormula.supports_toPLGenTensor_iff,
        PLTensorFormula.supports_top]; trivial
    exact hgt_disj ((heq {w01, w23} (Set.subset_univ _)).mpr htop)

private lemma freshFinVars_injective {P : Type u} [Infinite P] (L : List P) (n : ℕ) :
    Function.Injective (PALKhPiGenFormula.freshFinVars L n) := fun i j hij ↦
  Fin.ext (by simpa using congrArg Fin.val ((List.nodup_iff_injective_get.mp
    (PALKhPiGenFormula.freshVarList_prop L n).2.1) hij))

private lemma freshFinVars_notMem {P : Type u} [Infinite P] (L : List P) (n : ℕ) (i : Fin n) :
    PALKhPiGenFormula.freshFinVars L n i ∉ L :=
  (PALKhPiGenFormula.freshVarList_prop L n).2.2 _ (List.get_mem _ _)

/-- **Lemma (Section 5.3)**: $\otimes_3^2$ is not uniformly definable in $\mathbf{InqL}^\otimes$
over infinite propositional atom vocabularies. -/
theorem not_isUniformlyDefinable_three_two (P : Type u) [Infinite P] :
    ¬ IsUniformlyDefinableInPLTensor.{u, w} P 3 2 (by decide) (by decide) (by decide) := by
  classical
  rintro ⟨ps3, ζ, hinj3, hdef⟩
  let p₀ : P := freshVar ζ.varList
  have hp₀ : p₀ ∉ ζ.varSet :=
    fun hm ↦ freshVar_notMem ζ.varList (PLTensorFormula.mem_varList_iff.mpr hm)
  let qs : Fin 4 → P := PALKhPiGenFormula.freshFinVars (p₀ :: ζ.varList) 4
  have hinj4 : Function.Injective qs := freshFinVars_injective (p₀ :: ζ.varList) 4
  let ζ' : PLTensorFormula P := ζ.substFin ps3 (fun _ ↦ .var p₀)
  have hnot : ∀ k : Fin 4, qs k ∉ ζ'.varSet := fun k hmem ↦ by
    have hsub := PLTensorFormula.varSet_substFin_const_var_subset ps3 p₀ ζ hmem
    rcases Set.mem_insert_iff.mp hsub with heq | hζ
    · have hp0 : qs k ∈ p₀ :: ζ.varList := by rw [heq]; exact List.mem_cons_self
      exact freshFinVars_notMem (p₀ :: ζ.varList) 4 k hp0
    · exact freshFinVars_notMem (p₀ :: ζ.varList) 4 k
        (List.mem_cons_of_mem _ (PLTensorFormula.mem_varList_iff.mpr hζ))
  obtain ⟨m, hm⟩ := relEquivOn_substSingle_of_notMem.{u, w} hinj4 p₀ hnot
  have hsubst : PLTensorFormula.substSingle p₀ (psi6 qs) ζ' =
      ζ.substFin ps3 (fun _ ↦ psi6 qs) :=
    PLTensorFormula.substSingle_substFin_const_var hinj3 hp₀ (psi6 qs)
  have hrel : (PLGenTensorFormula.genTensor 3 2 (by decide) (by decide) (by decide)
      (fun _ ↦ (psi6 qs).toPLGenTensor)).RelEquivOn
      (sixWorldModel.{u, w} qs) Set.univ (classFormula qs m).toPLGenTensor := by
    intro t ht
    have h1 := hdef (fun _ ↦ psi6 qs) (sixWorldModel.{u, w} qs) t
    have h2 := hm t ht
    rw [hsubst] at h2
    exact h1.trans (h2.trans (PLTensorFormula.supports_toPLGenTensor_iff _ _ _).symm)
  exact genTensor32_not_relEquivOn_class hinj4 m hrel

private lemma supports_genTensor_one_iff_finTensor {P : Type u} (M : EpistemicModel.{u, w} P) :
    ∀ (n : ℕ) (hn : 2 ≤ n) (χs : Fin n → PLTensorFormula P) (s : Set M.World),
      (PLGenTensorFormula.genTensor n 1 hn le_rfl (by omega)
        fun i ↦ (χs i).toPLGenTensor).Supports M s ↔
        (PLTensorFormula.finTensor χs).Supports M s
  | 0, hn, _, _ => by omega
  | 1, hn, _, _ => by omega
  | 2, _, χs, s => by
    rw [PLTensorFormula.finTensor_two, PLTensorFormula.supports_tensor,
      PLGenTensorFormula.supports_genTensor_one_iff]
    refine ⟨fun ⟨ts, hsub, hsupp, hcov⟩ ↦
        ⟨ts 0, hsub 0, ts 1, hsub 1,
          (PLTensorFormula.supports_toPLGenTensor_iff M (ts 0) (χs 0)).mp (hsupp 0),
          (PLTensorFormula.supports_toPLGenTensor_iff M (ts 1) (χs 1)).mp (hsupp 1),
          Set.Subset.antisymm (Set.union_subset (hsub 0) (hsub 1)) fun w hw ↦ ?_⟩,
      fun ⟨t, hts, t', ht's, ht, ht', hu⟩ ↦ ⟨![t, t'], fun i ↦ by fin_cases i <;> assumption,
        fun i ↦ by fin_cases i <;> rw [PLTensorFormula.supports_toPLGenTensor_iff] <;> assumption,
        fun w hw ↦ ?_⟩⟩
    · obtain ⟨i, hi⟩ := hcov w hw
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rcases (hu.symm ▸ hw : w ∈ t ∪ t') with hwt | hwt'
      · exact ⟨0, hwt⟩
      · exact ⟨1, hwt'⟩
  | n + 3, _, χs, s => by
    have ih := supports_genTensor_one_iff_finTensor M (n + 2) (by omega) fun i ↦ χs i.castSucc
    rw [PLGenTensorFormula.supports_genTensor_one_split_iff M s (by omega),
      PLGenTensorFormula.supports_tensor_iff, PLTensorFormula.finTensor_succ_succ,
      PLTensorFormula.supports_tensor]
    have hlast : (⟨n + 3 - 1, by omega⟩ : Fin (n + 3)) = Fin.last (n + 2) :=
      Fin.ext (by simp)
    refine exists_congr fun t ↦ and_congr_right fun _ ↦ exists_congr fun t' ↦
      and_congr_right fun _ ↦ and_congr ?_ (and_congr_left fun _ ↦ ?_)
    · change (PLGenTensorFormula.genTensor (n + 2) 1 (by omega) le_rfl (by omega)
          fun i ↦ (χs i.castSucc).toPLGenTensor).Supports M t ↔
        (PLTensorFormula.finTensor fun i ↦ χs i.castSucc).Supports M t
      exact ih t
    · rw [hlast, PLTensorFormula.supports_toPLGenTensor_iff]

/-- Generalized tensor $\otimes_n^1$ ($n \ge 2$) is uniformly definable in
$\mathbf{PL}^\otimes$ by the iterated binary tensor. -/
theorem isUniformlyDefinable_one (P : Type u) [Infinite P] (n : ℕ) (hn : 2 ≤ n) :
    IsUniformlyDefinableInPLTensor.{u, w} P n 1 hn le_rfl (by omega) := by
  let ps := PALKhPiGenFormula.freshFinVars ([] : List P) n
  have hinj := freshFinVars_injective ([] : List P) n
  refine ⟨ps, PLTensorFormula.finTensor fun i ↦ .var (ps i), hinj, fun χs M s ↦ ?_⟩
  rw [PLTensorFormula.substFin_finTensor_var hinj χs]
  exact supports_genTensor_one_iff_finTensor M n hn χs s

/-- Generalized tensor $\otimes_n^n$ ($n \ge 2$) is uniformly definable in
$\mathbf{PL}^\otimes$ by the $n$-ary conjunction. -/
theorem isUniformlyDefinable_self (P : Type u) [Infinite P] (n : ℕ) (hn : 2 ≤ n) :
    IsUniformlyDefinableInPLTensor.{u, w} P n n hn (by omega) le_rfl := by
  let ps := PALKhPiGenFormula.freshFinVars ([] : List P) n
  have hinj := freshFinVars_injective ([] : List P) n
  refine ⟨ps, PLTensorFormula.finAnd fun i ↦ .var (ps i), hinj, fun χs M s ↦ ?_⟩
  rw [PLTensorFormula.substFin_finAnd_var hinj χs, PLTensorFormula.supports_finAnd,
    PLGenTensorFormula.supports_genTensor_self_iff]
  exact forall_congr' fun i ↦ PLTensorFormula.supports_toPLGenTensor_iff M s (χs i)

/-- **Theorem (`thm.definegt`)**: For $n \ge 2$ and $1 \le k \le n$, $\otimes_n^k$ is uniformly
definable in $\mathbf{InqL}^\otimes$ iff $k = 1$ or $k = n$ (assuming `[Infinite P]`). -/
theorem isUniformlyDefinableInPLTensor_iff (P : Type u) [Infinite P] (n k : ℕ)
    (hn : 2 ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n) :
    IsUniformlyDefinableInPLTensor.{u, w} P n k hn hk₁ hk₂ ↔ k = 1 ∨ k = n := by
  refine ⟨fun hdef ↦ ?_, fun hkn ↦ ?_⟩
  · by_contra hnot
    rw [not_or] at hnot
    have hk_low : 2 ≤ k := by omega
    have hk_high : k ≤ n - 1 := by omega
    have hn3 : 3 ≤ n := by omega
    obtain ⟨ps, ζ, hinj, hspec⟩ := hdef
    let ps3 : Fin 3 → P := fun i ↦ ps ⟨i.1, by omega⟩
    have hinj3 : Function.Injective ps3 := fun i j hij ↦
      Fin.ext (by simpa using congrArg Fin.val (hinj hij))
    let ζ3 : PLTensorFormula P := ζ.substFin ps (padPLArgs k (.var (ps ⟨0, by omega⟩))
      (.var (ps ⟨1, by omega⟩)) (.var (ps ⟨2, by omega⟩)))
    refine not_isUniformlyDefinable_three_two.{u, w} P ⟨ps3, ζ3, hinj3, fun χs M s ↦ ?_⟩
    have hcomp : ζ3.substFin ps3 χs = ζ.substFin ps (padPLArgs k (χs 0) (χs 1) (χs 2)) :=
      PLTensorFormula.substFin_padPLArgs hn3 hinj ζ χs
    have hpad := PLGenTensorFormula.supports_genTensor_padGenArgs_iff M s hn hk₁ hk₂
      hk_low hk_high (χs 0).toPLGenTensor (χs 1).toPLGenTensor (χs 2).toPLGenTensor
    have hargs3 : (fun i : Fin 3 ↦ (χs i).toPLGenTensor) =
        ![(χs 0).toPLGenTensor, (χs 1).toPLGenTensor, (χs 2).toPLGenTensor] := by
      funext i; fin_cases i <;> rfl
    have hargsn : PLGenTensorFormula.padGenArgs k (χs 0).toPLGenTensor (χs 1).toPLGenTensor
        (χs 2).toPLGenTensor =
        fun i : Fin n ↦ (padPLArgs k (χs 0) (χs 1) (χs 2) i).toPLGenTensor := by
      funext i; exact (toPLGenTensor_padPLArgs k (χs 0) (χs 1) (χs 2) i).symm
    rw [hargs3, ← hpad, hargsn, hspec (padPLArgs k (χs 0) (χs 1) (χs 2)) M s, ← hcomp]
  · rcases hkn with rfl | hkn
    · exact isUniformlyDefinable_one P n hn
    · cases hkn; exact isUniformlyDefinable_self P _ hn

end Classification

end Papers.arxiv_2203_13970
