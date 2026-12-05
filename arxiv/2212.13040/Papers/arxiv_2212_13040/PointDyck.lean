module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Fang, "Bijective proof of a
   conjecture on unit interval posets", arXiv:2212.13040, https://arxiv.org/abs/2212.13040, DOI:
   https://doi.org/10.46298/dmtcs.10837. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13040.BounceZeta
public import Papers.arxiv_2212_13040.LacToPoset
public import Papers.arxiv_2212_13040.PosetToLac
public import Papers.arxiv_2212_13040.TreePosetBijection

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Point-to-Dyck Bijection (`constr:pointdyck` and `prop:pointdyck-bounce`)

Formalizes the unit-interval-poset-to-Dyck-word map $\varphi : \mathcal{P}_n \to \mathcal{D}_n$
(`constr:pointdyck`), proves independence of the choice of disjoint-shift realization `S`, and
establishes the factorization $\varphi \circ \Xi_{\mathrm{poset}} = \Xi_{\mathrm{bounce}}$ and
bijectivity of $\varphi$ (`prop:pointdyck-bounce`) from Section 4 of Wenjie Fang, *Bijective
proof of a conjecture on unit interval posets* (`arXiv:2212.13040`), using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Realization step list and `constr:pointdyck`**: `pointdyckStepList`, `pointdyckStepList_def`,
  `pointdyckOfRealization`, `pointdyckOfRealization_toList`,
  `realization_sort_union_eq_flatMap`, `pointdyckOfRealization_toList_eq`, `pointdyck`,
  `pointdyck_eq_ofRealization`, `pointdyck_apply_toList`.
- **Link with `lactobounce` and bijectivity (`prop:pointdyck-bounce`)**:
  `bounceChildCounts_posettolac`, `pointdyck_eq_lactobounce_posettolac`,
  `pointdyck_comp_lactoposet`, `pointdyck_eq_comp_lactoposet`, `pointdyckEquiv`,
  `pointdyckEquiv_apply`, `pointdyckEquiv_symm_apply`, `pointdyck_bijective`.
- **Concrete witnesses and source erratum**:
  `pointdyck_unitIntervalPosetThreeOneEdge_toList`,
  `not_shifted_interval_count_eq_bounceChildCounts`,
  `not_shifted_nodeCoord_interval_count_eq_bounceChildCounts`.

## Source correspondence

- `unit-interval-order.tex` (Section 4):
  - `\label{constr:pointdyck}`: `pointdyckStepList`, `pointdyckOfRealization`, `pointdyck`,
    `pointdyck_eq_ofRealization`.
  - `\label{prop:pointdyck-bounce}`: `bounceChildCounts_posettolac`,
    `pointdyck_eq_lactobounce_posettolac`, `pointdyck_comp_lactoposet`,
    `pointdyck_eq_comp_lactoposet`, `pointdyckEquiv`, `pointdyck_bijective`.

## Formalization Notes

- `\label{prop:pointdyck-bounce}` (`unit-interval-order.tex:192`): in 1-indexed notation
  $S = \{x_1 < \cdots < x_n\}$, the proof states that the north steps on $x = k$ ($1 \le k \le
  n - 1$) count elements $x_i \in S$ satisfying $x_{k-1} + 1 < x_i < x_k + 1$, whereas $x_k + 1$
  is the $k$-th east step so the north steps on $x = k$ lie between $x_k + 1$ and $x_{k+1} + 1$
  (and for $k = 1$, $x_0$ is not in $S$). Witnessed at $k = 2$ both on
  `unitIntervalPosetThreeOneEdge` (`x = [0, 3/4, 3/2]`, Dyck word `UUDUDD`) by
  `not_shifted_interval_count_eq_bounceChildCounts` and directly on the `constr:lactoposet`
  starting set `nodeCoord t ∘ bfsEquiv t` of `t = posettolac 3 unitIntervalPosetThreeOneEdge` by
  `not_shifted_nodeCoord_interval_count_eq_bounceChildCounts`.
-/

namespace Papers.arxiv_2212_13040

public section

/-! ### 1. Construction from a Disjoint-Shift Realization (`constr:pointdyck`) -/

section Realization

/-- Step list of `constr:pointdyck` for `x : Fin n → ℝ`, formed by sorting `S ∪ S⁺` where
`S = {x i}` and `S⁺ = {x i + 1}` and mapping `y ∈ S` to `DyckStep.U` and `y ∉ S` to
`DyckStep.D`. -/
noncomputable def pointdyckStepList {n : ℕ} (x : Fin n → ℝ) : List DyckStep :=
  let S : Finset ℝ := Finset.univ.image x
  let Splus : Finset ℝ := Finset.univ.image fun i ↦ x i + 1
  ((S ∪ Splus).sort (· ≤ ·)).map fun y ↦ if y ∈ S then DyckStep.U else DyckStep.D

/-- Definitional expansion of `pointdyckStepList`. -/
theorem pointdyckStepList_def {n : ℕ} (x : Fin n → ℝ) :
    pointdyckStepList x =
      let S : Finset ℝ := Finset.univ.image x
      let Splus : Finset ℝ := Finset.univ.image fun i ↦ x i + 1
      ((S ∪ Splus).sort (· ≤ ·)).map fun y ↦ if y ∈ S then DyckStep.U else DyckStep.D := by
  rw [pointdyckStepList]

private lemma map_eq_replicate_of_forall {α β : Type*} (l : List α) (f : α → β) (c : β)
    (h : ∀ y ∈ l, f y = c) : l.map f = List.replicate l.length c := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ,
      h a List.mem_cons_self, ih fun y hy ↦ h y (List.mem_cons_of_mem a hy)]

private lemma pointdyckStepList_perm {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (hdisj : ∀ i j, x i + 1 ≠ x j) :
    (pointdyckStepList x).Perm
      (List.replicate n DyckStep.U ++ List.replicate n DyckStep.D) := by
  rw [pointdyckStepList_def]
  dsimp only
  let S : Finset ℝ := Finset.univ.image x
  let Splus : Finset ℝ := Finset.univ.image fun i ↦ x i + 1
  let f : ℝ → DyckStep := fun y ↦ if y ∈ S then DyckStep.U else DyckStep.D
  have hdisj_fin : Disjoint S Splus := by
    rw [Finset.disjoint_left]
    intro y hyS hySp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyS
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hySp
    exact hdisj i j hi
  have hnodup : (S.sort (· ≤ ·) ++ Splus.sort (· ≤ ·)).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun a ha b hb hab ↦ ?_⟩
    exact Finset.disjoint_left.mp hdisj_fin ((Finset.mem_sort _).mp ha)
      (hab ▸ (Finset.mem_sort _).mp hb)
  have hperm_ys : ((S ∪ Splus).sort (· ≤ ·)).Perm (S.sort (· ≤ ·) ++ Splus.sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnodup).mpr fun y ↦ ?_
    simp only [Finset.mem_sort, Finset.mem_union, List.mem_append]
  have hmap_S : (S.sort (· ≤ ·)).map f = List.replicate n DyckStep.U := by
    have hlen : (S.sort (· ≤ ·)).length = n := by
      rw [Finset.length_sort, Finset.card_image_of_injective _ hx.injective, Finset.card_fin]
    rw [← hlen]
    refine map_eq_replicate_of_forall _ f DyckStep.U fun y hy ↦ ?_
    exact ite_eq_left_iff.mpr fun h ↦ absurd ((Finset.mem_sort _).mp hy) h
  have hmap_Sp : (Splus.sort (· ≤ ·)).map f = List.replicate n DyckStep.D := by
    have hinj : Function.Injective (fun i : Fin n ↦ x i + 1) := fun i j h ↦
      hx.injective (by linarith)
    have hlen : (Splus.sort (· ≤ ·)).length = n := by
      rw [Finset.length_sort, Finset.card_image_of_injective _ hinj, Finset.card_fin]
    rw [← hlen]
    refine map_eq_replicate_of_forall _ f DyckStep.D fun y hy ↦ ?_
    have hySp : y ∈ Splus := (Finset.mem_sort _).mp hy
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.disjoint_right.mp hdisj_fin hySp)
  have hperm_map := hperm_ys.map f
  rwa [List.map_append, hmap_S, hmap_Sp] at hperm_map

private lemma pointdyckStepList_count_U_eq {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (hdisj : ∀ i j, x i + 1 ≠ x j) : (pointdyckStepList x).count DyckStep.U = n := by
  rw [(pointdyckStepList_perm x hx hdisj).count_eq, List.count_append]
  simp [List.count_replicate]

private lemma pointdyckStepList_count_U_eq_count_D {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (hdisj : ∀ i j, x i + 1 ≠ x j) :
    (pointdyckStepList x).count DyckStep.U = (pointdyckStepList x).count DyckStep.D := by
  rw [(pointdyckStepList_perm x hx hdisj).count_eq,
    (pointdyckStepList_perm x hx hdisj).count_eq]
  simp [List.count_append, List.count_replicate]

private lemma count_map_ite_U {α : Type*} (l : List α) (S : Finset α) [DecidablePred (· ∈ S)] :
    (l.map fun y ↦ if y ∈ S then DyckStep.U else DyckStep.D).count DyckStep.U =
      (l.filter fun y ↦ decide (y ∈ S)).length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    by_cases ha : a ∈ S <;> simp [ha, ih]

private lemma count_map_ite_D {α : Type*} (l : List α) (S : Finset α) [DecidablePred (· ∈ S)] :
    (l.map fun y ↦ if y ∈ S then DyckStep.U else DyckStep.D).count DyckStep.D =
      (l.filter fun y ↦ decide (y ∉ S)).length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    by_cases ha : a ∈ S <;> simp [ha, ih]

private lemma mem_take_of_lt_of_pairwise {l : List ℝ} (hpw : l.Pairwise (· ≤ ·))
    {m : ℕ} {y z : ℝ} (hy : y ∈ l.take m) (hz : z ∈ l) (hzy : z < y) : z ∈ l.take m := by
  obtain ⟨k, hk, hky⟩ := List.mem_take_iff_getElem.mp hy
  obtain ⟨j, hj, hjz⟩ := List.mem_iff_getElem.mp hz
  have hjk : j < m := by
    by_contra hmj
    have hkj : k < j := by omega
    have hle := List.pairwise_iff_getElem.mp hpw k j (by omega) hj hkj
    linarith
  exact List.mem_take_iff_getElem.mpr ⟨j, Nat.lt_min.mpr ⟨hjk, hj⟩, hjz⟩

private lemma pointdyckStepList_count_D_le_count_U {n : ℕ} (x : Fin n → ℝ) (m : ℕ) :
    ((pointdyckStepList x).take m).count DyckStep.D ≤
      ((pointdyckStepList x).take m).count DyckStep.U := by
  rw [pointdyckStepList_def]
  dsimp only
  let S : Finset ℝ := Finset.univ.image x
  let Splus : Finset ℝ := Finset.univ.image fun i ↦ x i + 1
  let ys := (S ∪ Splus).sort (· ≤ ·)
  rw [← List.map_take, count_map_ite_D, count_map_ite_U]
  have hnodup : (ys.take m).Nodup := (Finset.sort_nodup _ _).take
  rw [← List.toFinset_card_of_nodup (hnodup.filter _),
    ← List.toFinset_card_of_nodup (hnodup.filter _)]
  refine Finset.card_le_card_of_injOn (fun y ↦ y - 1) (fun y hy ↦ ?_) (fun a _ b _ hab ↦ by
    linarith)
  rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hy
  have hy_mem : y ∈ ys := List.mem_of_mem_take hy.1
  have hy_union : y ∈ S ∪ Splus := (Finset.mem_sort _).mp hy_mem
  have hySp : y ∈ Splus := (Finset.mem_union.mp hy_union).resolve_left hy.2
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hySp
  have hsub_S : (x i + 1) - 1 ∈ S := by
    rw [add_sub_cancel_right]
    exact Finset.mem_image_of_mem x (Finset.mem_univ i)
  have hsub_ys : (x i + 1) - 1 ∈ ys :=
    (Finset.mem_sort _).mpr (Finset.mem_union_left Splus hsub_S)
  have hsub_take : (x i + 1) - 1 ∈ ys.take m :=
    mem_take_of_lt_of_pairwise (Finset.pairwise_sort (S ∪ Splus) (· ≤ ·))
      hy.1 hsub_ys (by linarith)
  rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨hsub_take, hsub_S⟩

/-- Construct the Dyck word of semilength `n` from a strictly increasing disjoint-shift family
`x : Fin n → ℝ` (`constr:pointdyck`). -/
noncomputable def pointdyckOfRealization {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (hdisj : ∀ i j, x i + 1 ≠ x j) : { d : DyckWord // d.semilength = n } :=
  ⟨{ toList := pointdyckStepList x
     count_U_eq_count_D := pointdyckStepList_count_U_eq_count_D x hx hdisj
     count_D_le_count_U := pointdyckStepList_count_D_le_count_U x },
    pointdyckStepList_count_U_eq x hx hdisj⟩

/-- Step list of `pointdyckOfRealization x hx hdisj`. -/
theorem pointdyckOfRealization_toList {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (hdisj : ∀ i j, x i + 1 ≠ x j) :
    (pointdyckOfRealization x hx hdisj).1.toList = pointdyckStepList x := by
  rw [pointdyckOfRealization]

end Realization

/-! ### 2. Realization Independence via `downCount` Block Decomposition -/

section Independence

/-- For any realization `(x, hx, hrel, hdisj)` of `P : UnitIntervalPoset n`, the sorted union
`(S ∪ S⁺).sort (· ≤ ·)` equals the block concatenation of `{x i | P.downCount i = k}` sorted
and interleaved with `[x k + 1]` for `k = 0, ..., n - 1`. -/
theorem realization_sort_union_eq_flatMap {n : ℕ} (P : UnitIntervalPoset n)
    (x : Fin n → ℝ) (hx : StrictMono x)
    (hrel : ∀ i j : Fin n, P.rel i j ↔ i = j ∨ x i + 1 < x j)
    (hdisj : ∀ i j : Fin n, x i + 1 ≠ x j) :
    ((Finset.univ.image x) ∪ (Finset.univ.image fun i ↦ x i + 1)).sort (· ≤ ·) =
      (List.finRange n).flatMap fun k ↦
        ((Finset.univ.filter fun i : Fin n ↦ P.downCount i = k.1).image x).sort (· ≤ ·) ++
          [x k + 1] := by
  let S : Finset ℝ := Finset.univ.image x
  let Splus : Finset ℝ := Finset.univ.image fun i ↦ x i + 1
  let block : Fin n → List ℝ := fun k ↦
    ((Finset.univ.filter fun i : Fin n ↦ P.downCount i = k.1).image x).sort (· ≤ ·) ++ [x k + 1]
  have h_lt_add : ∀ {i k : Fin n}, P.downCount i = k.1 → x i < x k + 1 := by
    intro i k hdk
    rcases lt_trichotomy (x i) (x k + 1) with hlt | heq | hgt
    · exact hlt
    · exact absurd heq.symm (hdisj k i)
    · have hki : P.rel k i ∧ k ≠ i :=
        ⟨(hrel k i).mpr (Or.inr hgt), fun h ↦ by subst h; linarith⟩
      have hlt_dc := P.lt_iff_lt_downCount.mp hki
      omega
  have h_add_lt : ∀ {i k : Fin n}, k.1 < P.downCount i → x k + 1 < x i := by
    intro i k hlt
    have hki := P.lt_iff_lt_downCount.mpr hlt
    exact ((hrel k i).mp hki.1).resolve_left hki.2
  have hblock_pw : ∀ k : Fin n, (block k).Pairwise (· < ·) := by
    intro k
    refine List.pairwise_append.mpr ⟨(Finset.sortedLT_sort _).pairwise,
      List.pairwise_singleton _ _, fun y hy z hz ↦ ?_⟩
    rw [List.mem_singleton] at hz
    subst hz
    have hy_im := (Finset.mem_sort _).mp hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy_im
    exact h_lt_add (Finset.mem_filter.mp hi).2
  have hrhs_pw : ((List.finRange n).flatMap block).Pairwise (· < ·) := by
    refine List.pairwise_flatMap.mpr ⟨fun k _ ↦ hblock_pw k, ?_⟩
    refine (List.pairwise_lt_finRange n).imp fun {k₁ k₂} hk₁₂ y₁ hy₁ y₂ hy₂ ↦ ?_
    have hy₁_le : y₁ ≤ x k₁ + 1 := by
      rcases List.mem_append.mp hy₁ with h | h
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp h)
        exact (h_lt_add (Finset.mem_filter.mp hi).2).le
      · rw [List.mem_singleton.mp h]
    have hy₂_gt : x k₁ + 1 < y₂ := by
      rcases List.mem_append.mp hy₂ with h | h
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp h)
        have hdk₂ : P.downCount i = k₂.1 := (Finset.mem_filter.mp hi).2
        have hlt_k : k₁.1 < P.downCount i := by change k₁.1 < k₂.1 at hk₁₂; omega
        exact h_add_lt hlt_k
      · rw [List.mem_singleton.mp h]
        linarith [hx hk₁₂]
    exact lt_of_le_of_lt hy₁_le hy₂_gt
  have hrhs_nd : ((List.finRange n).flatMap block).Nodup := hrhs_pw.nodup
  refine eq_of_pairwise_of_mem_iff (fun _ _ ↦ lt_asymm) (Finset.sort_nodup _ _) hrhs_nd
    (Finset.sortedLT_sort _).pairwise hrhs_pw fun y ↦ ?_
  rw [Finset.mem_sort, Finset.mem_union, List.mem_flatMap]
  constructor
  · rintro (hyS | hySp)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyS
      let k : Fin n := ⟨P.downCount i, Nat.lt_of_le_of_lt (P.downCount_le_val i) i.2⟩
      refine ⟨k, List.mem_finRange k, List.mem_append_left _ ?_⟩
      rw [Finset.mem_sort]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩, rfl⟩
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hySp
      exact ⟨k, List.mem_finRange k, List.mem_append_right _ List.mem_cons_self⟩
  · rintro ⟨k, _, hy⟩
    rcases List.mem_append.mp hy with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp h)
      exact Or.inl (Finset.mem_image_of_mem x (Finset.mem_univ i))
    · rw [List.mem_singleton.mp h]
      exact Or.inr (Finset.mem_image_of_mem (fun i ↦ x i + 1) (Finset.mem_univ k))

/-- For any realization `(x, hx, hrel, hdisj)` of `P`, the step list of
`pointdyckOfRealization x hx hdisj` depends only on `P.downCount`. -/
theorem pointdyckOfRealization_toList_eq {n : ℕ} (P : UnitIntervalPoset n)
    (x : Fin n → ℝ) (hx : StrictMono x)
    (hrel : ∀ i j : Fin n, P.rel i j ↔ i = j ∨ x i + 1 < x j)
    (hdisj : ∀ i j : Fin n, x i + 1 ≠ x j) :
    (pointdyckOfRealization x hx hdisj).1.toList = (List.finRange n).flatMap fun k ↦
      List.replicate (Finset.univ.filter fun i : Fin n ↦ P.downCount i = k.1).card DyckStep.U ++
        [DyckStep.D] := by
  rw [pointdyckOfRealization_toList, pointdyckStepList_def]
  dsimp only
  rw [realization_sort_union_eq_flatMap P x hx hrel hdisj, List.map_flatMap]
  refine List.flatMap_congr fun k _ ↦ ?_
  let F : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ P.downCount i = k.1
  let S : Finset ℝ := Finset.univ.image x
  let f : ℝ → DyckStep := fun y ↦ if y ∈ S then DyckStep.U else DyckStep.D
  rw [List.map_append]
  congr 1
  · have hlen : ((F.image x).sort (· ≤ ·)).length = F.card := by
      rw [Finset.length_sort, Finset.card_image_of_injective _ hx.injective]
    rw [← hlen]
    refine map_eq_replicate_of_forall _ f DyckStep.U fun y hy ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hy)
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_image_of_mem x (Finset.mem_univ i)) h
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    have hnot : x k + 1 ∉ S := by
      intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      exact hdisj k j hj.symm
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

end Independence

/-! ### 3. The `pointdyck` Map and Equivalence (`prop:pointdyck-bounce`) -/

section PointDyckMap

/-- The canonical map $\varphi : \mathcal{P}_n \to \mathcal{D}_n$ (`constr:pointdyck`),
constructed via a disjoint-shift realization of `P`. -/
noncomputable def pointdyck (n : ℕ) (P : UnitIntervalPoset n) :
    { d : DyckWord // d.semilength = n } :=
  let h := P.exists_disjoint_realization
  pointdyckOfRealization h.choose h.choose_spec.1 h.choose_spec.2.2

/-- Independence of `pointdyck n P` from the choice of realization `(x, hx, hrel, hdisj)`
of `P`. -/
theorem pointdyck_eq_ofRealization {n : ℕ} (P : UnitIntervalPoset n)
    (x : Fin n → ℝ) (hx : StrictMono x)
    (hrel : ∀ i j : Fin n, P.rel i j ↔ i = j ∨ x i + 1 < x j)
    (hdisj : ∀ i j : Fin n, x i + 1 ≠ x j) :
    pointdyck n P = pointdyckOfRealization x hx hdisj := by
  apply Subtype.ext
  apply DyckWord.ext
  rw [pointdyck]
  have h := P.exists_disjoint_realization
  rw [pointdyckOfRealization_toList_eq P h.choose h.choose_spec.1 h.choose_spec.2.1
      h.choose_spec.2.2,
    pointdyckOfRealization_toList_eq P x hx hrel hdisj]

/-- Step list of `pointdyck n P` in terms of `P.downCount`. -/
theorem pointdyck_apply_toList (n : ℕ) (P : UnitIntervalPoset n) :
    (pointdyck n P).1.toList = (List.finRange n).flatMap fun k ↦
      List.replicate (Finset.univ.filter fun i : Fin n ↦ P.downCount i = k.1).card DyckStep.U ++
        [DyckStep.D] := by
  have h := P.exists_disjoint_realization
  rw [pointdyck_eq_ofRealization P h.choose h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2]
  exact pointdyckOfRealization_toList_eq P h.choose h.choose_spec.1 h.choose_spec.2.1
    h.choose_spec.2.2

private lemma arityAt_eq_card_filter_parentPath {n : ℕ} (t : PlaneTree n) (p : TreeNode t.1) :
    arityAt t.1 p.1 =
      (Finset.univ.filter fun j : Fin n ↦ (parentPath (bfsEquiv t j)).1 = p.1).card := by
  symm
  rw [← Fintype.card_fin (arityAt t.1 p.1), ← Finset.card_univ (α := Fin (arityAt t.1 p.1))]
  refine Finset.card_bij
    (fun j hj ↦ ⟨(bfsEquiv t j).1.getLast (bfsEquiv t j).2.1, by
      have hmem := (Finset.mem_filter.mp hj).2
      rw [← hmem]
      exact getLast_lt_arityAt_parent (bfsEquiv t j)⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun a _ ↦ ?_)
  · have hp₁ := (Finset.mem_filter.mp hj₁).2
    have hp₂ := (Finset.mem_filter.mp hj₂).2
    have hlast : (bfsEquiv t j₁).1.getLast (bfsEquiv t j₁).2.1 =
        (bfsEquiv t j₂).1.getLast (bfsEquiv t j₂).2.1 := Fin.mk.inj heq
    have h1 := (List.dropLast_append_getLast (bfsEquiv t j₁).2.1).symm
    have h2 := (List.dropLast_append_getLast (bfsEquiv t j₂).2.1).symm
    rw [← parentPath_val, hp₁] at h1
    rw [← parentPath_val, hp₂] at h2
    exact (bfsEquiv t).injective (NonRootNode.ext (h1.trans (hlast ▸ h2.symm)))
  · have ha_valid : ValidPath t.1 (p.1 ++ [a.1]) :=
      (validPath_append_iff p.2).mpr
        (validPath_cons_iff.mpr ⟨(arityAt_def t.1 p.1) ▸ a.2, validPath_nil _⟩)
    let u : NonRootNode t.1 :=
      ⟨p.1 ++ [a.1], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ha_valid⟩
    let j := (bfsEquiv t).symm u
    have hj_val : (bfsEquiv t j).1 = p.1 ++ [a.1] :=
      congrArg Subtype.val ((bfsEquiv t).apply_symm_apply u)
    have hj_par : (parentPath (bfsEquiv t j)).1 = p.1 := by
      rw [parentPath_val, hj_val]
      exact List.dropLast_concat
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_par⟩, Fin.ext ?_⟩
    dsimp only
    rw [List.getLast_congr _ _ hj_val]
    exact List.getLast_concat

/-- In `posettolac n P`, the `k`-th BFS child count equals the number of elements of `P` with
`P.downCount i = k.1`. -/
theorem bounceChildCounts_posettolac (n : ℕ) (P : UnitIntervalPoset n) (k : Fin n) :
    bounceChildCounts (posettolac n P) k =
      (Finset.univ.filter fun i : Fin n ↦ P.downCount i = k.1).card := by
  rw [bounceChildCounts_def, posettolac_def]
  let t := treeFromDownCount P.downCount P.downCount_le_val P.monotone_downCount
  split_ifs with hk
  · have har := arityAt_eq_card_filter_parentPath t ⟨[], validPath_nil t.1⟩
    rw [arityAt_nil] at har
    rw [har]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk]
    exact bfsEquiv_treeFromDownCount_parentPath_eq_nil_iff P.downCount P.downCount_le_val
      P.monotone_downCount i
  · let p : Fin n := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
    have har := arityAt_eq_card_filter_parentPath t (bfsEquiv t p).toNode
    rw [NonRootNode.toNode_val] at har
    rw [har]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [bfsEquiv_treeFromDownCount_parentPath_eq_some_iff]
    dsimp only [p]
    omega

/-- `pointdyck n P` coincides with `lactobounce n (posettolac n P)`. -/
theorem pointdyck_eq_lactobounce_posettolac (n : ℕ) (P : UnitIntervalPoset n) :
    pointdyck n P = lactobounce n (posettolac n P) := by
  apply Subtype.ext
  apply DyckWord.ext
  rw [pointdyck_apply_toList, lactobounce_apply_toList]
  refine List.flatMap_congr fun k _ ↦ ?_
  rw [bounceChildCounts_posettolac]

/-- Factorization identity (`prop:pointdyck-bounce`):
`pointdyck n (lactoposet n t) = lactobounce n t`. -/
theorem pointdyck_comp_lactoposet (n : ℕ) (t : PlaneTree n) :
    pointdyck n (lactoposet n t) = lactobounce n t := by
  rw [pointdyck_eq_lactobounce_posettolac, posettolac_lactoposet]

/-- Functional form of the bounce factorization (`prop:pointdyck-bounce`):
`pointdyck n ∘ lactoposet n = lactobounce n`. -/
theorem pointdyck_eq_comp_lactoposet (n : ℕ) :
    pointdyck n ∘ lactoposet n = lactobounce n :=
  funext (pointdyck_comp_lactoposet n)

/-- Bijective equivalence `UnitIntervalPoset n ≃ { d : DyckWord // d.semilength = n }` induced
by `pointdyck n` (`prop:pointdyck-bounce`). -/
noncomputable def pointdyckEquiv (n : ℕ) :
    UnitIntervalPoset n ≃ { d : DyckWord // d.semilength = n } where
  toFun := pointdyck n
  invFun d := lactoposet n (bouncetolac n d)
  left_inv P := by
    dsimp only
    rw [pointdyck_eq_lactobounce_posettolac, bouncetolac_lactobounce, lactoposet_posettolac]
  right_inv d := by
    dsimp only
    rw [pointdyck_comp_lactoposet, lactobounce_bouncetolac]

@[simp]
theorem pointdyckEquiv_apply (n : ℕ) (P : UnitIntervalPoset n) :
    pointdyckEquiv n P = pointdyck n P := by
  rw [pointdyckEquiv]
  rfl

@[simp]
theorem pointdyckEquiv_symm_apply (n : ℕ) (d : { d : DyckWord // d.semilength = n }) :
    (pointdyckEquiv n).symm d = lactoposet n (bouncetolac n d) := by
  rw [pointdyckEquiv]
  rfl

/-- `pointdyck n` is a bijection from `UnitIntervalPoset n` to Dyck words of semilength `n`
(`prop:pointdyck-bounce`). -/
theorem pointdyck_bijective (n : ℕ) : Function.Bijective (pointdyck n) :=
  (pointdyckEquiv n).bijective

end PointDyckMap

/-! ### 4. Concrete Witness and Source Erratum (`unit-interval-order.tex:192`) -/

section Witnesses

private lemma unitIntervalPosetThreeOneEdge_rel_iff (i j : Fin 3) :
    unitIntervalPosetThreeOneEdge.rel i j ↔
      i = j ∨ (3 / 4 : ℝ) * (i : ℝ) + 1 < (3 / 4 : ℝ) * (j : ℝ) :=
  unitIntervalPosetThreeOneEdge_rel i j

private lemma unitIntervalPosetThreeOneEdge_downCount (i : Fin 3) :
    unitIntervalPosetThreeOneEdge.downCount i = if i = 2 then 1 else 0 := by
  fin_cases i
  · have hle := unitIntervalPosetThreeOneEdge.downCount_le_val 0
    simp only [Fin.isValue, Fin.val_zero, Nat.le_zero] at hle
    simp [hle]
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    by_contra hnz
    have hlt := unitIntervalPosetThreeOneEdge.lt_iff_lt_downCount.mpr
      (show (0 : Fin 3).1 < unitIntervalPosetThreeOneEdge.downCount 1 by
        exact Nat.pos_of_ne_zero hnz)
    rw [unitIntervalPosetThreeOneEdge_rel_iff] at hlt
    rcases hlt.1 with heq | hnum
    · exact hlt.2 heq
    · norm_num at hnum
  · simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte]
    have hge : 1 ≤ unitIntervalPosetThreeOneEdge.downCount 2 := by
      have h02 : unitIntervalPosetThreeOneEdge.rel 0 2 ∧ (0 : Fin 3) ≠ 2 :=
        ⟨(unitIntervalPosetThreeOneEdge_rel_iff 0 2).mpr (Or.inr (by norm_num)), by decide⟩
      exact unitIntervalPosetThreeOneEdge.lt_iff_lt_downCount.mp h02
    have hle : unitIntervalPosetThreeOneEdge.downCount 2 ≤ 1 := by
      by_contra hgt
      have h12 := unitIntervalPosetThreeOneEdge.lt_iff_lt_downCount.mpr
        (show (1 : Fin 3).1 < unitIntervalPosetThreeOneEdge.downCount 2 by omega)
      rw [unitIntervalPosetThreeOneEdge_rel_iff] at h12
      rcases h12.1 with heq | hnum
      · exact h12.2 heq
      · norm_num at hnum
    omega

/-- Concrete check: `pointdyck 3 unitIntervalPosetThreeOneEdge` yields the Dyck word `UUDUDD`. -/
theorem pointdyck_unitIntervalPosetThreeOneEdge_toList :
    (pointdyck 3 unitIntervalPosetThreeOneEdge).1.toList =
      [DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D] := by
  rw [pointdyck_apply_toList]
  have hf : ∀ k : Fin 3,
      (Finset.univ.filter fun i : Fin 3 ↦ unitIntervalPosetThreeOneEdge.downCount i = k.1).card =
        if k = 0 then 2 else if k = 1 then 1 else 0 := by
    intro k
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦
        unitIntervalPosetThreeOneEdge.downCount i = k.1) =
        Finset.univ.filter fun i : Fin 3 ↦ (if i = 2 then 1 else 0) = k.1 := by
      refine Finset.filter_congr fun i _ ↦ ?_
      rw [unitIntervalPosetThreeOneEdge_downCount i]
    rw [hfilt]
    fin_cases k <;> decide
  have hmap : ((List.finRange 3).flatMap fun k : Fin 3 ↦
      List.replicate (Finset.univ.filter fun i : Fin 3 ↦
        unitIntervalPosetThreeOneEdge.downCount i = k.1).card DyckStep.U ++ [DyckStep.D]) =
      ((List.finRange 3).flatMap fun k : Fin 3 ↦
        List.replicate (if k = 0 then 2 else if k = 1 then 1 else 0) DyckStep.U ++
          [DyckStep.D]) := by
    refine List.flatMap_congr fun k _ ↦ ?_
    rw [hf k]
  rw [hmap]
  decide

/-- Concrete erratum witness (`unit-interval-order.tex:192`): in 1-indexed notation
`S = {x_1 < x_2 < x_3}`, the proof of `prop:pointdyck-bounce` writes the shifted range
`x_{k-1} + 1 < x_i < x_k + 1` for the north steps on `x = k`. On
`unitIntervalPosetThreeOneEdge` realized by `x = [0, 3/4, 3/2]` (`pointdyck = UUDUDD`), at
1-indexed `k = 2` (0-indexed `0, 1` for `x_1, x_2` and `2 : Fin 3` for `x = 2`), the shifted
interval `{i | x 0 + 1 < x i ∧ x i < x 1 + 1}` has cardinality `1` (`x 2 = 3/2`), whereas
`bounceChildCounts (posettolac 3 unitIntervalPosetThreeOneEdge) 2 = 0`. -/
theorem not_shifted_interval_count_eq_bounceChildCounts :
    let x : Fin 3 → ℝ := fun i ↦ (3 / 4 : ℝ) * (i : ℝ)
    StrictMono x ∧
      (∀ i j : Fin 3, unitIntervalPosetThreeOneEdge.rel i j ↔ i = j ∨ x i + 1 < x j) ∧
      (∀ i j : Fin 3, x i + 1 ≠ x j) ∧
      (Finset.univ.filter fun i : Fin 3 ↦ x 0 + 1 < x i ∧ x i < x 1 + 1).card = 1 ∧
      bounceChildCounts (posettolac 3 unitIntervalPosetThreeOneEdge) 2 = 0 ∧
      (Finset.univ.filter fun i : Fin 3 ↦ x 0 + 1 < x i ∧ x i < x 1 + 1).card ≠
        bounceChildCounts (posettolac 3 unitIntervalPosetThreeOneEdge) 2 := by
  intro x
  have hx : StrictMono x := fun _ _ h ↦ mul_lt_mul_of_pos_left (Nat.cast_lt.mpr h) (by norm_num)
  have hrel : ∀ i j : Fin 3, unitIntervalPosetThreeOneEdge.rel i j ↔ i = j ∨ x i + 1 < x j :=
    unitIntervalPosetThreeOneEdge_rel_iff
  have hdisj : ∀ i j : Fin 3, x i + 1 ≠ x j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [x]
  have hshift_filt :
      (Finset.univ.filter fun i : Fin 3 ↦ x 0 + 1 < x i ∧ x i < x 1 + 1) = {2} := by
    ext i
    fin_cases i <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] <;> norm_num [x]
  have hshift_card :
      (Finset.univ.filter fun i : Fin 3 ↦ x 0 + 1 < x i ∧ x i < x 1 + 1).card = 1 := by
    rw [hshift_filt, Finset.card_singleton]
  have hbcc : bounceChildCounts (posettolac 3 unitIntervalPosetThreeOneEdge) 2 = 0 := by
    rw [bounceChildCounts_posettolac]
    have hfilt :
        (Finset.univ.filter fun i : Fin 3 ↦
          unitIntervalPosetThreeOneEdge.downCount i = (2 : Fin 3).1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [Finset.mem_filter] at hi
      have hdc := hi.2
      rw [unitIntervalPosetThreeOneEdge_downCount] at hdc
      change (if i = 2 then 1 else 0) = 2 at hdc
      by_cases hi2 : i = 2 <;> simp [hi2] at hdc
    rw [hfilt, Finset.card_empty]
  refine ⟨hx, hrel, hdisj, hshift_card, hbcc, ?_⟩
  omega

/-- Companion erratum witness (`unit-interval-order.tex:190-192`) directly on a plane tree
`t : PlaneTree 3` (`posettolac 3 unitIntervalPosetThreeOneEdge`) and its exact `constr:lactoposet`
starting set `x i = nodeCoord t (bfsEquiv t i)`: at 1-indexed `k = 2`, the shifted interval
`{i | x 0 + 1 < x i ∧ x i < x 1 + 1}` has cardinality `1`, whereas `bounceChildCounts t 2 = 0`. -/
theorem not_shifted_nodeCoord_interval_count_eq_bounceChildCounts :
    let t : PlaneTree 3 := posettolac 3 unitIntervalPosetThreeOneEdge
    let x : Fin 3 → ℝ := fun i ↦ nodeCoord t (bfsEquiv t i)
    lactoposet 3 t = unitIntervalPosetThreeOneEdge ∧
      StrictMono x ∧
      (∀ i j : Fin 3, x i + 1 ≠ x j) ∧
      (Finset.univ.filter fun i : Fin 3 ↦ x 0 + 1 < x i ∧ x i < x 1 + 1).card = 1 ∧
      bounceChildCounts t 2 = 0 ∧
      (Finset.univ.filter fun i : Fin 3 ↦ x 0 + 1 < x i ∧ x i < x 1 + 1).card ≠
        bounceChildCounts t 2 := by
  intro t x
  have hlac : lactoposet 3 t = unitIntervalPosetThreeOneEdge :=
    lactoposet_posettolac 3 unitIntervalPosetThreeOneEdge
  have hx : StrictMono x := nodeCoord_strictMono_bfs t
  have hdisj : ∀ i j : Fin 3, x i + 1 ≠ x j :=
    fun i j ↦ nodeCoord_add_one_ne t (bfsEquiv t i) (bfsEquiv t j)
  have hrel : ∀ i j : Fin 3, unitIntervalPosetThreeOneEdge.rel i j ↔ i = j ∨ x i + 1 < x j := by
    intro i j
    rw [← hlac]
    exact lactoposet_realization_spec t i j
  have hshift_filt :
      (Finset.univ.filter fun i : Fin 3 ↦ x 0 + 1 < x i ∧ x i < x 1 + 1) = {2} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, iff_false, not_and]
      intro h00
      linarith
    · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, iff_false, not_and]
      intro h01
      have hr01 : unitIntervalPosetThreeOneEdge.rel 0 1 := (hrel 0 1).mpr (Or.inr h01)
      rw [unitIntervalPosetThreeOneEdge_rel_iff] at hr01
      rcases hr01 with heq | hnum
      · exact absurd heq (by decide)
      · norm_num at hnum
    · simp only [Fin.reduceFinMk, Fin.isValue, iff_true]
      have hr02 : unitIntervalPosetThreeOneEdge.rel 0 2 :=
        (unitIntervalPosetThreeOneEdge_rel_iff 0 2).mpr (Or.inr (by norm_num))
      have hx02 : x 0 + 1 < x 2 := ((hrel 0 2).mp hr02).resolve_left (by decide)
      have hnr12 : ¬ unitIntervalPosetThreeOneEdge.rel 1 2 := by
        rw [unitIntervalPosetThreeOneEdge_rel_iff]
        rintro (heq | hnum)
        · exact absurd heq (by decide)
        · norm_num at hnum
      have hx21_le : x 2 ≤ x 1 + 1 :=
        not_lt.mp fun h12 ↦ hnr12 ((hrel 1 2).mpr (Or.inr h12))
      have hx21_lt : x 2 < x 1 + 1 := lt_of_le_of_ne hx21_le (hdisj 1 2).symm
      exact ⟨hx02, hx21_lt⟩
  have hshift_card :
      (Finset.univ.filter fun i : Fin 3 ↦ x 0 + 1 < x i ∧ x i < x 1 + 1).card = 1 := by
    rw [hshift_filt, Finset.card_singleton]
  have hbcc : bounceChildCounts t 2 = 0 := not_shifted_interval_count_eq_bounceChildCounts.2.2.2.2.1
  refine ⟨hlac, hx, hdisj, hshift_card, hbcc, ?_⟩
  omega

end Witnesses

end

end Papers.arxiv_2212_13040
