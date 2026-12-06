module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuya Chiba and Michitaka Furuya,
"Ramsey-type problems on induced covers and induced partitions toward the Gyárfás–Sumner
conjecture", arXiv:2205.14466 (v2; Journal of Graph Theory, 2024,
https://doi.org/10.1002/jgt.23124), https://arxiv.org/abs/2205.14466. Original paper copyright (c)
2022–2024 Shuya Chiba and Michitaka Furuya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.HereditaryGraph.SubdividedStar
public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Papers.arxiv_2205_14466.ForbiddenGraphs

import Mathlib.Algebra.Ring.GeomSum

/-!
# Subdivided Stars (`F^{(1)}_n`) and Induced Star Partition Bound (`arXiv:2205.14466`)

Formalization of the Chudnovsky–Scott–Seymour $\chi$-boundedness specialization for
$\{K_n, F^{(1)}_n\}$-free graphs and the recursive induced-star neighborhood partition bound
$\mathrm{insp}(G[\{x\} \cup X]) \le \xi_{n, m-2}$ ($n \ge m \ge 3$) for $\tilde{S}_n$-free
graphs with $K_m$-free $G[\{x\} \cup X]$ in Chiba–Furuya (`arXiv:2205.14466v2`).

**Axiom scope**: All declarations in this module—including `cChi`, `lem_path_chibounded`, and
`lem_path_chibounded_chromaticNumber` via `SimpleGraph.isChiBoundedFor_subdividedStar`, as well as
`graphF1IsoSubdividedStar`, `xiStar`, `xiStar_eq_div`, `lem_2_indstar`, and all induced-star
partition corollaries—are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* **$\chi$-boundedness for $\{K_n, F^{(1)}_n\}$-free graphs (`\label{lem-path-chibounded}`)**:
  `graphF1IsoSubdividedStar`, `cChi`, `lem_path_chibounded`,
  `lem_path_chibounded_chromaticNumber`.
* **Geometric-sum bound $\xi_{n,i}$**:
  `xiStar`, `xiStar_def`, `xiStar_zero`, `xiStar_one`, `xiStar_succ`, `xiStar_mono`,
  `three_le_cliqueRamsey_pred_self`, `xiStar_eq_div`.
* **Neighborhood induced-star partition bound (`\label{lem-2-indstar}`)**:
  `lem_2_indstar`, `lem_2_indstar_union`, `lem_2_indstar_exists_partition`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2205.14466v2`, L1388–1486):
* `\label{lem-path-chibounded}`: `graphF1IsoSubdividedStar`, `cChi`, `lem_path_chibounded`,
  `lem_path_chibounded_chromaticNumber`.
* Definition of $\xi_{n,i}$: `xiStar`, `three_le_cliqueRamsey_pred_self`, `xiStar_eq_div`.
* `\label{lem-2-indstar}`: `lem_2_indstar`, `lem_2_indstar_union`,
  `lem_2_indstar_exists_partition`.
-/

@[expose] public section

namespace Papers.arxiv_2205_14466

open SimpleGraph

/-! ### 1. $\chi$-Boundedness of $\{K_n, F^{(1)}_n\}$-Free Graphs -/

section ChiBoundedF1

/-- Canonical graph isomorphism between `graphF1 n` ($F^{(1)}_n$) and the subdivided star
`subdividedStar 3 ![1, n, n]`. -/
def graphF1IsoSubdividedStar (n : ℕ) : graphF1 n ≃g subdividedStar 3 ![1, n, n] where
  toFun
    | .inl false => none
    | .inl true => some ⟨0, ⟨0, Nat.zero_lt_one⟩⟩
    | .inr (false, j) => some ⟨1, j⟩
    | .inr (true, j) => some ⟨2, j⟩
  invFun
    | none => .inl false
    | some ⟨⟨0, _⟩, _⟩ => .inl true
    | some ⟨⟨1, _⟩, j⟩ => .inr (false, j)
    | some ⟨⟨2, _⟩, j⟩ => .inr (true, j)
  left_inv := by
    rintro ((_ | _) | ⟨_ | _, j⟩) <;> rfl
  right_inv := by
    rintro (_ | ⟨⟨i, hi⟩, j⟩)
    · rfl
    · rcases i with _ | _ | _ | i
      · simp [Fin.eq_zero j]
      · rfl
      · rfl
      · omega
  map_rel_iff' {u v} := by
    rcases u with (_ | _) | ⟨_ | _, j₁⟩ <;> rcases v with (_ | _) | ⟨_ | _, j₂⟩ <;> simp

/-- Uniform Chudnovsky–Scott–Seymour chromatic bound $c_\chi(n)$ for finite
$\{K_n, F^{(1)}_n\}$-free graphs (`n ≥ 1`). -/
noncomputable def cChi (n : ℕ) : ℕ :=
  (exists_colorable_of_subdividedStar_free_of_cliqueFree.{0} 3 ![1, n, n] (n - 1)).choose

/-- Every finite $\{K_n, F^{(1)}_n\}$-free graph ($n \ge 1$) is `cChi n`-colorable. -/
theorem lem_path_chibounded {n : ℕ} (hn : 1 ≤ n) :
    ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
      G.CliqueFree n → G.IsInducedSubgraphFree (graphF1 n) → G.Colorable (cChi n) := by
  intro V _ G hK hF
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
  have hK' : (G.comap e.symm).CliqueFree (n - 1 + 1) := by
    rw [show n - 1 + 1 = n by omega, ← isInducedSubgraphFree_top_iff_cliqueFree_fin,
      iso.isInducedSubgraphFree_iff_left, isInducedSubgraphFree_top_iff_cliqueFree_fin]
    exact hK
  have hF' : (G.comap e.symm).IsInducedSubgraphFree (subdividedStar 3 ![1, n, n]) := by
    rw [← (graphF1IsoSubdividedStar n).isInducedSubgraphFree_iff_right,
      iso.isInducedSubgraphFree_iff_left]
    exact hF
  have hcol : (G.comap e.symm).Colorable (cChi n) :=
    (exists_colorable_of_subdividedStar_free_of_cliqueFree.{0} 3 ![1, n, n] (n - 1)).choose_spec
      (Fin (Nat.card V)) (G.comap e.symm) hF' hK'
  exact hcol.of_hom iso.symm.toHom

/-- Chromatic-number form: every finite $\{K_n, F^{(1)}_n\}$-free graph ($n \ge 1$) satisfies
$\chi(G) \le c_\chi(n)$. -/
theorem lem_path_chibounded_chromaticNumber {n : ℕ} (hn : 1 ≤ n) :
    ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
      G.CliqueFree n → G.IsInducedSubgraphFree (graphF1 n) →
      G.chromaticNumber ≤ (cChi n : ℕ∞) :=
  fun V _ G hK hF ↦ chromaticNumber_le_iff_colorable.mpr (lem_path_chibounded hn V G hK hF)

end ChiBoundedF1

/-! ### 2. The Geometric-Sum Bound $\xi_{n, i}$ -/

section XiStar

/-- Recursive geometric sum $\xi_{n,i} = \sum_{p=0}^{i-1} (R(n - 1, n) - 1)^p$ appearing in the
induced-star neighborhood partition bound. -/
noncomputable def xiStar (n i : ℕ) : ℕ :=
  ∑ p ∈ Finset.range i, (cliqueRamsey (n - 1) n - 1) ^ p

lemma xiStar_def (n i : ℕ) :
    xiStar n i = ∑ p ∈ Finset.range i, (cliqueRamsey (n - 1) n - 1) ^ p := rfl

@[simp] lemma xiStar_zero (n : ℕ) : xiStar n 0 = 0 := by
  rw [xiStar_def, Finset.range_zero, Finset.sum_empty]

@[simp] lemma xiStar_one (n : ℕ) : xiStar n 1 = 1 := by
  rw [xiStar_def, Finset.range_one, Finset.sum_singleton, pow_zero]

lemma xiStar_succ (n i : ℕ) :
    xiStar n (i + 1) = xiStar n i + (cliqueRamsey (n - 1) n - 1) ^ i := by
  rw [xiStar_def, xiStar_def, Finset.sum_range_succ]

lemma xiStar_mono {n i j : ℕ} (hij : i ≤ j) : xiStar n i ≤ xiStar n j := by
  rw [xiStar_def, xiStar_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)

/-- For `3 ≤ n`, the off-diagonal clique Ramsey number $R(n - 1, n)$ is at least `3`. -/
lemma three_le_cliqueRamsey_pred_self {n : ℕ} (hn : 3 ≤ n) :
    3 ≤ cliqueRamsey (n - 1) n := by
  calc
    3 ≤ n := hn
    _ = cliqueRamsey 2 n := (cliqueRamsey_two_left (by omega)).symm
    _ ≤ cliqueRamsey (n - 1) n := cliqueRamsey_mono (by omega) le_rfl

/-- Closed-form geometric-sum identity for `xiStar`: for `3 ≤ n`,
$\xi_{n,i} = ((R(n - 1, n) - 1)^i - 1) / (R(n - 1, n) - 2)$. -/
theorem xiStar_eq_div {n : ℕ} (hn : 3 ≤ n) (i : ℕ) :
    xiStar n i =
      ((cliqueRamsey (n - 1) n - 1) ^ i - 1) / (cliqueRamsey (n - 1) n - 2) := by
  have h3 : 3 ≤ cliqueRamsey (n - 1) n := three_le_cliqueRamsey_pred_self hn
  have hm : 2 ≤ cliqueRamsey (n - 1) n - 1 := by omega
  rw [xiStar_def, Nat.geomSum_eq hm i, show cliqueRamsey (n - 1) n - 1 - 1 =
    cliqueRamsey (n - 1) n - 2 by omega]

end XiStar

/-! ### 3. Neighborhood Induced-Star Partition Bound -/

section InducedStarBound

private structure StarCoverBranch (V : Type*) where
  I : Finset V
  J : Finset V
  part : V → Finset V

private structure StarCoverLevel (V : Type*) where
  I : Finset V
  J : Finset V
  Xrem : Finset V
  part : V → Finset V

private lemma exists_maxIndepSubset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (Y : Finset V) :
    ∃ J ⊆ Y, G.IsIndepSet (J : Set V) ∧ (Y.Nonempty → J.Nonempty) ∧
      ∀ v ∈ Y \ J, ∃ w ∈ J, G.Adj w v := by
  classical
  let S : Finset (Finset V) := Y.powerset.filter (fun J ↦ G.IsIndepSet (J : Set V))
  have hmem : ∅ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset Y),
    by simp [isIndepSet_iff]⟩
  obtain ⟨J, hJS, hmax⟩ := Finset.exists_max_image S Finset.card ⟨∅, hmem⟩
  obtain ⟨hJY, hJind⟩ := Finset.mem_filter.mp hJS
  rw [Finset.mem_powerset] at hJY
  refine ⟨J, hJY, hJind, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    have hmem_sing : ({y} : Finset V) ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hy), by simp [isIndepSet_iff]⟩
    have hcard : 1 ≤ J.card := by simpa using hmax {y} hmem_sing
    exact Finset.card_pos.mp hcard
  · intro v hv
    obtain ⟨hvY, hvJ⟩ := Finset.mem_sdiff.mp hv
    by_contra! hno
    have hJ' : insert v J ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
        ⟨hvY, hJY⟩), ?_⟩
      rw [isIndepSet_iff]
      intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact fun h ↦ hno b hb h.symm
      · exact fun h ↦ hno a ha h
      · exact G.isIndepSet_iff.mp hJind ha hb hab
    have hcard := hmax (insert v J) hJ'
    rw [Finset.card_insert_of_notMem hvJ] at hcard
    omega

private lemma exists_minDomSubset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (Y J : Finset V) (hdom : ∀ v ∈ Y \ J, ∃ w ∈ J, G.Adj w v) :
    ∃ I ⊆ J, (∀ v ∈ Y \ J, ∃ w ∈ I, G.Adj w v) ∧
      ∀ w ∈ I, ∃ y ∈ Y \ J, G.Adj w y ∧ ∀ z ∈ I, z ≠ w → ¬ G.Adj z y := by
  classical
  let S : Finset (Finset V) := J.powerset.filter (fun I ↦ ∀ v ∈ Y \ J, ∃ w ∈ I, G.Adj w v)
  have hmem : J ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hdom⟩
  obtain ⟨I, hIS, hmin⟩ := Finset.exists_min_image S Finset.card ⟨J, hmem⟩
  obtain ⟨hIJ, hIdom⟩ := Finset.mem_filter.mp hIS
  rw [Finset.mem_powerset] at hIJ
  refine ⟨I, hIJ, hIdom, ?_⟩
  intro w hw
  have hnot : I.erase w ∉ S := fun hmem' ↦ by
    have hle := hmin (I.erase w) hmem'
    have hlt := Finset.card_erase_lt_of_mem hw
    omega
  have hsub : I.erase w ∈ J.powerset :=
    Finset.mem_powerset.mpr ((Finset.erase_subset w I).trans hIJ)
  simp only [S, Finset.mem_filter, hsub, true_and, not_forall, not_exists] at hnot
  obtain ⟨y, hy, hno⟩ := hnot
  obtain ⟨z, hzI, hzy⟩ := hIdom y hy
  have hzw : z = w := by_contra fun hne ↦ hno z ⟨Finset.mem_erase.mpr ⟨hne, hzI⟩, hzy⟩
  subst hzw
  refine ⟨y, hy, hzy, fun z' hz' hne hadj ↦ hno z' ⟨Finset.mem_erase.mpr ⟨hne, hz'⟩, hadj⟩⟩

private lemma exists_starCoverBranch {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (Y : Finset V) :
    ∃ (I J : Finset V) (part : V → Finset V),
      I ⊆ J ∧ J ⊆ Y ∧
      G.IsIndepSet (J : Set V) ∧
      (Y.Nonempty → J.Nonempty) ∧
      (∀ u, u ∉ I → part u = ∅) ∧
      (∀ u ∈ I, (part u).Nonempty) ∧
      (∀ u ∈ I, ∀ v ∈ I, u ≠ v → Disjoint (part u) (part v)) ∧
      I.biUnion part = Y \ J ∧
      (∀ u ∈ I, (part u : Set V) ⊆ G.neighborSet u) ∧
      (∀ u ∈ I, ∃ y ∈ Y \ J, G.Adj u y ∧ ∀ z ∈ I, z ≠ u → ¬ G.Adj z y) := by
  classical
  obtain ⟨J, hJY, hJind, hJne, hdom⟩ := exists_maxIndepSubset G Y
  obtain ⟨I, hIJ, hIdom, hpriv⟩ := exists_minDomSubset G Y J hdom
  let assign : V → V := fun y ↦ if hy : y ∈ Y \ J then (hIdom y hy).choose else y
  let part : V → Finset V := fun u ↦ if hu : u ∈ I then (Y \ J).filter (fun y ↦ assign y = u) else ∅
  have hassign_mem : ∀ {y : V} (hy : y ∈ Y \ J), assign y ∈ I := fun {y} hy ↦ by
    simp only [assign, hy, ↓reduceDIte]
    exact (hIdom y hy).choose_spec.1
  have hassign_adj : ∀ {y : V} (hy : y ∈ Y \ J), G.Adj (assign y) y := fun {y} hy ↦ by
    simp only [assign, hy, ↓reduceDIte]
    exact (hIdom y hy).choose_spec.2
  refine ⟨I, J, part, hIJ, hJY, hJind, hJne, ?_, ?_, ?_, ?_, ?_, hpriv⟩
  · intro u hu
    simp [part, hu]
  · intro u hu
    obtain ⟨y, hy, huy, huniq⟩ := hpriv u hu
    have hEq : assign y = u := by_contra fun hne ↦
      huniq (assign y) (hassign_mem hy) hne (hassign_adj hy)
    refine ⟨y, ?_⟩
    simp only [part, hu, ↓reduceDIte, Finset.mem_filter]
    exact ⟨hy, hEq⟩
  · intro u hu v hv huv
    refine Finset.disjoint_left.mpr fun y hyu hyv ↦ ?_
    simp only [part, hu, hv, ↓reduceDIte, Finset.mem_filter] at hyu hyv
    exact huv (hyu.2.symm.trans hyv.2)
  · ext y
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨u, hu, hy⟩
      simp only [part, hu, ↓reduceDIte, Finset.mem_filter] at hy
      exact hy.1
    · intro hy
      refine ⟨assign y, hassign_mem hy, ?_⟩
      simp only [part, hassign_mem hy, ↓reduceDIte]
      exact Finset.mem_filter.mpr ⟨hy, rfl⟩
  · intro u hu y hy
    simp only [Finset.mem_coe, part, hu, ↓reduceDIte, Finset.mem_filter] at hy
    have hadj : G.Adj (assign y) y := hassign_adj hy.1
    simpa [hy.2] using hadj

private noncomputable def starCoverBranch {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (Y : Finset V) : StarCoverBranch V :=
  let h := exists_starCoverBranch G Y
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose⟩

private def StarCoverBranchInv {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (Y : Finset V) (B : StarCoverBranch V) : Prop :=
  B.I ⊆ B.J ∧ B.J ⊆ Y ∧
  G.IsIndepSet (B.J : Set V) ∧
  (Y.Nonempty → B.J.Nonempty) ∧
  (∀ u, u ∉ B.I → B.part u = ∅) ∧
  (∀ u ∈ B.I, (B.part u).Nonempty) ∧
  (∀ u ∈ B.I, ∀ v ∈ B.I, u ≠ v → Disjoint (B.part u) (B.part v)) ∧
  B.I.biUnion B.part = Y \ B.J ∧
  (∀ u ∈ B.I, (B.part u : Set V) ⊆ G.neighborSet u) ∧
  (∀ u ∈ B.I, ∃ y ∈ Y \ B.J, G.Adj u y ∧ ∀ z ∈ B.I, z ≠ u → ¬ G.Adj z y)

private lemma starCoverBranch_inv {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (Y : Finset V) :
    StarCoverBranchInv G Y (starCoverBranch G Y) :=
  (exists_starCoverBranch G Y).choose_spec.choose_spec.choose_spec

private lemma branch_mem_I_of_mem_part {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {Y : Finset V} {B : StarCoverBranch V} (hB : StarCoverBranchInv G Y B) {w y : V}
    (hy : y ∈ B.part w) : w ∈ B.I :=
  by_contra fun hnot ↦ by rw [hB.2.2.2.2.1 w hnot] at hy; exact Finset.notMem_empty y hy

private lemma starCoverBranch_I_card_le {V : Type*} [DecidableEq V] {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph V} (hK : G.CliqueFree n)
    (hS : G.IsInducedSubgraphFree (triangleStarGraph n))
    {u : V} {Y : Finset V} (hu : (Y : Set V) ⊆ G.neighborSet u) :
    (starCoverBranch G Y).I.card ≤ cliqueRamsey (n - 1) n - 1 := by
  classical
  rcases starCoverBranch_inv G Y with ⟨hIJ, hJY, hJind, -, -, -, -, -, -, hpriv⟩
  set B := starCoverBranch G Y
  by_contra! hgt
  set N := cliqueRamsey (n - 1) n
  have hle : N ≤ B.I.card := by have h3 : 3 ≤ N := three_le_cliqueRamsey_pred_self hn; omega
  obtain ⟨e₀⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin N) ≤ Fintype.card B.I by simpa using hle)
  let yOf : B.I → V := fun w ↦ (hpriv w.1 w.2).choose
  have hyOf_mem : ∀ w : B.I, yOf w ∈ Y \ B.J := fun w ↦ (hpriv w.1 w.2).choose_spec.1
  have hyOf_adj : ∀ w : B.I, G.Adj w.1 (yOf w) := fun w ↦ (hpriv w.1 w.2).choose_spec.2.1
  have hyOf_uniq : ∀ w : B.I, ∀ z ∈ B.I, z ≠ w.1 → ¬ G.Adj z (yOf w) :=
    fun w ↦ (hpriv w.1 w.2).choose_spec.2.2
  let a : Fin N → V := fun k ↦ (e₀ k).1
  let b : Fin N → V := fun k ↦ yOf (e₀ k)
  have ha_inj : Function.Injective a := fun k₁ k₂ h ↦ e₀.injective (Subtype.ext h)
  have hb_inj : Function.Injective b := fun k₁ k₂ h ↦ ha_inj <| by_contra fun hne ↦ by
    have hadj : G.Adj (a k₁) (b k₂) := h ▸ hyOf_adj (e₀ k₁)
    exact hyOf_uniq (e₀ k₂) (a k₁) (e₀ k₁).2 hne hadj
  have ha_Y : ∀ k, a k ∈ Y := fun k ↦ hJY (hIJ (e₀ k).2)
  have hb_Y : ∀ k, b k ∈ Y := fun k ↦ (Finset.mem_sdiff.mp (hyOf_mem (e₀ k))).1
  have hab_ne : ∀ j k, a j ≠ b k := fun j k h ↦ by
    have hmem : b k ∉ B.J := (Finset.mem_sdiff.mp (hyOf_mem (e₀ k))).2
    rw [← h] at hmem
    exact hmem (hIJ (e₀ j).2)
  have hab_adj : ∀ j k, G.Adj (a j) (b k) ↔ j = k := fun j k ↦
    ⟨fun hadj ↦ ha_inj (by_contra fun hne ↦ hyOf_uniq (e₀ k) (a j) (e₀ j).2 hne hadj),
     fun h ↦ h ▸ hyOf_adj (e₀ j)⟩
  let embB : Fin N ↪ V := ⟨b, hb_inj⟩
  let H : SimpleGraph (Fin N) := G.comap embB
  have hRam : (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin (n - 1))) :=
    (isEdgeRamsey₂_top_cliqueRamsey (n - 1) n).symm
  rcases isEdgeRamsey₂_iff.mp hRam H.toTopEdgeLabeling with h0 | h1
  · rw [H.toTopEdgeLabeling_labelGraph_compl] at h0
    obtain ⟨f⟩ := h0
    let φ : Option (Fin n × Bool) → V
      | none => u
      | some (i, false) => a (f i)
      | some (i, true) => b (f i)
    have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
      rcases x with _ | ⟨i, _ | _⟩ <;> rcases y with _ | ⟨j, _ | _⟩
      · rfl
      · exact False.elim (G.ne_of_adj (hu (ha_Y (f j))) hxy)
      · exact False.elim (G.ne_of_adj (hu (hb_Y (f j))) hxy)
      · exact False.elim (G.ne_of_adj (hu (ha_Y (f i))) hxy.symm)
      · exact congrArg (fun k ↦ some (k, false)) (f.injective (ha_inj hxy))
      · exact False.elim (hab_ne (f i) (f j) hxy)
      · exact False.elim (G.ne_of_adj (hu (hb_Y (f i))) hxy.symm)
      · exact False.elim (hab_ne (f j) (f i) hxy.symm)
      · exact congrArg (fun k ↦ some (k, true)) (f.injective (hb_inj hxy))
    have hφ_rel : ∀ {x y : Option (Fin n × Bool)},
        G.Adj (φ x) (φ y) ↔ (triangleStarGraph n).Adj x y := fun {x y} ↦ by
      rcases x with _ | ⟨i, _ | _⟩ <;> rcases y with _ | ⟨j, _ | _⟩
      · change G.Adj u u ↔ (triangleStarGraph n).Adj none none; simp
      · simp only [φ, triangleStarGraph_adj_none_some, iff_true]; exact hu (ha_Y (f j))
      · simp only [φ, triangleStarGraph_adj_none_some, iff_true]; exact hu (hb_Y (f j))
      · simp only [φ, triangleStarGraph_adj_some_none, iff_true]; exact (hu (ha_Y (f i))).symm
      · change G.Adj (a (f i)) (a (f j)) ↔
          (triangleStarGraph n).Adj (some (i, false)) (some (j, false))
        simp only [triangleStarGraph_adj_some_some, ne_eq, not_true_eq_false, and_false, iff_false]
        by_cases hij : i = j
        · subst hij; exact G.loopless.irrefl _
        · exact G.isIndepSet_iff.mp hJind (hIJ (e₀ (f i)).2) (hIJ (e₀ (f j)).2)
            (ha_inj.ne (f.injective.ne hij))
      · simp only [φ, triangleStarGraph_adj_some_some, ne_eq, Bool.false_eq_true, not_false_eq_true,
          and_true, hab_adj]
        exact ⟨fun h ↦ f.injective h, congrArg f⟩
      · simp only [φ, triangleStarGraph_adj_some_none, iff_true]; exact (hu (hb_Y (f i))).symm
      · simp only [φ, triangleStarGraph_adj_some_some, ne_eq, Bool.true_eq_false, not_false_eq_true,
          and_true]
        rw [adj_comm, hab_adj, eq_comm]; exact ⟨fun h ↦ f.injective h, congrArg f⟩
      · change G.Adj (b (f i)) (b (f j)) ↔
          (triangleStarGraph n).Adj (some (i, true)) (some (j, true))
        simp only [triangleStarGraph_adj_some_some, ne_eq, not_true_eq_false, and_false, iff_false]
        by_cases hij : i = j
        · subst hij; exact G.loopless.irrefl _
        · exact ((compl_adj H (f i) (f j)).mp (f.toHom.map_adj hij)).2
    exact hS ⟨⟨⟨φ, hφ_inj⟩, hφ_rel⟩⟩
  · rw [H.toTopEdgeLabeling_labelGraph] at h1
    obtain ⟨g⟩ := h1
    let K : Finset V := insert u (Finset.univ.image (fun i : Fin (n - 1) ↦ b (g i)))
    have hu_nmem : u ∉ Finset.univ.image (fun i : Fin (n - 1) ↦ b (g i)) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i hi ↦ G.ne_of_adj (hu (hb_Y (g i))) hi.symm
    have hK_card : K.card = n := by
      have hinj : Function.Injective (fun i : Fin (n - 1) ↦ b (g i)) := hb_inj.comp g.injective
      rw [Finset.card_insert_of_notMem hu_nmem, Finset.card_image_of_injective _ hinj,
        Finset.card_fin]
      omega
    have hK_clique : G.IsClique (K : Set V) := fun x hx y hy hxy ↦ by
      simp only [K, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_range] at hx hy
      rcases hx with rfl | ⟨i, rfl⟩ <;> rcases hy with rfl | ⟨j, rfl⟩
      · exact (hxy rfl).elim
      · exact hu (hb_Y (g j))
      · exact (hu (hb_Y (g i))).symm
      · exact g.toHom.map_adj (fun h ↦ hxy (by subst h; rfl))
    exact hK K ⟨hK_clique, hK_card⟩

private noncomputable def stepStarCoverLevel {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (L : StarCoverLevel V) : StarCoverLevel V where
  I := L.I.biUnion (fun u ↦ (starCoverBranch G (L.part u)).I)
  J := L.I.biUnion (fun u ↦ (starCoverBranch G (L.part u)).J)
  Xrem := L.I.biUnion (fun u ↦ L.part u \ (starCoverBranch G (L.part u)).J)
  part := fun w ↦ L.I.biUnion (fun u ↦ (starCoverBranch G (L.part u)).part w)

private noncomputable def starCoverLevel {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (x : V) (X₀ : Finset V) : ℕ → StarCoverLevel V :=
  Nat.rec { I := {x}, J := {x}, Xrem := X₀, part := fun u ↦ if u = x then X₀ else ∅ }
    (fun _ L ↦ stepStarCoverLevel G L)

private lemma starCoverLevel_zero {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (x : V) (X₀ : Finset V) :
    starCoverLevel G x X₀ 0 =
      { I := {x}, J := {x}, Xrem := X₀, part := fun u ↦ if u = x then X₀ else ∅ } := rfl

private lemma starCoverLevel_succ {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (x : V) (X₀ : Finset V) (p : ℕ) :
    starCoverLevel G x X₀ (p + 1) = stepStarCoverLevel G (starCoverLevel G x X₀ p) := rfl

private def StarCoverInv {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) (x : V) (X₀ : Finset V) (p : ℕ)
    (L : StarCoverLevel V) : Prop :=
  L.I ⊆ L.J ∧
  (∀ u, u ∉ L.I → L.part u = ∅) ∧
  (∀ u ∈ L.I, (L.part u).Nonempty) ∧
  (∀ u ∈ L.I, ∀ v ∈ L.I, u ≠ v → Disjoint (L.part u) (L.part v)) ∧
  L.I.biUnion L.part = L.Xrem ∧
  (∀ u ∈ L.I, (L.part u : Set V) ⊆ G.neighborSet u) ∧
  Disjoint L.J L.Xrem ∧
  L.Xrem ⊆ X₀ ∧
  L.J ⊆ insert x X₀ ∧
  L.I.card ≤ (cliqueRamsey (n - 1) n - 1) ^ p

private lemma starCoverLevel_zero_inv {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {x : V} {X₀ : Finset V}
    (hX₀_ne : X₀.Nonempty) (hxX : x ∉ X₀) (hX_nbr : (X₀ : Set V) ⊆ G.neighborSet x) :
    StarCoverInv G n x X₀ 0 (starCoverLevel G x X₀ 0) := by
  rw [starCoverLevel_zero]
  refine ⟨Finset.Subset.rfl, fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu v hv huv ↦ ?_,
    by simp, fun u hu ↦ ?_, by simp [hxX], Finset.Subset.rfl, by simp, by simp⟩
  · rw [Finset.mem_singleton] at hu; simp [hu]
  · rw [Finset.mem_singleton] at hu; simpa [hu] using hX₀_ne
  · rw [Finset.mem_singleton] at hu hv; exact (huv (hu.trans hv.symm)).elim
  · rw [Finset.mem_singleton] at hu; subst hu; simpa using hX_nbr

private lemma starCoverLevel_step_inv {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n) (hK : G.CliqueFree n)
    (hS : G.IsInducedSubgraphFree (triangleStarGraph n))
    {x : V} {X₀ : Finset V} {p : ℕ} {L : StarCoverLevel V}
    (hL : StarCoverInv G n x X₀ p L) :
    StarCoverInv G n x X₀ (p + 1) (stepStarCoverLevel G L) := by
  rcases hL with ⟨_, -, -, hpart_disj, hpart_biU, hpart_nbr, -, hXrem_sub, -, hIcard⟩
  let b (u : V) : StarCoverBranch V := starCoverBranch G (L.part u)
  have hb_spec : ∀ u, StarCoverBranchInv G (L.part u) (b u) := fun u ↦
    starCoverBranch_inv G (L.part u)
  have hI_sub_J : (stepStarCoverLevel G L).I ⊆ (stepStarCoverLevel G L).J := fun w hw ↦ by
    simp only [stepStarCoverLevel, Finset.mem_biUnion] at hw ⊢
    obtain ⟨u, hu, hwu⟩ := hw; exact ⟨u, hu, (hb_spec u).1 hwu⟩
  have hJ_sub_Xrem : (stepStarCoverLevel G L).J ⊆ L.Xrem := fun w hw ↦ by
    simp only [stepStarCoverLevel, Finset.mem_biUnion] at hw
    obtain ⟨u, hu, hwJ⟩ := hw; rw [← hpart_biU]
    exact Finset.mem_biUnion.mpr ⟨u, hu, (hb_spec u).2.1 hwJ⟩
  have hpart'_empty : ∀ w, w ∉ (stepStarCoverLevel G L).I →
      (stepStarCoverLevel G L).part w = ∅ := fun w hw ↦ by
    simp only [stepStarCoverLevel, Finset.mem_biUnion, not_exists, not_and] at hw
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    simp only [stepStarCoverLevel, Finset.mem_biUnion] at hy
    obtain ⟨u, hu, hyu⟩ := hy
    rw [(hb_spec u).2.2.2.2.1 w (hw u hu)] at hyu
    exact Finset.notMem_empty y hyu
  have hpart'_nonempty : ∀ w ∈ (stepStarCoverLevel G L).I,
      ((stepStarCoverLevel G L).part w).Nonempty := fun w hw ↦ by
    simp only [stepStarCoverLevel, Finset.mem_biUnion] at hw
    obtain ⟨u, hu, hwI⟩ := hw; obtain ⟨y, hy⟩ := (hb_spec u).2.2.2.2.2.1 w hwI
    exact ⟨y, Finset.mem_biUnion.mpr ⟨u, hu, hy⟩⟩
  have hpart'_disj : ∀ w₁ ∈ (stepStarCoverLevel G L).I, ∀ w₂ ∈ (stepStarCoverLevel G L).I,
      w₁ ≠ w₂ → Disjoint ((stepStarCoverLevel G L).part w₁) ((stepStarCoverLevel G L).part w₂) := by
    intro w₁ _ w₂ _ hne
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    simp only [stepStarCoverLevel, Finset.mem_biUnion] at hy₁ hy₂
    obtain ⟨u₁', hu₁', hy₁'⟩ := hy₁; obtain ⟨u₂', hu₂', hy₂'⟩ := hy₂
    have hw₁' := branch_mem_I_of_mem_part (hb_spec u₁') hy₁'
    have hw₂' := branch_mem_I_of_mem_part (hb_spec u₂') hy₂'
    have hy1_mem : y ∈ L.part u₁' \ (b u₁').J := by
      rw [← (hb_spec u₁').2.2.2.2.2.2.2.1]; exact Finset.mem_biUnion.mpr ⟨w₁, hw₁', hy₁'⟩
    have hy2_mem : y ∈ L.part u₂' \ (b u₂').J := by
      rw [← (hb_spec u₂').2.2.2.2.2.2.2.1]; exact Finset.mem_biUnion.mpr ⟨w₂, hw₂', hy₂'⟩
    have hu12' : u₁' = u₂' := by_contra fun hne_u ↦
      Finset.disjoint_left.mp (hpart_disj u₁' hu₁' u₂' hu₂' hne_u)
        (Finset.mem_sdiff.mp hy1_mem).1 (Finset.mem_sdiff.mp hy2_mem).1
    subst hu12'
    exact Finset.disjoint_left.mp ((hb_spec u₁').2.2.2.2.2.2.1 w₁ hw₁' w₂ hw₂' hne) hy₁' hy₂'
  have hpart'_biU : (stepStarCoverLevel G L).I.biUnion (stepStarCoverLevel G L).part =
      (stepStarCoverLevel G L).Xrem := by
    ext y; simp only [stepStarCoverLevel, Finset.mem_biUnion]; constructor
    · rintro ⟨w, _, u', hu', hy⟩
      refine ⟨u', hu', ?_⟩
      rw [← (hb_spec u').2.2.2.2.2.2.2.1]
      exact Finset.mem_biUnion.mpr ⟨w, branch_mem_I_of_mem_part (hb_spec u') hy, hy⟩
    · rintro ⟨u, hu, hy⟩
      have hy' : y ∈ L.part u \ (b u).J := Finset.mem_sdiff.mpr (Finset.mem_sdiff.mp hy)
      rw [← (hb_spec u).2.2.2.2.2.2.2.1] at hy'
      obtain ⟨w, hwI, hyw⟩ := Finset.mem_biUnion.mp hy'
      exact ⟨w, ⟨u, hu, hwI⟩, u, hu, hyw⟩
  have hpart'_nbr : ∀ w ∈ (stepStarCoverLevel G L).I,
      ((stepStarCoverLevel G L).part w : Set V) ⊆ G.neighborSet w := by
    intro w _ y hy; simp only [Finset.mem_coe, stepStarCoverLevel, Finset.mem_biUnion] at hy
    obtain ⟨u, _, hyu⟩ := hy
    exact (hb_spec u).2.2.2.2.2.2.2.2.1 w (branch_mem_I_of_mem_part (hb_spec u) hyu) hyu
  have hJ'_disj_Xrem' : Disjoint (stepStarCoverLevel G L).J (stepStarCoverLevel G L).Xrem :=
    Finset.disjoint_left.mpr fun y hyJ hyX ↦ by
      simp only [stepStarCoverLevel, Finset.mem_biUnion, Finset.mem_sdiff] at hyJ hyX
      obtain ⟨u₁, hu₁, hyJ₁⟩ := hyJ; obtain ⟨u₂, hu₂, hyX₂, hy_notJ₂⟩ := hyX
      have hu12 : u₁ = u₂ := by_contra fun hne ↦
        Finset.disjoint_left.mp (hpart_disj u₁ hu₁ u₂ hu₂ hne) ((hb_spec u₁).2.1 hyJ₁) hyX₂
      subst hu12; exact hy_notJ₂ hyJ₁
  have hXrem'_sub : (stepStarCoverLevel G L).Xrem ⊆ X₀ := fun y hy ↦ by
    simp only [stepStarCoverLevel, Finset.mem_biUnion, Finset.mem_sdiff] at hy
    obtain ⟨u, hu, hyu, _⟩ := hy; apply hXrem_sub; rw [← hpart_biU]
    exact Finset.mem_biUnion.mpr ⟨u, hu, hyu⟩
  have hJ'_sub : (stepStarCoverLevel G L).J ⊆ insert x X₀ :=
    hJ_sub_Xrem.trans (hXrem_sub.trans (Finset.subset_insert x X₀))
  have hI'_card : (stepStarCoverLevel G L).I.card ≤ (cliqueRamsey (n - 1) n - 1) ^ (p + 1) := by
    calc (stepStarCoverLevel G L).I.card
        ≤ ∑ u ∈ L.I, ((b u).I).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ L.I, (cliqueRamsey (n - 1) n - 1) :=
          Finset.sum_le_sum fun u hu ↦ starCoverBranch_I_card_le hn hK hS (hpart_nbr u hu)
      _ = L.I.card * (cliqueRamsey (n - 1) n - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (cliqueRamsey (n - 1) n - 1) ^ p * (cliqueRamsey (n - 1) n - 1) :=
          Nat.mul_le_mul_right _ hIcard
      _ = (cliqueRamsey (n - 1) n - 1) ^ (p + 1) := (pow_succ _ _).symm
  exact ⟨hI_sub_J, hpart'_empty, hpart'_nonempty, hpart'_disj, hpart'_biU, hpart'_nbr,
    hJ'_disj_Xrem', hXrem'_sub, hJ'_sub, hI'_card⟩

private lemma starCoverLevel_step_Xrem_eq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {x : V} {X₀ : Finset V} {p : ℕ} {L : StarCoverLevel V}
    (hL : StarCoverInv G n x X₀ p L) :
    (stepStarCoverLevel G L).Xrem = L.Xrem \ (stepStarCoverLevel G L).J ∧
      (stepStarCoverLevel G L).J ⊆ L.Xrem := by
  rcases hL with ⟨-, -, -, hpart_disj, hpart_biU, -, -, -, -, -⟩
  have hb_spec : ∀ u, StarCoverBranchInv G (L.part u) (starCoverBranch G (L.part u)) :=
    fun u ↦ starCoverBranch_inv G (L.part u)
  have hJ_sub : (stepStarCoverLevel G L).J ⊆ L.Xrem := fun y hy ↦ by
    simp only [stepStarCoverLevel, Finset.mem_biUnion] at hy
    obtain ⟨u, hu, hyJ⟩ := hy; rw [← hpart_biU]
    exact Finset.mem_biUnion.mpr ⟨u, hu, (hb_spec u).2.1 hyJ⟩
  refine ⟨?_, hJ_sub⟩
  ext y; simp only [Finset.mem_sdiff, stepStarCoverLevel, Finset.mem_biUnion]; constructor
  · rintro ⟨u, hu, hyu⟩
    refine ⟨by rw [← hpart_biU]; exact Finset.mem_biUnion.mpr ⟨u, hu, hyu.1⟩, ?_⟩
    rintro ⟨u', hu', hyJ'⟩
    have huu' : u = u' := by_contra fun hne ↦
      Finset.disjoint_left.mp (hpart_disj u hu u' hu' hne) hyu.1 ((hb_spec u').2.1 hyJ')
    subst huu'; exact hyu.2 hyJ'
  · rintro ⟨hyX, hy_notJ⟩; rw [← hpart_biU] at hyX
    obtain ⟨u, hu, hyu⟩ := Finset.mem_biUnion.mp hyX
    exact ⟨u, hu, hyu, fun hyJ ↦ hy_notJ ⟨u, hu, hyJ⟩⟩

private lemma starCoverLevel_step_nest {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {x : V} {X₀ : Finset V} {p : ℕ} {L : StarCoverLevel V}
    (hL : StarCoverInv G n x X₀ p L) {w u : V}
    (hu : u ∈ L.I) (hw : w ∈ L.part u) :
    (stepStarCoverLevel G L).part w ⊆ L.part u := by
  rcases hL with ⟨-, -, -, hpart_disj, -, -, -, -, -, -⟩
  have hb_spec : ∀ v, StarCoverBranchInv G (L.part v) (starCoverBranch G (L.part v)) :=
    fun v ↦ starCoverBranch_inv G (L.part v)
  intro y hy; simp only [stepStarCoverLevel, Finset.mem_biUnion] at hy
  obtain ⟨u', hu', hyu'⟩ := hy
  have hwI' := branch_mem_I_of_mem_part (hb_spec u') hyu'
  have huu' : u = u' := by_contra fun hne ↦
    Finset.disjoint_left.mp (hpart_disj u hu u' hu' hne) hw
      ((hb_spec u').2.1 ((hb_spec u').1 hwI'))
  subst huu'
  have hy_diff : y ∈ L.part u \ (starCoverBranch G (L.part u)).J := by
    rw [← (hb_spec u).2.2.2.2.2.2.2.1]; exact Finset.mem_biUnion.mpr ⟨w, hwI', hyu'⟩
  exact (Finset.mem_sdiff.mp hy_diff).1

private lemma starCoverLevel_step_Xrem_card_lt {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {x : V} {X₀ : Finset V} {p : ℕ} {L : StarCoverLevel V}
    (hL : StarCoverInv G n x X₀ p L) (hne : L.Xrem.Nonempty) :
    (stepStarCoverLevel G L).Xrem.card < L.Xrem.card := by
  obtain ⟨hXeq, hJ_sub⟩ := starCoverLevel_step_Xrem_eq hL
  obtain ⟨y₀, hy₀⟩ := hne
  rw [← hL.2.2.2.2.1] at hy₀
  obtain ⟨u₀, hu₀, hy₀u⟩ := Finset.mem_biUnion.mp hy₀
  obtain ⟨z₀, hz₀⟩ := (starCoverBranch_inv G (L.part u₀)).2.2.2.1 ⟨y₀, hy₀u⟩
  rw [hXeq]
  exact Finset.card_lt_card
    (Finset.sdiff_ssubset hJ_sub ⟨z₀, Finset.mem_biUnion.mpr ⟨u₀, hu₀, hz₀⟩⟩)

private lemma starCoverLevel_step_insp_le {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {x : V} {X₀ : Finset V} {p : ℕ} {L : StarCoverLevel V}
    (hL : StarCoverInv G n x X₀ p L) :
    insp (G.induce ((L.I : Set V) ∪
      (((stepStarCoverLevel G L).J \ (stepStarCoverLevel G L).I : Finset V) : Set V))) ≤
      L.I.card := by
  classical
  let L' := stepStarCoverLevel G L
  let A : Set V := (L.I : Set V) ∪ ((L'.J \ L'.I : Finset V) : Set V)
  let b (u : V) : StarCoverBranch V := starCoverBranch G (L.part u)
  have hb_spec : ∀ u, StarCoverBranchInv G (L.part u) (b u) := fun u ↦
    starCoverBranch_inv G (L.part u)
  rcases hL with ⟨hIJ, -, -, hpart_disj, hpart_biU, hpart_nbr, hJ_disj_Xrem, -, -, -⟩
  have hI_disj_Xrem : Disjoint L.I L.Xrem := Finset.disjoint_of_subset_left hIJ hJ_disj_Xrem
  let S (u : V) : Set V := insert u (((b u).J \ (b u).I : Finset V) : Set V)
  have hS_sub : ∀ u ∈ L.I, S u ⊆ A := fun u hu v hv ↦ by
    rcases Set.mem_insert_iff.mp hv with rfl | hv'
    · exact Or.inl hu
    · simp only [Finset.mem_coe, Finset.mem_sdiff] at hv'
      refine Or.inr (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨u, hu, hv'.1⟩, fun hvI ↦ ?_⟩))
      simp only [L', stepStarCoverLevel, Finset.mem_biUnion] at hvI
      obtain ⟨u', hu', hvu'⟩ := hvI
      have huu' : u = u' := by_contra fun hne ↦
        Finset.disjoint_left.mp (hpart_disj u hu u' hu' hne) ((hb_spec u).2.1 hv'.1)
          ((hb_spec u').2.1 ((hb_spec u').1 hvu'))
      subst huu'; exact hv'.2 hvu'
  have hS_cover : ∀ v ∈ A, ∃ u ∈ L.I, v ∈ S u := by
    rintro v (hvI | hvJ)
    · exact ⟨v, hvI, Set.mem_insert _ _⟩
    · simp only [Finset.mem_coe, Finset.mem_sdiff, L', stepStarCoverLevel,
        Finset.mem_biUnion] at hvJ
      obtain ⟨⟨u, hu, hvuJ⟩, hv_notI⟩ := hvJ
      exact ⟨u, hu, Set.mem_insert_of_mem _ (Finset.mem_coe.mpr
        (Finset.mem_sdiff.mpr ⟨hvuJ, fun hvuI ↦ hv_notI ⟨u, hu, hvuI⟩⟩))⟩
  have hnot_cross : ∀ (u₁ u₂ : V), u₁ ∈ L.I → u₂ ∈ L.I →
      u₁ ∉ ((b u₂).J \ (b u₂).I : Finset V) := fun u₁ u₂ hu₁ hu₂ hmem ↦
    Finset.disjoint_left.mp hI_disj_Xrem hu₁
      (hpart_biU ▸ Finset.mem_biUnion.mpr ⟨u₂, hu₂, (hb_spec u₂).2.1 (Finset.mem_sdiff.mp hmem).1⟩)
  have hS_disj : ∀ u₁ ∈ L.I, ∀ u₂ ∈ L.I, u₁ ≠ u₂ → Disjoint (S u₁) (S u₂) := fun u₁ hu₁ u₂ hu₂ hne ↦
    Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      rcases Set.mem_insert_iff.mp hv₁ with h1 | hv₁' <;>
        rcases Set.mem_insert_iff.mp hv₂ with h2 | hv₂'
      · exact hne (h1.symm.trans h2)
      · exact hnot_cross u₁ u₂ hu₁ hu₂ (h1 ▸ Finset.mem_coe.mp hv₂')
      · exact hnot_cross u₂ u₁ hu₂ hu₁ (h2 ▸ Finset.mem_coe.mp hv₁')
      · simp only [Finset.mem_coe, Finset.mem_sdiff] at hv₁' hv₂'
        exact Finset.disjoint_left.mp (hpart_disj u₁ hu₁ u₂ hu₂ hne)
          ((hb_spec u₁).2.1 hv₁'.1) ((hb_spec u₂).2.1 hv₂'.1)
  have hS_star : ∀ u ∈ L.I, IsInducedStarSet G (S u) := fun u hu ↦ by
    have : Finite (S u) := Set.toFinite (S u)
    refine isInducedStarSet_of_center (Set.mem_insert u _) (fun v hv hvne ↦ ?_)
      (fun v hv hvne w hw hwne ↦ ?_)
    · exact hpart_nbr u hu ((hb_spec u).2.1 (Finset.mem_sdiff.mp (by simpa [S, hvne] using hv)).1)
    · have hv' : v ∈ (b u).J :=
        (Finset.mem_sdiff.mp (by simpa [S, hvne] using hv : v ∈ (b u).J \ (b u).I)).1
      have hw' : w ∈ (b u).J :=
        (Finset.mem_sdiff.mp (by simpa [S, hwne] using hw : w ∈ (b u).J \ (b u).I)).1
      by_cases hvw : v = w
      · subst hvw; exact G.loopless.irrefl _
      · exact G.isIndepSet_iff.mp (hb_spec u).2.2.1 hv' hw' hvw
  let T (u : V) : Set A := {z : A | z.1 ∈ S u}
  have hfam : IsInducedPartition (G.induce A) familyStar (L.I.image T) := by
    rw [isInducedPartition_familyStar_iff]
    refine ⟨⟨fun U hU ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩, fun U₁ hU₁ U₂ hU₂ hne ↦ ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hU
      rw [← Embedding.isInducedStarSet_image_iff (Embedding.induce (G := G) A)]
      have himg : ⇑(Embedding.induce (G := G) A) '' T u = S u := by
        ext v; exact ⟨fun ⟨_, h, hEq⟩ ↦ hEq ▸ h, fun hv ↦ ⟨⟨v, hS_sub u hu hv⟩, hv, rfl⟩⟩
      exact himg ▸ hS_star u hu
    · obtain ⟨u, hu, hvu⟩ := hS_cover v hv; exact ⟨T u, Finset.mem_image_of_mem T hu, hvu⟩
    · obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hU₁
      obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hU₂
      exact Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ Set.disjoint_left.mp
        (hS_disj u₁ hu₁ u₂ hu₂ (fun h ↦ hne (by subst h; rfl))) hz₁ hz₂
  exact (insp_le_of_isInducedPartition hfam).trans Finset.card_image_le

private lemma starCoverLevel_cover_union {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {x : V} {X₀ : Finset V}
    (hInv : ∀ p, StarCoverInv G n x X₀ p (starCoverLevel G x X₀ p)) :
    ∀ k : ℕ, X₀ = (starCoverLevel G x X₀ k).Xrem ∪
      (Finset.Icc 1 k).biUnion (fun p ↦ (starCoverLevel G x X₀ p).J) := fun k ↦ by
  induction k with
  | zero => rw [starCoverLevel_zero]; simp
  | succ k ih =>
    have hstep := starCoverLevel_step_Xrem_eq (hInv k)
    rw [← starCoverLevel_succ] at hstep
    have hsplit : (starCoverLevel G x X₀ k).Xrem =
        (starCoverLevel G x X₀ (k + 1)).Xrem ∪ (starCoverLevel G x X₀ (k + 1)).J := by
      rw [hstep.1, Finset.sdiff_union_of_subset hstep.2]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.biUnion_insert]
    nth_rw 1 [ih, hsplit]
    rw [Finset.union_assoc]

private lemma starCoverLevel_Xrem_sub_of_le {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {x : V} {X₀ : Finset V}
    (hInv : ∀ p, StarCoverInv G n x X₀ p (starCoverLevel G x X₀ p)) :
    ∀ {p q : ℕ}, p ≤ q → (starCoverLevel G x X₀ q).Xrem ⊆ (starCoverLevel G x X₀ p).Xrem := by
  intro p q hpq
  induction q with
  | zero =>
    have hp : p = 0 := by omega
    subst hp
    exact Finset.Subset.rfl
  | succ q ih =>
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact Finset.Subset.rfl
    · have hsub : (starCoverLevel G x X₀ (q + 1)).Xrem ⊆ (starCoverLevel G x X₀ q).Xrem := by
        rw [starCoverLevel_succ, (starCoverLevel_step_Xrem_eq (hInv q)).1]
        exact Finset.sdiff_subset
      exact hsub.trans (ih (Nat.lt_succ_iff.mp hlt))

private lemma starCoverLevel_J_disj_of_lt {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {x : V} {X₀ : Finset V}
    (hInv : ∀ p, StarCoverInv G n x X₀ p (starCoverLevel G x X₀ p))
    {p q : ℕ} (hpq : p < q) :
    Disjoint (starCoverLevel G x X₀ p).J (starCoverLevel G x X₀ q).J := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hJq' : (starCoverLevel G x X₀ (q' + 1)).J ⊆ (starCoverLevel G x X₀ q').Xrem := by
    rw [starCoverLevel_succ]; exact (starCoverLevel_step_Xrem_eq (hInv q')).2
  exact Finset.disjoint_of_subset_right
    (hJq'.trans (starCoverLevel_Xrem_sub_of_le hInv (by omega))) (hInv p).2.2.2.2.2.2.1

private theorem lem_2_indstar_of_cliqueFree {V : Type*} [Finite V] {n m : ℕ}
    (hm : 3 ≤ m) (hmn : m ≤ n) {G : SimpleGraph V}
    (hK : G.CliqueFree m) (hS : G.IsInducedSubgraphFree (triangleStarGraph n))
    (x : V) {X : Set V} (hX : X ⊆ G.neighborSet x) :
    insp (G.induce (insert x X)) ≤ xiStar n (m - 2) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hKn : G.CliqueFree n := fun s hs ↦ by
    obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq
      (show m ≤ s.card by rw [hs.card_eq]; exact hmn)
    exact hK t ⟨hs.1.subset ht, htc⟩
  let X₀ : Finset V := (Set.toFinite X).toFinset
  have hX₀_eq : (X₀ : Set V) = X := Set.Finite.coe_toFinset _
  have hx_nmem : x ∉ X₀ := fun hx ↦
    G.loopless.irrefl x (hX (hX₀_eq ▸ Finset.mem_coe.mpr hx))
  have hX₀_nbr : (X₀ : Set V) ⊆ G.neighborSet x := hX₀_eq ▸ hX
  rcases X₀.eq_empty_or_nonempty with hX₀_empty | hX₀_ne
  · have hX_empty : X = ∅ := by rw [← hX₀_eq, hX₀_empty, Finset.coe_empty]
    subst hX_empty
    let fam : Finset (Set ↥(insert x (∅ : Set V))) := {Set.univ}
    have hfam : IsInducedPartition (G.induce (insert x (∅ : Set V))) familyStar fam := by
      rw [isInducedPartition_familyStar_iff]
      refine ⟨⟨fun S hSmem ↦ ?_, fun v ↦ ⟨Set.univ, Finset.mem_singleton_self _, Set.mem_univ v⟩⟩,
        fun S hS1 T hT1 hne ↦ ?_⟩
      · rw [Finset.mem_singleton.mp hSmem, ← Embedding.isInducedStarSet_image_iff
          (Embedding.induce (G := G) (insert x (∅ : Set V)))]
        have himg : ⇑(Embedding.induce (G := G) (insert x (∅ : Set V))) ''
            (Set.univ : Set ↥(insert x (∅ : Set V))) = {x} := by
          ext v; simp
        exact himg ▸ isInducedStarSet_singleton G x
      · rw [Finset.mem_singleton.mp hS1, Finset.mem_singleton.mp hT1] at hne
        exact (hne rfl).elim
    have h1 : insp (G.induce (insert x (∅ : Set V))) ≤ 1 := by
      simpa [fam] using insp_le_of_isInducedPartition hfam
    exact h1.trans (by rw [← xiStar_one n]; exact xiStar_mono (by omega))
  · let L : ℕ → StarCoverLevel V := starCoverLevel G x X₀
    have hL_zero : L 0 = ⟨{x}, {x}, X₀, fun u ↦ if u = x then X₀ else ∅⟩ := rfl
    have hL_succ : ∀ p, L (p + 1) = stepStarCoverLevel G (L p) := fun _ ↦ rfl
    have hInv : ∀ p, StarCoverInv G n x X₀ p (L p) := fun p ↦ by
      induction p with
      | zero => exact starCoverLevel_zero_inv hX₀_ne hx_nmem hX₀_nbr
      | succ p ih => rw [hL_succ]; exact starCoverLevel_step_inv (by omega) hKn hS ih
    have hex_empty : ∃ p : ℕ, (L p).Xrem = ∅ := by
      have hcard_le : ∀ p : ℕ, (L p).Xrem.card ≤ X₀.card - p := fun p ↦ by
        induction p with
        | zero => simp [hL_zero]
        | succ p ih =>
          by_cases hne : (L p).Xrem.Nonempty
          · have hlt : (L (p + 1)).Xrem.card < (L p).Xrem.card := by
              rw [hL_succ]; exact starCoverLevel_step_Xrem_card_lt (hInv p) hne
            have hpos : 0 < (L p).Xrem.card := Finset.card_pos.mpr hne
            omega
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            have hstep := (starCoverLevel_step_Xrem_eq (hInv p)).1
            have h0 : (L (p + 1)).Xrem = ∅ := by rw [hL_succ, hstep, hne, Finset.empty_sdiff]
            simp [h0]
      refine ⟨X₀.card, Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ?_)⟩
      simpa using hcard_le X₀.card
    let p₀ : ℕ := Nat.find hex_empty
    have hp₀_empty : (L p₀).Xrem = ∅ := Nat.find_spec hex_empty
    have hp₀_pos : 1 ≤ p₀ := by
      by_contra! h0
      have h0e : (L 0).Xrem = ∅ := (show p₀ = 0 by omega) ▸ hp₀_empty
      rw [hL_zero] at h0e
      exact hX₀_ne.ne_empty h0e
    have hp₀_prev_ne : ((L (p₀ - 1)).Xrem).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (Nat.find_min hex_empty (by omega))
    have hp₀_I_empty : (L p₀).I = ∅ := by
      by_contra hIne
      obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hIne
      obtain ⟨y, hy⟩ := (hInv p₀).2.2.1 u hu
      have hyX : y ∈ (L p₀).Xrem := by
        rw [← (hInv p₀).2.2.2.2.1]; exact Finset.mem_biUnion.mpr ⟨u, hu, hy⟩
      exact Finset.notMem_empty y (hp₀_empty ▸ hyX)
    have hp₀_J_ne : (L p₀).J.Nonempty := by
      have hstep := (starCoverLevel_step_Xrem_eq (hInv (p₀ - 1))).1
      have hdiff : (L p₀).Xrem = (L (p₀ - 1)).Xrem \ (L p₀).J := by
        rw [show p₀ = p₀ - 1 + 1 by omega, hL_succ]; exact hstep
      exact hp₀_prev_ne.mono (Finset.sdiff_eq_empty_iff_subset.mp (hp₀_empty ▸ hdiff).symm)
    have hp₀_le : p₀ ≤ m - 2 := by
      have hstep_mem : ∀ k < p₀, ∀ w ∈ (L (p₀ - k)).J,
          ∃ u ∈ (L (p₀ - (k + 1))).I, w ∈ (L (p₀ - (k + 1))).part u := fun k hk w hw ↦ by
        have hsub : (L (p₀ - k)).J ⊆ (L (p₀ - (k + 1))).Xrem := by
          rw [show p₀ - k = p₀ - (k + 1) + 1 by omega, hL_succ]
          exact (starCoverLevel_step_Xrem_eq (hInv (p₀ - (k + 1)))).2
        rw [← (hInv (p₀ - (k + 1))).2.2.2.2.1] at hsub
        exact Finset.mem_biUnion.mp (hsub hw)
      let revSeq : ℕ → V := Nat.rec hp₀_J_ne.choose fun k prev ↦
        if hk : k < p₀ then
          if hmem : prev ∈ (L (p₀ - k)).J then (hstep_mem k hk prev hmem).choose
          else hp₀_J_ne.choose
        else hp₀_J_ne.choose
      have hrev_spec : ∀ k ≤ p₀, revSeq k ∈ (L (p₀ - k)).J ∧
          (∀ hk : 0 < k, revSeq k ∈ (L (p₀ - k)).I ∧
            revSeq (k - 1) ∈ (L (p₀ - k)).part (revSeq k)) := fun k hk ↦ by
        induction k with
        | zero => exact ⟨by simpa [revSeq] using hp₀_J_ne.choose_spec, fun h ↦ absurd h (by omega)⟩
        | succ k ih =>
          obtain ⟨hJ_prev, _⟩ := ih (by omega)
          have hlt : k < p₀ := by omega
          have hstep_eq : revSeq (k + 1) = (hstep_mem k hlt (revSeq k) hJ_prev).choose := by
            simp only [revSeq, hlt, hJ_prev, ↓reduceDIte]
          have hspec := (hstep_mem k hlt (revSeq k) hJ_prev).choose_spec
          rw [← hstep_eq] at hspec
          exact ⟨(hInv (p₀ - (k + 1))).1 hspec.1, fun _ ↦ hspec⟩
      let uSeq : ℕ → V := fun p ↦ revSeq (p₀ - p)
      have huSeq_step : ∀ p < p₀, uSeq p ∈ (L p).I ∧ uSeq (p + 1) ∈ (L p).part (uSeq p) := by
        intro p hp
        have h := (hrev_spec (p₀ - p) (by omega)).2 (by omega)
        simpa [uSeq, show p₀ - (p₀ - p) = p by omega, show p₀ - p - 1 = p₀ - (p + 1) by omega]
          using h
      have hpart_nest : ∀ q < p₀, ∀ p ≤ q, (L q).part (uSeq q) ⊆ (L p).part (uSeq p) := by
        intro q hq p hpq
        induction q with
        | zero =>
          have hp : p = 0 := by omega
          subst hp
          exact Finset.Subset.rfl
        | succ q ih =>
          rcases eq_or_lt_of_le hpq with rfl | hlt
          · exact Finset.Subset.rfl
          · have hnest : (L (q + 1)).part (uSeq (q + 1)) ⊆ (L q).part (uSeq q) := by
              rw [hL_succ]
              exact starCoverLevel_step_nest (hInv q) (huSeq_step q (by omega)).1
                (huSeq_step q (by omega)).2
            exact hnest.trans (ih (by omega) (by omega))
      have huSeq_adj : ∀ {p q : ℕ}, p < q → q ≤ p₀ → G.Adj (uSeq p) (uSeq q) := by
        intro p q hpq hqp₀
        have hq1 : uSeq q ∈ (L (q - 1)).part (uSeq (q - 1)) := by
          have hs := (huSeq_step (q - 1) (by omega)).2
          rwa [show q - 1 + 1 = q by omega] at hs
        exact (hInv p).2.2.2.2.2.1 (uSeq p) (huSeq_step p (by omega)).1
          (hpart_nest (q - 1) (by omega) p (by omega) hq1)
      have huSeq_inj : Set.InjOn uSeq (Finset.Icc 0 p₀ : Set ℕ) := fun p hp q hq heq ↦ by
        simp only [Finset.coe_Icc, Set.mem_Icc] at hp hq
        rcases lt_trichotomy p q with hlt | rfl | hgt
        · exact False.elim (G.ne_of_adj (huSeq_adj hlt hq.2) heq)
        · rfl
        · exact False.elim (G.ne_of_adj (huSeq_adj hgt hp.2) heq.symm)
      let K : Finset V := (Finset.Icc 0 p₀).image uSeq
      have hK_card : K.card = p₀ + 1 := by
        rw [Finset.card_image_of_injOn huSeq_inj, Nat.card_Icc]; omega
      have hK_clique : G.IsClique (K : Set V) := fun a ha b hb hab ↦ by
        simp only [K, Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc] at ha hb
        obtain ⟨p, hp, rfl⟩ := ha; obtain ⟨q, hq, rfl⟩ := hb
        rcases lt_trichotomy p q with hlt | rfl | hgt
        · exact huSeq_adj hlt hq.2
        · exact (hab rfl).elim
        · exact (huSeq_adj hgt hp.2).symm
      by_contra! hgt
      obtain ⟨K', hK'sub, hK'card⟩ := Finset.exists_subset_card_eq (show m ≤ K.card by omega)
      exact hK K' ⟨hK_clique.subset hK'sub, hK'card⟩
    let A (p : ℕ) : Set V := ((L (p - 1)).I : Set V) ∪ (((L p).J \ (L p).I : Finset V) : Set V)
    have hA_sub : ∀ p ∈ Finset.Icc 1 p₀, A p ⊆ insert x (X₀ : Set V) := by
      intro p _ v hv
      rcases hv with hvI | hvJ
      · simpa using (hInv (p - 1)).2.2.2.2.2.2.2.2.1 ((hInv (p - 1)).1 hvI)
      · simpa using (hInv p).2.2.2.2.2.2.2.2.1 (Finset.mem_sdiff.mp hvJ).1
    have hA_cover : ∀ v ∈ insert x (X₀ : Set V), ∃ p ∈ Finset.Icc 1 p₀, v ∈ A p := by
      intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl | hvX₀
      · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hp₀_pos⟩, Or.inl ?_⟩
        rw [hL_zero]; exact Finset.mem_singleton_self v
      · have hcov := starCoverLevel_cover_union hInv p₀
        have hv_mem : v ∈ (L p₀).Xrem ∪ (Finset.Icc 1 p₀).biUnion (fun p ↦ (L p).J) :=
          hcov ▸ Finset.mem_coe.mp hvX₀
        rw [hp₀_empty, Finset.empty_union, Finset.mem_biUnion] at hv_mem
        obtain ⟨p, hp, hvJp⟩ := hv_mem
        by_cases hvIp : v ∈ (L p).I
        · have hp_lt : p < p₀ := by
            by_contra! hge
            have hp_eq : p = p₀ := le_antisymm (Finset.mem_Icc.mp hp).2 hge
            exact Finset.notMem_empty v ((hp_eq ▸ hp₀_I_empty) ▸ hvIp)
          exact ⟨p + 1, Finset.mem_Icc.mpr ⟨by omega, hp_lt⟩, Or.inl (by simpa using hvIp)⟩
        · exact ⟨p, hp, Or.inr (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hvJp, hvIp⟩))⟩
    have hA_disj_lt : ∀ {p q : ℕ}, 1 ≤ p → p < q → Disjoint (A p) (A q) := by
      intro p q hp hlt
      refine Set.disjoint_left.mpr fun v hvp hvq ↦ ?_
      rcases hvp with hvIp1 | hvJp <;> rcases hvq with hvIq1 | hvJq
      · exact Finset.disjoint_left.mp (starCoverLevel_J_disj_of_lt hInv (by omega : p - 1 < q - 1))
          ((hInv (p - 1)).1 hvIp1) ((hInv (q - 1)).1 hvIq1)
      · exact Finset.disjoint_left.mp (starCoverLevel_J_disj_of_lt hInv (by omega : p - 1 < q))
          ((hInv (p - 1)).1 hvIp1) (Finset.mem_sdiff.mp hvJq).1
      · by_cases hqp : q = p + 1
        · subst hqp; simp only [Nat.add_sub_cancel] at hvIq1
          exact (Finset.mem_sdiff.mp hvJp).2 hvIq1
        · exact Finset.disjoint_left.mp (starCoverLevel_J_disj_of_lt hInv (by omega : p < q - 1))
            (Finset.mem_sdiff.mp hvJp).1 ((hInv (q - 1)).1 hvIq1)
      · exact Finset.disjoint_left.mp (starCoverLevel_J_disj_of_lt hInv hlt)
          (Finset.mem_sdiff.mp hvJp).1 (Finset.mem_sdiff.mp hvJq).1
    have hA_disj : (Finset.Icc 1 p₀ : Set ℕ).PairwiseDisjoint A := fun p hp q hq hpq ↦ by
      simp only [Finset.coe_Icc, Set.mem_Icc] at hp hq
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · exact hA_disj_lt hp.1 hlt
      · exact (hA_disj_lt hq.1 hgt).symm
    let B (p : ℕ) : Set ↥(insert x X) := {z : ↥(insert x X) | z.1 ∈ A p}
    have hB_cover : ∀ z : ↥(insert x X), ∃ p ∈ Finset.Icc 1 p₀, z ∈ B p := fun ⟨v, hv⟩ ↦
      hA_cover v (by simpa [hX₀_eq] using hv)
    have hB_disj : (Finset.Icc 1 p₀ : Set ℕ).PairwiseDisjoint B := fun p hp q hq hpq ↦
      Set.disjoint_left.mpr fun _ hz1 hz2 ↦ Set.disjoint_left.mp (hA_disj hp hq hpq) hz1 hz2
    have hinsp_sum := insp_le_sum_of_disjoint_biUnion (G := G.induce (insert x X)) hB_cover hB_disj
    have hterm_le : ∀ p ∈ Finset.Icc 1 p₀,
        insp ((G.induce (insert x X)).induce (B p)) ≤ (cliqueRamsey (n - 1) n - 1) ^ (p - 1) := by
      intro p hp
      have hsub : A p ⊆ insert x X := by simpa [hX₀_eq] using hA_sub p hp
      let eB : ((G.induce (insert x X)).induce (B p)) ≃g G.induce (A p) :=
        { toFun := fun z ↦ ⟨z.1.1, z.2⟩, invFun := fun y ↦ ⟨⟨y.1, hsub y.2⟩, y.2⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      rw [Iso.insp_eq eB]
      have h_step := starCoverLevel_step_insp_le (hInv (p - 1))
      have hp_eq : p - 1 + 1 = p := by simp only [Finset.mem_Icc] at hp; omega
      have hL_eq : L p = stepStarCoverLevel G (L (p - 1)) := by rw [← hp_eq]; rfl
      have hAp_eq : A p = ((L (p - 1)).I : Set V) ∪
          (((stepStarCoverLevel G (L (p - 1))).J \
            (stepStarCoverLevel G (L (p - 1))).I : Finset V) : Set V) := by
        simp only [A, hL_eq]
      rw [hAp_eq]
      exact h_step.trans (hInv (p - 1)).2.2.2.2.2.2.2.2.2
    calc insp (G.induce (insert x X))
        ≤ ∑ p ∈ Finset.Icc 1 p₀, insp ((G.induce (insert x X)).induce (B p)) := hinsp_sum
      _ ≤ ∑ p ∈ Finset.Icc 1 p₀, (cliqueRamsey (n - 1) n - 1) ^ (p - 1) :=
          Finset.sum_le_sum hterm_le
      _ = xiStar n p₀ := by
          rw [xiStar_def]
          refine Finset.sum_bij (fun p _ ↦ p - 1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
            (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by
              simp only [Finset.mem_range] at hk; omega⟩, by omega⟩) (fun _ _ ↦ rfl)
          · simp only [Finset.mem_Icc] at hp; simp only [Finset.mem_range]; omega
          · simp only [Finset.mem_Icc] at hp₁ hp₂; omega
      _ ≤ xiStar n (m - 2) := xiStar_mono hp₀_le

/-- Lemma 2.3 (`\label{lem-2-indstar}`): for integers `n ≥ m ≥ 3`, if `G` is finite and
`\tilde{S}_n`-free, `X ⊆ G.neighborSet x`, and `G[{x} ∪ X]` is `K_m`-free, then
$\mathrm{insp}(G[\{x\} \cup X]) \le \xi_{n, m - 2}$. -/
theorem lem_2_indstar {V : Type*} [Finite V] {n m : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    {G : SimpleGraph V} (hS : G.IsInducedSubgraphFree (triangleStarGraph n))
    (x : V) {X : Set V} (hX : X ⊆ G.neighborSet x)
    (hK : (G.induce (insert x X)).CliqueFree m) :
    insp (G.induce (insert x X)) ≤ xiStar n (m - 2) := by
  let x' : ↥(insert x X) := ⟨x, Set.mem_insert x X⟩
  let X' : Set ↥(insert x X) := {z | z.1 ∈ X}
  have hX' : X' ⊆ (G.induce (insert x X)).neighborSet x' := fun _ hz ↦ hX hz
  have hsub := lem_2_indstar_of_cliqueFree hm hmn hK (hS.induce _) x' hX'
  let e : (G.induce (insert x X)).induce (insert x' X') ≃g G.induce (insert x X) :=
    { toFun := fun z ↦ z.1
      invFun := fun z ↦ ⟨z, z.2.elim (fun h ↦ Or.inl (Subtype.ext h)) Or.inr⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rwa [Iso.insp_eq e] at hsub

/-- Set-union form of Lemma 2.3 (`lem_2_indstar`):
$\mathrm{insp}(G[\{x\} \cup X]) \le \xi_{n, m - 2}$. -/
theorem lem_2_indstar_union {V : Type*} [Finite V] {n m : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    {G : SimpleGraph V} (hS : G.IsInducedSubgraphFree (triangleStarGraph n))
    (x : V) {X : Set V} (hX : X ⊆ G.neighborSet x)
    (hK : (G.induce ({x} ∪ X)).CliqueFree m) :
    insp (G.induce ({x} ∪ X)) ≤ xiStar n (m - 2) := by
  rw [Set.singleton_union] at hK ⊢
  exact lem_2_indstar hm hmn hS x hX hK

/-- Explicit induced star partition witness for Lemma 2.3 (`lem_2_indstar`): there exists a
pairwise disjoint induced star partition of `G.induce (insert x X)` of cardinality at most
`xiStar n (m - 2)`. -/
theorem lem_2_indstar_exists_partition {V : Type*} [Finite V] {n m : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    {G : SimpleGraph V} (hS : G.IsInducedSubgraphFree (triangleStarGraph n))
    (x : V) {X : Set V} (hX : X ⊆ G.neighborSet x)
    (hK : (G.induce (insert x X)).CliqueFree m) :
    ∃ fam : Finset (Set ↥(insert x X)),
      fam.card ≤ xiStar n (m - 2) ∧ IsInducedPartition (G.induce (insert x X)) familyStar fam := by
  obtain ⟨fam, hcard, hpart⟩ := exists_isInducedStarPartition_card_eq_insp (G.induce (insert x X))
  exact ⟨fam, hcard.trans_le (lem_2_indstar hm hmn hS x hX hK), hpart⟩

end InducedStarBound

end Papers.arxiv_2205_14466
