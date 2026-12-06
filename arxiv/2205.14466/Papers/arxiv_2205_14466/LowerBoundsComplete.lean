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

public import Papers.arxiv_2205_14466.ForbiddenGraphs

/-!
# Exact Cover and Partition Numbers for Complete, Star, and Path Graphs (`arXiv:2205.14466`)

Exact values of the induced cover and partition invariants for complete graphs $K_n$, subdivided
stars $S^*_n$, triangle stars $\tilde{S}_n$, stars $K_{1,n}$, and paths $P_n$ ($n \ge 2$) under
standard Lean axioms for the formalization of Chiba–Furuya (`arXiv:2205.14466v2`).

## Main declarations

* **Complete graphs $K_n$**: `inspc_complete`, `inspc_finGraph_complete`,
  `FinGraph.complete_isIndContained_of_le`.
* **Subdivided stars $S^*_n$**: `inspc_subdividedStarOneGraph`, `inspc_finGraph_subdividedStarOne`.
* **Triangle stars $\tilde{S}_n$**: `inspp_triangleStarGraph`, `inspp_finGraph_triangleStar`.
* **Stars $K_{1,n}$**: `inpc_optionStarGraph`, `inpc_finGraph_star`,
  `FinGraph.star_isIndContained_of_le`.
* **Paths $P_n$**: `insc_pathGraph`, `insc_finGraph_path`, `FinGraph.path_isIndContained_of_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2205.14466v2`):
* `\label{lem-nec-complete/star}`: `inspc_complete`, `inspc_subdividedStarOneGraph`,
  `inspp_triangleStarGraph`, `inpc_optionStarGraph`, `insc_pathGraph`, and their `FinGraph`
  bridges `inspc_finGraph_complete`, `inspc_finGraph_subdividedStarOne`,
  `inspp_finGraph_triangleStar`, `inpc_finGraph_star`, `insc_finGraph_path`.
-/

@[expose] public section

namespace Papers.arxiv_2205_14466

open SimpleGraph

/-! ### 1. Counting and Monotonicity Helpers -/

private lemma card_le_mul_card_of_cover {α V : Type*} [Fintype α]
    (fam : Finset (Set V)) (f : α → V) (d : ℕ)
    (hcov : ∀ a : α, ∃ S ∈ fam, f a ∈ S)
    (hbd : ∀ S ∈ fam, ({a : α | f a ∈ S}).ncard ≤ d) :
    Fintype.card α ≤ fam.card * d := by
  classical
  have hsub : (Finset.univ : Finset α) ⊆
      fam.biUnion (fun S ↦ Finset.univ.filter fun a : α ↦ f a ∈ S) := by
    intro a _
    obtain ⟨S, hS, haS⟩ := hcov a
    exact Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_filter.mpr ⟨Finset.mem_univ a, haS⟩⟩
  calc Fintype.card α = (Finset.univ : Finset α).card := Finset.card_univ.symm
    _ ≤ (fam.biUnion (fun S ↦ Finset.univ.filter fun a : α ↦ f a ∈ S)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ S ∈ fam, (Finset.univ.filter fun a : α ↦ f a ∈ S).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ fam, d := Finset.sum_le_sum fun S hS ↦ by
        have hcard : (Finset.univ.filter fun a : α ↦ f a ∈ S).card =
            ({a : α | f a ∈ S}).ncard := by
          rw [← Set.ncard_coe_finset]
          congr 1
          ext a
          simp
        exact hcard ▸ hbd S hS
    _ = fam.card * d := by simp

private lemma ncard_le_of_injective_fin {α : Type*} {s : Set α} {d : ℕ}
    (f : s → Fin d) (hf : Function.Injective f) : s.ncard ≤ d := by
  have hcard : Nat.card s ≤ Nat.card (Fin d) := Nat.card_le_card_of_injective f hf
  simpa [Set.ncard_def] using hcard

private lemma ncard_le_one_of_subsingleton {α : Type*} {s : Set α}
    (hs : s.Subsingleton) : s.ncard ≤ 1 :=
  ncard_le_of_injective_fin (fun _ ↦ 0) fun x y _ ↦ Subtype.ext (hs x.2 y.2)

/-- Induced-subgraph monotonicity of `FinGraph.complete` in `n`. -/
theorem FinGraph.complete_isIndContained_of_le {m n : ℕ} (hmn : m ≤ n) :
    (FinGraph.complete m).2 ⊴ (FinGraph.complete n).2 := by
  have hsub : (⊤ : SimpleGraph (Fin m)) ⊴ (⊤ : SimpleGraph (Fin n)) :=
    ⟨⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩, fun {a b} ↦ by simp [Fin.ext_iff]⟩⟩
  simpa using hsub

/-- Induced-subgraph monotonicity of `FinGraph.star` in `n`. -/
theorem FinGraph.star_isIndContained_of_le {m n : ℕ} (hmn : m ≤ n) :
    (FinGraph.star m).2 ⊴ (FinGraph.star n).2 := by
  have hiso : optionStarGraph m ⊴ optionStarGraph n := by
    refine ⟨⟨⟨Option.map (Fin.castLE hmn), Option.map_injective (Fin.castLE_injective hmn)⟩,
      fun {u v} ↦ ?_⟩⟩
    rcases u with _ | i <;> rcases v with _ | j <;> simp [optionStarGraph_adj]
  exact ((FinGraph.starIsoOptionStarGraph m).isIndContained.trans hiso).trans
    (FinGraph.starIsoOptionStarGraph n).symm.isIndContained

/-- Induced-subgraph monotonicity of `FinGraph.path` in `n`. -/
theorem FinGraph.path_isIndContained_of_le {m n : ℕ} (hmn : m ≤ n) :
    (FinGraph.path m).2 ⊴ (FinGraph.path n).2 := by
  have hsub : pathGraph m ⊴ pathGraph n :=
    ⟨⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩, fun {a b} ↦ by simp [pathGraph_adj]⟩⟩
  simpa using hsub

/-! ### 2. Complete Graphs $K_n$ -/

private lemma ncard_le_two_of_isInducedSPSet_top {n : ℕ} {S : Set (Fin n)}
    (hS : IsInducedSPSet (⊤ : SimpleGraph (Fin n)) S) : S.ncard ≤ 2 := by
  obtain ⟨c⟩ := hS.isBipartite
  refine ncard_le_of_injective_fin c fun u v huv ↦ by_contra fun hne ↦ ?_
  have hadj : ((⊤ : SimpleGraph (Fin n)).induce S).Adj u v := Subtype.coe_ne_coe.mpr hne
  exact c.valid hadj huv

/-- Exact induced SP-cover number of the complete graph $K_n$ for $n \ge 2$:
$\mathrm{inspc}(K_n) = \lceil n/2 \rceil$. -/
theorem inspc_complete {n : ℕ} (hn : 2 ≤ n) :
    inspc (⊤ : SimpleGraph (Fin n)) = (n + 1) / 2 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine le_antisymm ?_ ?_
  · let block : Fin ((m + 2 + 1) / 2) → Set (Fin (m + 2)) :=
      fun i ↦ {x : Fin (m + 2) | x.val / 2 = i.val}
    let fam : Finset (Set (Fin (m + 2))) := Finset.univ.image block
    have hcov : IsInducedCover (⊤ : SimpleGraph (Fin (m + 2))) familySP fam := by
      rw [isInducedCover_familySP_iff]
      refine ⟨fun S hS ↦ ?_, fun v ↦ ?_⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
        have hi : 2 * i.val < m + 2 := by omega
        let c : Fin (m + 2) := ⟨2 * i.val, hi⟩
        have hc : c ∈ block i := by simp only [block, Set.mem_ofPred_eq, c]; omega
        have hadj : ∀ u ∈ block i, u ≠ c → (⊤ : SimpleGraph (Fin (m + 2))).Adj c u :=
          fun u _ hne ↦ hne.symm
        have hind : ∀ u ∈ block i, u ≠ c → ∀ v ∈ block i, v ≠ c →
            ¬ (⊤ : SimpleGraph (Fin (m + 2))).Adj u v := by
          intro u hu huc v hv hvc
          have hu' : u.val = 2 * i.val + 1 := by
            have : u.val / 2 = i.val := hu
            have : u.val ≠ 2 * i.val := fun h ↦ huc (Fin.ext h)
            omega
          have hv' : v.val = 2 * i.val + 1 := by
            have : v.val / 2 = i.val := hv
            have : v.val ≠ 2 * i.val := fun h ↦ hvc (Fin.ext h)
            omega
          have huv : u = v := Fin.ext (hu'.trans hv'.symm)
          simp [huv]
        exact (isInducedStarSet_of_center hc hadj hind).isInducedSPSet
      · exact ⟨block ⟨v.val / 2, by omega⟩,
          Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩
    have hle : fam.card ≤ (m + 2 + 1) / 2 :=
      Finset.card_image_le.trans_eq (Finset.card_fin ((m + 2 + 1) / 2))
    exact (inspc_le_of_isInducedCover hcov).trans hle
  · obtain ⟨fam, hcard, hcov⟩ :=
      exists_isInducedSPCover_card_eq_inspc (⊤ : SimpleGraph (Fin (m + 2)))
    rw [isInducedCover_familySP_iff] at hcov
    have hcnt := card_le_mul_card_of_cover fam id 2 hcov.2 fun S hS ↦ by
      simpa using ncard_le_two_of_isInducedSPSet_top (hcov.1 S hS)
    rw [Fintype.card_fin, hcard] at hcnt
    omega

/-- `FinGraph.complete` specialization of `inspc_complete`. -/
theorem inspc_finGraph_complete {n : ℕ} (hn : 2 ≤ n) :
    inspc (FinGraph.complete n).2 = (n + 1) / 2 := by
  simpa using inspc_complete hn

/-! ### 3. Subdivided Stars $S^*_n$ -/

private lemma eq_some_false_of_subdividedStarOneGraph_adj_true {n : ℕ} {i : Fin n}
    {w : Option (Fin n × Bool)}
    (hadj : (subdividedStarOneGraph n).Adj w (some (i, true))) :
    w = some (i, false) := by
  rcases w with _ | ⟨j, _ | _⟩
  · simp [subdividedStarOneGraph_adj_none_some] at hadj
  · have h := (subdividedStarOneGraph_adj_some_some n (j, false) (i, true)).mp hadj
    exact congrArg (fun x ↦ some (x, false)) h.1
  · have h := (subdividedStarOneGraph_adj_some_some n (j, true) (i, true)).mp hadj
    exact absurd rfl h.2

private lemma ncard_leaves_le_two_of_isInducedSPSet_subdividedStarOne {n : ℕ}
    {S : Set (Option (Fin n × Bool))}
    (hS : IsInducedSPSet (subdividedStarOneGraph n) S) :
    ({i : Fin n | some (i, true) ∈ S}).ncard ≤ 2 := by
  rcases hS with ⟨k, ⟨e⟩⟩ | ⟨k, hk, ⟨e⟩⟩
  · have hsub : ({i : Fin n | some (i, true) ∈ S}).Subsingleton := by
      intro i₁ hi₁ i₂ hi₂
      by_contra hne
      let u₁ : S := ⟨some (i₁, true), hi₁⟩
      let u₂ : S := ⟨some (i₂, true), hi₂⟩
      have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (Prod.mk.inj (Option.some.inj (congrArg Subtype.val h))).1
      have hnadj : ¬ ((subdividedStarOneGraph n).induce S).Adj u₁ u₂ := by
        change ¬ (subdividedStarOneGraph n).Adj (some (i₁, true)) (some (i₂, true))
        simp [subdividedStarOneGraph_adj_some_some]
      rcases h1 : e u₁ with _ | j₁
      · have he2 : e u₂ ≠ none := fun h2 ↦ hu_ne (e.injective (h1.trans h2.symm))
        obtain ⟨j₂, hj₂⟩ := Option.ne_none_iff_exists'.mp he2
        have hadj : (optionStarGraph k).Adj (e u₁) (e u₂) := by
          rw [h1, hj₂]
          exact optionStarGraph_adj_none_some k j₂
        exact hnadj (e.map_adj_iff.mp hadj)
      · rcases h2 : e u₂ with _ | j₂
        · have hadj : (optionStarGraph k).Adj (e u₁) (e u₂) := by
            rw [h1, h2]
            exact optionStarGraph_adj_some_none k j₁
          exact hnadj (e.map_adj_iff.mp hadj)
        · let w : S := e.symm none
          have hadj1 : (subdividedStarOneGraph n).Adj w.1 (some (i₁, true)) := by
            change ((subdividedStarOneGraph n).induce S).Adj (e.symm none) u₁
            rw [← e.map_adj_iff, e.apply_symm_apply, h1]
            exact optionStarGraph_adj_none_some k j₁
          have hadj2 : (subdividedStarOneGraph n).Adj w.1 (some (i₂, true)) := by
            change ((subdividedStarOneGraph n).induce S).Adj (e.symm none) u₂
            rw [← e.map_adj_iff, e.apply_symm_apply, h2]
            exact optionStarGraph_adj_none_some k j₂
          have hw1 := eq_some_false_of_subdividedStarOneGraph_adj_true hadj1
          have hw2 := eq_some_false_of_subdividedStarOneGraph_adj_true hadj2
          have heq := (Prod.mk.inj (Option.some.inj (hw1.symm.trans hw2))).1
          exact hne heq
    exact (ncard_le_one_of_subsingleton hsub).trans (by omega)
  · have hend : ∀ (i : Fin n) (hi : some (i, true) ∈ S),
        (e ⟨some (i, true), hi⟩).val = 0 ∨ (e ⟨some (i, true), hi⟩).val + 1 = k := by
      intro i hi
      by_contra hnot
      let m := e ⟨some (i, true), hi⟩
      have hm1 : 1 ≤ m.val := by omega
      have hm2 : m.val + 1 < k := by omega
      let m₁ : Fin k := ⟨m.val - 1, by omega⟩
      let m₂ : Fin k := ⟨m.val + 1, hm2⟩
      have hadj1 : (pathGraph k).Adj m₁ m := by
        rw [pathGraph_adj]; left; dsimp [m₁, m]; omega
      have hadj2 : (pathGraph k).Adj m₂ m := by
        rw [pathGraph_adj]; right; dsimp [m₂, m]
      have hsub1 : (subdividedStarOneGraph n).Adj (e.symm m₁).1 (some (i, true)) := by
        change ((subdividedStarOneGraph n).induce S).Adj (e.symm m₁) ⟨some (i, true), hi⟩
        exact e.map_adj_iff.mp (by simpa [m] using hadj1)
      have hsub2 : (subdividedStarOneGraph n).Adj (e.symm m₂).1 (some (i, true)) := by
        change ((subdividedStarOneGraph n).induce S).Adj (e.symm m₂) ⟨some (i, true), hi⟩
        exact e.map_adj_iff.mp (by simpa [m] using hadj2)
      have hw1 := eq_some_false_of_subdividedStarOneGraph_adj_true hsub1
      have hw2 := eq_some_false_of_subdividedStarOneGraph_adj_true hsub2
      have heq : m₁ = m₂ := e.symm.injective (Subtype.ext (hw1.trans hw2.symm))
      have hval : m₁.val = m₂.val := congrArg Fin.val heq
      dsimp [m₁, m₂] at hval
      omega
    let φ : ({i : Fin n | some (i, true) ∈ S} : Set (Fin n)) → Fin 2 :=
      fun x ↦ if (e ⟨some (x.1, true), x.2⟩).val = 0 then 0 else 1
    refine ncard_le_of_injective_fin φ fun x y hxy ↦ ?_
    have hx := hend x.1 x.2
    have hy := hend y.1 y.2
    have hval : (e ⟨some (x.1, true), x.2⟩).val = (e ⟨some (y.1, true), y.2⟩).val := by
      dsimp [φ] at hxy
      split_ifs at hxy with hx0 hy0 <;> simp_all; omega
    have heq := e.injective (Fin.ext hval)
    exact Subtype.ext (Prod.mk.inj (Option.some.inj (congrArg Subtype.val heq))).1

private lemma isInducedPathSet_subdividedStarOne_five {n : ℕ} (i : Fin ((n + 1) / 2))
    (h : 2 * i.val + 1 < n) :
    IsInducedPathSet (subdividedStarOneGraph n)
      {u : Option (Fin n × Bool) | u = none ∨ ∃ p, u = some p ∧ p.1.val / 2 = i.val} := by
  let i0 : Fin n := ⟨2 * i.val, by omega⟩
  let i1 : Fin n := ⟨2 * i.val + 1, h⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let f : Fin 5 → Option (Fin n × Bool)
    | 0 => some (i0, true)
    | 1 => some (i0, false)
    | 2 => none
    | 3 => some (i1, false)
    | 4 => some (i1, true)
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f, hi01.symm]
  have hf_adj : ∀ {a b : Fin 5},
      (subdividedStarOneGraph n).Adj (f a) (f b) ↔ (pathGraph 5).Adj a b := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [f, pathGraph_adj, subdividedStarOneGraph_adj_none_some,
        subdividedStarOneGraph_adj_some_none, subdividedStarOneGraph_adj_some_some,
        hi01, hi01.symm]
  have hrange : Set.range f =
      {u : Option (Fin n × Bool) | u = none ∨ ∃ p, u = some p ∧ p.1.val / 2 = i.val} := by
    ext u
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k
      · right; exact ⟨(i0, true), rfl, by dsimp [i0]; omega⟩
      · right; exact ⟨(i0, false), rfl, by dsimp [i0]; omega⟩
      · left; rfl
      · right; exact ⟨(i1, false), rfl, by dsimp [i1]; omega⟩
      · right; exact ⟨(i1, true), rfl, by dsimp [i1]; omega⟩
    · rintro (rfl | ⟨⟨j, b⟩, rfl, hj⟩)
      · exact ⟨2, rfl⟩
      · dsimp at hj
        have hj_cases : j = i0 ∨ j = i1 := by
          have : j.val = 2 * i.val ∨ j.val = 2 * i.val + 1 := by omega
          rcases this with h0 | h1
          · left; exact Fin.ext h0
          · right; exact Fin.ext h1
        rcases hj_cases with rfl | rfl <;> rcases b with _ | _
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
  rw [← hrange]
  exact isInducedPathSet_range_of_embedding (by omega) ⟨⟨f, hf_inj⟩, hf_adj⟩

private lemma isInducedPathSet_subdividedStarOne_three {n : ℕ} (i : Fin ((n + 1) / 2))
    (h : ¬ (2 * i.val + 1 < n)) :
    IsInducedPathSet (subdividedStarOneGraph n)
      {u : Option (Fin n × Bool) | u = none ∨ ∃ p, u = some p ∧ p.1.val / 2 = i.val} := by
  have hi2 : 2 * i.val < n := by omega
  let i0 : Fin n := ⟨2 * i.val, hi2⟩
  let f : Fin 3 → Option (Fin n × Bool)
    | 0 => none
    | 1 => some (i0, false)
    | 2 => some (i0, true)
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have hf_adj : ∀ {a b : Fin 3},
      (subdividedStarOneGraph n).Adj (f a) (f b) ↔ (pathGraph 3).Adj a b := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [f, pathGraph_adj, subdividedStarOneGraph_adj_none_some,
        subdividedStarOneGraph_adj_some_none, subdividedStarOneGraph_adj_some_some]
  have hrange : Set.range f =
      {u : Option (Fin n × Bool) | u = none ∨ ∃ p, u = some p ∧ p.1.val / 2 = i.val} := by
    ext u
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k
      · left; rfl
      · right; exact ⟨(i0, false), rfl, by dsimp [i0]; omega⟩
      · right; exact ⟨(i0, true), rfl, by dsimp [i0]; omega⟩
    · rintro (rfl | ⟨⟨j, b⟩, rfl, hj⟩)
      · exact ⟨0, rfl⟩
      · dsimp at hj
        have hj0 : j = i0 := Fin.ext (by dsimp [i0]; omega)
        subst hj0
        cases b
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
  rw [← hrange]
  exact isInducedPathSet_range_of_embedding (by omega) ⟨⟨f, hf_inj⟩, hf_adj⟩

/-- Exact induced SP-cover number of the subdivided star $S^*_n$ for $n \ge 2$:
$\mathrm{inspc}(S^*_n) = \lceil n/2 \rceil$. -/
theorem inspc_subdividedStarOneGraph {n : ℕ} (hn : 2 ≤ n) :
    inspc (subdividedStarOneGraph n) = (n + 1) / 2 := by
  classical
  refine le_antisymm ?_ ?_
  · let block : Fin ((n + 1) / 2) → Set (Option (Fin n × Bool)) :=
      fun i ↦ {u | u = none ∨ ∃ p, u = some p ∧ p.1.val / 2 = i.val}
    let fam : Finset (Set (Option (Fin n × Bool))) := Finset.univ.image block
    have hcov : IsInducedCover (subdividedStarOneGraph n) familySP fam := by
      rw [isInducedCover_familySP_iff]
      refine ⟨fun S hS ↦ ?_, fun v ↦ ?_⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
        by_cases h : 2 * i.val + 1 < n
        · exact (isInducedPathSet_subdividedStarOne_five i h).isInducedSPSet
        · exact (isInducedPathSet_subdividedStarOne_three i h).isInducedSPSet
      · rcases v with _ | ⟨j, b⟩
        · exact ⟨block ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), Or.inl rfl⟩
        · exact ⟨block ⟨j.val / 2, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
            Or.inr ⟨(j, b), rfl, rfl⟩⟩
    have hle : fam.card ≤ (n + 1) / 2 :=
      Finset.card_image_le.trans_eq (Finset.card_fin ((n + 1) / 2))
    exact (inspc_le_of_isInducedCover hcov).trans hle
  · obtain ⟨fam, hcard, hcov⟩ := exists_isInducedSPCover_card_eq_inspc (subdividedStarOneGraph n)
    rw [isInducedCover_familySP_iff] at hcov
    have hcnt := card_le_mul_card_of_cover fam (fun i : Fin n ↦ some (i, true)) 2
      (fun i ↦ hcov.2 (some (i, true)))
      fun S hS ↦ ncard_leaves_le_two_of_isInducedSPSet_subdividedStarOne (hcov.1 S hS)
    rw [Fintype.card_fin, hcard] at hcnt
    omega

/-- `FinGraph.subdividedStarOne` specialization of `inspc_subdividedStarOneGraph`. -/
theorem inspc_finGraph_subdividedStarOne {n : ℕ} (hn : 2 ≤ n) :
    inspc (FinGraph.subdividedStarOne n).2 = (n + 1) / 2 := by
  rw [Iso.inspc_eq (FinGraph.isoSubdividedStarOne n)]
  exact inspc_subdividedStarOneGraph hn

/-! ### 4. Triangle Stars $\tilde{S}_n$ -/

private lemma exists_bool_eq_of_walk_triangleStar {n : ℕ} {A : Set (Option (Fin n × Bool))}
    (hnone : none ∉ A) {i : Fin n} {a b : A}
    (p : ((triangleStarGraph n).induce A).Walk a b) (ha : ∃ b₀, a.1 = some (i, b₀)) :
    ∃ b₁, b.1 = some (i, b₁) := by
  induction p with
  | nil => exact ha
  | @cons u v w huv q ih =>
    obtain ⟨b₀, hu⟩ := ha
    have hv_ne : v.1 ≠ none := fun h ↦ hnone (h ▸ v.2)
    obtain ⟨⟨j, b'⟩, hv⟩ := Option.ne_none_iff_exists'.mp hv_ne
    have hadj : (triangleStarGraph n).Adj (some (i, b₀)) (some (j, b')) := by
      rw [← hu, ← hv]; exact huv
    have hij : i = j := ((triangleStarGraph_adj_some_some n (i, b₀) (j, b')).mp hadj).1
    exact ih ⟨b', hij ▸ hv⟩

/-- Exact induced SP-partition number of the triangle star $\tilde{S}_n$ for $n \ge 2$:
$\mathrm{inspp}(\tilde{S}_n) = n + 1$. -/
theorem inspp_triangleStarGraph {n : ℕ} (hn : 2 ≤ n) :
    inspp (triangleStarGraph n) = n + 1 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine le_antisymm ?_ ?_
  · let pair : Fin (m + 2) → Set (Option (Fin (m + 2) × Bool)) :=
      fun i ↦ {some (i, false), some (i, true)}
    let pairs : Finset (Set (Option (Fin (m + 2) × Bool))) := Finset.univ.image pair
    let fam : Finset (Set (Option (Fin (m + 2) × Bool))) := insert ({none} : Set _) pairs
    have hpart : IsInducedPartition (triangleStarGraph (m + 2)) familySP fam := by
      rw [isInducedPartition_familySP_iff]
      refine ⟨⟨fun S hS ↦ ?_, fun v ↦ ?_⟩, ?_⟩
      · rcases Finset.mem_insert.mp hS with rfl | hSp
        · exact isInducedSPSet_singleton (triangleStarGraph (m + 2)) none
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hSp
          have hc : some (i, false) ∈ pair i := Set.mem_insert _ _
          have hadj : ∀ u ∈ pair i, u ≠ some (i, false) →
              (triangleStarGraph (m + 2)).Adj (some (i, false)) u := by
            intro u hu hne
            rcases hu with rfl | hu
            · exact absurd rfl hne
            · rw [Set.mem_singleton_iff.mp hu]
              simp
          have hind : ∀ u ∈ pair i, u ≠ some (i, false) → ∀ v ∈ pair i, v ≠ some (i, false) →
              ¬ (triangleStarGraph (m + 2)).Adj u v := by
            intro u hu huc v hv hvc
            have hu1 : u = some (i, true) := hu.resolve_left huc
            have hv1 : v = some (i, true) := hv.resolve_left hvc
            rw [hu1, hv1]
            simp
          exact (isInducedStarSet_of_center hc hadj hind).isInducedSPSet
      · rcases v with _ | ⟨i, _ | _⟩
        · exact ⟨{none}, Finset.mem_insert_self _ _, Set.mem_singleton _⟩
        · exact ⟨pair i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
            Set.mem_insert _ _⟩
        · exact ⟨pair i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
            Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
      · intro S₁ hS₁ S₂ hS₂ hne
        rcases Finset.mem_insert.mp hS₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp hS₂ with rfl | h2
        · exact absurd rfl hne
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h2
          exact Set.disjoint_singleton_left.mpr (by simp [pair])
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h1
          exact Set.disjoint_singleton_right.mpr (by simp [pair])
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h2
          have hij : i ≠ j := fun h ↦ hne (congrArg pair h)
          exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
            rcases hx₁ with rfl | hx₁ <;> rcases hx₂ with hx₂ | hx₂
            · exact hij (Prod.mk.inj (Option.some.inj hx₂)).1
            · exact hij (Prod.mk.inj (Option.some.inj (Set.mem_singleton_iff.mp hx₂))).1
            · exact hij (Prod.mk.inj (Option.some.inj ((Set.mem_singleton_iff.mp hx₁).symm.trans
                hx₂))).1
            · exact hij (Prod.mk.inj (Option.some.inj ((Set.mem_singleton_iff.mp hx₁).symm.trans
                (Set.mem_singleton_iff.mp hx₂)))).1
    have hle : fam.card ≤ m + 2 + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        (Finset.card_image_le.trans_eq (Finset.card_fin (m + 2))) 1)
    exact (inspp_le_of_isInducedPartition hpart).trans hle
  · obtain ⟨fam, hcard, hpart⟩ :=
      exists_isInducedSPPartition_card_eq_inspp (triangleStarGraph (m + 2))
    rw [isInducedPartition_familySP_iff] at hpart
    obtain ⟨S₀, hS₀_mem, hnone_S₀⟩ := hpart.1.2 none
    have hnot_both : ∀ i : Fin (m + 2), ¬ (some (i, false) ∈ S₀ ∧ some (i, true) ∈ S₀) := by
      intro i ⟨hf, ht⟩
      obtain ⟨c⟩ := (hpart.1.1 S₀ hS₀_mem).isBipartite
      have h01 : c ⟨none, hnone_S₀⟩ ≠ c ⟨some (i, false), hf⟩ :=
        c.valid (triangleStarGraph_adj_none_some (m + 2) (i, false))
      have h02 : c ⟨none, hnone_S₀⟩ ≠ c ⟨some (i, true), ht⟩ :=
        c.valid (triangleStarGraph_adj_none_some (m + 2) (i, true))
      have h12 : c ⟨some (i, false), hf⟩ ≠ c ⟨some (i, true), ht⟩ :=
        c.valid (by simp [triangleStarGraph_adj_some_some])
      omega
    let w : Fin (m + 2) → Fin (m + 2) × Bool :=
      fun i ↦ if some (i, false) ∈ S₀ then (i, true) else (i, false)
    have hw_fst : ∀ i : Fin (m + 2), (w i).1 = i := fun i ↦ by dsimp [w]; split_ifs <;> rfl
    have hw_not_mem : ∀ i : Fin (m + 2), some (w i) ∉ S₀ := fun i ↦ by
      dsimp [w]
      split_ifs with h
      · exact fun ht ↦ hnot_both i ⟨h, ht⟩
      · exact h
    let S : Fin (m + 2) → Set (Option (Fin (m + 2) × Bool)) :=
      fun i ↦ (hpart.1.2 (some (w i))).choose
    have hS_mem : ∀ i : Fin (m + 2), S i ∈ fam :=
      fun i ↦ (hpart.1.2 (some (w i))).choose_spec.1
    have hw_mem : ∀ i : Fin (m + 2), some (w i) ∈ S i :=
      fun i ↦ (hpart.1.2 (some (w i))).choose_spec.2
    have hS_ne : ∀ i : Fin (m + 2), S i ≠ S₀ :=
      fun i heq ↦ hw_not_mem i (heq ▸ hw_mem i)
    have hnone_not_mem : ∀ i : Fin (m + 2), none ∉ S i := fun i hnone ↦
      Set.disjoint_left.mp (hpart.2 (hS_mem i) hS₀_mem (hS_ne i)) hnone hnone_S₀
    have hS_sub : ∀ (i : Fin (m + 2)) (u : Option (Fin (m + 2) × Bool)),
        u ∈ S i → ∃ b, u = some (i, b) := by
      intro i u hu
      obtain ⟨p⟩ := (hpart.1.1 (S i) (hS_mem i)).connected.preconnected
        ⟨some (w i), hw_mem i⟩ ⟨u, hu⟩
      exact exists_bool_eq_of_walk_triangleStar (hnone_not_mem i) p
        ⟨(w i).2, congrArg some (Prod.ext (hw_fst i) rfl)⟩
    have hS_inj : Function.Injective S := by
      intro i j hij
      have hmem : some (w j) ∈ S i := hij ▸ hw_mem j
      obtain ⟨b, hb⟩ := hS_sub i (some (w j)) hmem
      have h1 := (Prod.mk.inj (Option.some.inj hb)).1
      exact ((hw_fst j).symm.trans h1).symm
    let img := Finset.univ.image S
    have hnot_img : S₀ ∉ img := by
      simp only [img, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i heq
      exact hS_ne i heq
    have hsub_fam : insert S₀ img ⊆ fam := by
      intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hTi
      · exact hS₀_mem
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hTi
        exact hS_mem i
    have hcard_le : m + 2 + 1 ≤ (insert S₀ img).card := by
      rw [Finset.card_insert_of_notMem hnot_img,
        Finset.card_image_of_injective _ hS_inj, Finset.card_fin]
    exact hcard_le.trans ((Finset.card_le_card hsub_fam).trans_eq hcard)

/-- `FinGraph.triangleStar` specialization of `inspp_triangleStarGraph`. -/
theorem inspp_finGraph_triangleStar {n : ℕ} (hn : 2 ≤ n) :
    inspp (FinGraph.triangleStar n).2 = n + 1 := by
  rw [Iso.inspp_eq (FinGraph.isoTriangleStar n)]
  exact inspp_triangleStarGraph hn

/-! ### 5. Stars $K_{1,n}$ -/

private lemma ncard_le_two_of_isInducedPathSet_optionStarGraph {n : ℕ}
    {S : Set (Option (Fin n))} (hS : IsInducedPathSet (optionStarGraph n) S) :
    ({i : Fin n | some i ∈ S}).ncard ≤ 2 := by
  by_cases hnone : none ∈ S
  · obtain ⟨k, _, ⟨e⟩⟩ := hS
    let m : Fin k := e ⟨none, hnone⟩
    have hadj : ∀ (i : Fin n) (hi : some i ∈ S),
        (e ⟨some i, hi⟩).val + 1 = m.val ∨ m.val + 1 = (e ⟨some i, hi⟩).val := by
      intro i hi
      have h1 : ((optionStarGraph n).induce S).Adj ⟨none, hnone⟩ ⟨some i, hi⟩ :=
        optionStarGraph_adj_none_some n i
      have h2 : (pathGraph k).Adj m (e ⟨some i, hi⟩) := e.map_adj_iff.mpr h1
      rw [pathGraph_adj, or_comm] at h2
      exact h2
    let φ : ({i : Fin n | some i ∈ S} : Set (Fin n)) → Fin 2 :=
      fun x ↦ if (e ⟨some x.1, x.2⟩).val + 1 = m.val then 0 else 1
    refine ncard_le_of_injective_fin φ fun x y hxy ↦ ?_
    have hx := hadj x.1 x.2
    have hy := hadj y.1 y.2
    have hval : (e ⟨some x.1, x.2⟩).val = (e ⟨some y.1, y.2⟩).val := by
      dsimp [φ] at hxy
      split_ifs at hxy with hx0 hy0 <;> simp_all; omega
    have heq := e.injective (Fin.ext hval)
    exact Subtype.ext (Option.some.inj (congrArg Subtype.val heq))
  · have hsub : ({i : Fin n | some i ∈ S}).Subsingleton := by
      intro i₁ hi₁ i₂ hi₂
      obtain ⟨p⟩ := hS.connected.preconnected ⟨some i₁, hi₁⟩ ⟨some i₂, hi₂⟩
      cases p with
      | nil => exact rfl
      | @cons _ c _ hadj _ =>
        have hc_ne : c.1 ≠ none := fun h ↦ hnone (h ▸ c.2)
        obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hc_ne
        have hadj' : (optionStarGraph n).Adj (some i₁) (some j) := by
          rw [← hj]; exact hadj
        exact absurd hadj' (not_optionStarGraph_adj_some_some n i₁ j)
    exact (ncard_le_one_of_subsingleton hsub).trans (by omega)

private lemma isInducedPathSet_optionStarGraph_three {n : ℕ} (i : Fin ((n + 1) / 2))
    (h : 2 * i.val + 1 < n) :
    IsInducedPathSet (optionStarGraph n)
      {u : Option (Fin n) | u = none ∨ ∃ j, u = some j ∧ j.val / 2 = i.val} := by
  let i0 : Fin n := ⟨2 * i.val, by omega⟩
  let i1 : Fin n := ⟨2 * i.val + 1, h⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let f : Fin 3 → Option (Fin n)
    | 0 => some i0
    | 1 => none
    | 2 => some i1
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f, hi01.symm]
  have hf_adj : ∀ {a b : Fin 3},
      (optionStarGraph n).Adj (f a) (f b) ↔ (pathGraph 3).Adj a b := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [f, pathGraph_adj, optionStarGraph_adj_none_some,
        optionStarGraph_adj_some_none, not_optionStarGraph_adj_some_some]
  have hrange : Set.range f =
      {u : Option (Fin n) | u = none ∨ ∃ j, u = some j ∧ j.val / 2 = i.val} := by
    ext u
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k
      · right; exact ⟨i0, rfl, by dsimp [i0]; omega⟩
      · left; rfl
      · right; exact ⟨i1, rfl, by dsimp [i1]; omega⟩
    · rintro (rfl | ⟨j, rfl, hj⟩)
      · exact ⟨1, rfl⟩
      · have hj_cases : j.val = 2 * i.val ∨ j.val = 2 * i.val + 1 := by omega
        rcases hj_cases with h0 | h1
        · exact ⟨0, congrArg some (Fin.ext h0.symm)⟩
        · exact ⟨2, congrArg some (Fin.ext h1.symm)⟩
  rw [← hrange]
  exact isInducedPathSet_range_of_embedding (by omega) ⟨⟨f, hf_inj⟩, hf_adj⟩

private lemma isInducedPathSet_optionStarGraph_two {n : ℕ} (i : Fin ((n + 1) / 2))
    (h : ¬ (2 * i.val + 1 < n)) :
    IsInducedPathSet (optionStarGraph n)
      {u : Option (Fin n) | u = none ∨ ∃ j, u = some j ∧ j.val / 2 = i.val} := by
  let i0 : Fin n := ⟨2 * i.val, by omega⟩
  let f : Fin 2 → Option (Fin n)
    | 0 => none
    | 1 => some i0
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have hf_adj : ∀ {a b : Fin 2},
      (optionStarGraph n).Adj (f a) (f b) ↔ (pathGraph 2).Adj a b := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [f, pathGraph_adj, optionStarGraph_adj_none_some, optionStarGraph_adj_some_none]
  have hrange : Set.range f =
      {u : Option (Fin n) | u = none ∨ ∃ j, u = some j ∧ j.val / 2 = i.val} := by
    ext u
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k
      · left; rfl
      · right; exact ⟨i0, rfl, by dsimp [i0]; omega⟩
    · rintro (rfl | ⟨j, rfl, hj⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨1, congrArg some (Fin.ext (by dsimp [i0]; omega))⟩
  rw [← hrange]
  exact isInducedPathSet_range_of_embedding (by omega) ⟨⟨f, hf_inj⟩, hf_adj⟩

/-- Exact induced path cover number of the star $K_{1,n}$ (`optionStarGraph n`) for $n \ge 2$:
$\mathrm{inpc}(K_{1,n}) = \lceil n/2 \rceil$. -/
theorem inpc_optionStarGraph {n : ℕ} (hn : 2 ≤ n) :
    inpc (optionStarGraph n) = (n + 1) / 2 := by
  classical
  refine le_antisymm ?_ ?_
  · let block : Fin ((n + 1) / 2) → Set (Option (Fin n)) :=
      fun i ↦ {u | u = none ∨ ∃ j, u = some j ∧ j.val / 2 = i.val}
    let fam : Finset (Set (Option (Fin n))) := Finset.univ.image block
    have hcov : IsInducedCover (optionStarGraph n) familyPath fam := by
      rw [isInducedCover_familyPath_iff]
      refine ⟨fun S hS ↦ ?_, fun v ↦ ?_⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
        by_cases h : 2 * i.val + 1 < n
        · exact isInducedPathSet_optionStarGraph_three i h
        · exact isInducedPathSet_optionStarGraph_two i h
      · rcases v with _ | j
        · exact ⟨block ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), Or.inl rfl⟩
        · exact ⟨block ⟨j.val / 2, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
            Or.inr ⟨j, rfl, rfl⟩⟩
    have hle : fam.card ≤ (n + 1) / 2 :=
      Finset.card_image_le.trans_eq (Finset.card_fin ((n + 1) / 2))
    exact (inpc_le_of_isInducedCover hcov).trans hle
  · obtain ⟨fam, hcard, hcov⟩ := exists_isInducedPathCover_card_eq_inpc (optionStarGraph n)
    rw [isInducedCover_familyPath_iff] at hcov
    have hcnt := card_le_mul_card_of_cover fam some 2 (fun i ↦ hcov.2 (some i))
      fun S hS ↦ ncard_le_two_of_isInducedPathSet_optionStarGraph (hcov.1 S hS)
    rw [Fintype.card_fin, hcard] at hcnt
    omega

/-- `FinGraph.star` specialization of `inpc_optionStarGraph`. -/
theorem inpc_finGraph_star {n : ℕ} (hn : 2 ≤ n) :
    inpc (FinGraph.star n).2 = (n + 1) / 2 := by
  simpa using (Iso.inpc_eq (FinGraph.starIsoOptionStarGraph n)).trans (inpc_optionStarGraph hn)

/-! ### 6. Paths $P_n$ -/

private lemma ncard_le_three_of_isInducedStarSet_pathGraph {n : ℕ} {S : Set (Fin n)}
    (hS : IsInducedStarSet (pathGraph n) S) : S.ncard ≤ 3 := by
  obtain ⟨k, ⟨e⟩⟩ := hS
  let c : Fin n := (e.symm none).1
  have hadj_or : ∀ (v : Fin n) (hv : v ∈ S),
      v.val = c.val ∨ c.val + 1 = v.val ∨ v.val + 1 = c.val := by
    intro v hv
    by_cases hvc : v = c
    · exact Or.inl (congrArg Fin.val hvc)
    · have hne : (⟨v, hv⟩ : S) ≠ e.symm none := fun h ↦ hvc (congrArg Subtype.val h)
      have hene : e ⟨v, hv⟩ ≠ none := fun h ↦ hne (e.injective (by simpa using h))
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hene
      have hstar : (optionStarGraph k).Adj none (e ⟨v, hv⟩) := by
        rw [hj]; exact optionStarGraph_adj_none_some k j
      have hadj : (pathGraph n).Adj c v := by
        change ((pathGraph n).induce S).Adj (e.symm none) ⟨v, hv⟩
        rw [← e.map_adj_iff, e.apply_symm_apply]
        exact hstar
      exact Or.inr (pathGraph_adj.mp hadj)
  let φ : S → Fin 3 :=
    fun x ↦ if x.1.val = c.val then 0 else if c.val + 1 = x.1.val then 1 else 2
  refine ncard_le_of_injective_fin φ fun x y hxy ↦ ?_
  have hx := hadj_or x.1 x.2
  have hy := hadj_or y.1 y.2
  have hval : x.1.val = y.1.val := by
    dsimp [φ] at hxy
    split_ifs at hxy with hx0 hx1 hy0 hy1 <;> simp_all; omega
  exact Subtype.ext (Fin.ext hval)

private lemma isInducedStarSet_pathGraph_block {n : ℕ} (i : Fin ((n + 2) / 3)) :
    IsInducedStarSet (pathGraph n) {x : Fin n | x.val / 3 = i.val} := by
  by_cases h : 3 * i.val + 1 < n
  · let c : Fin n := ⟨3 * i.val + 1, h⟩
    have hc : c ∈ {x : Fin n | x.val / 3 = i.val} := by
      simp only [Set.mem_ofPred_eq, c]; omega
    have hadj : ∀ u ∈ {x : Fin n | x.val / 3 = i.val}, u ≠ c → (pathGraph n).Adj c u := by
      intro u hu hne
      rw [pathGraph_adj]
      have hu' : u.val / 3 = i.val := hu
      have hne' : u.val ≠ 3 * i.val + 1 := fun heq ↦ hne (Fin.ext heq)
      dsimp [c]
      omega
    have hind : ∀ u ∈ {x : Fin n | x.val / 3 = i.val}, u ≠ c →
        ∀ v ∈ {x : Fin n | x.val / 3 = i.val}, v ≠ c → ¬ (pathGraph n).Adj u v := by
      intro u hu huc v hv hvc hadj
      rw [pathGraph_adj] at hadj
      have hu' : u.val / 3 = i.val := hu
      have hv' : v.val / 3 = i.val := hv
      have huc' : u.val ≠ 3 * i.val + 1 := fun heq ↦ huc (Fin.ext heq)
      have hvc' : v.val ≠ 3 * i.val + 1 := fun heq ↦ hvc (Fin.ext heq)
      omega
    exact isInducedStarSet_of_center hc hadj hind
  · let c : Fin n := ⟨3 * i.val, by omega⟩
    have hc : c ∈ {x : Fin n | x.val / 3 = i.val} := by
      simp only [Set.mem_ofPred_eq, c]; omega
    have hadj : ∀ u ∈ {x : Fin n | x.val / 3 = i.val}, u ≠ c → (pathGraph n).Adj c u := by
      intro u hu hne
      have hu' : u.val / 3 = i.val := hu
      have hne' : u.val ≠ 3 * i.val := fun heq ↦ hne (Fin.ext heq)
      omega
    have hind : ∀ u ∈ {x : Fin n | x.val / 3 = i.val}, u ≠ c →
        ∀ v ∈ {x : Fin n | x.val / 3 = i.val}, v ≠ c → ¬ (pathGraph n).Adj u v := by
      intro u hu huc _ _ _ _
      have hu' : u.val / 3 = i.val := hu
      have huc' : u.val ≠ 3 * i.val := fun heq ↦ huc (Fin.ext heq)
      omega
    exact isInducedStarSet_of_center hc hadj hind

/-- Exact induced star cover number of the path graph $P_n$ for $n \ge 2$:
$\mathrm{insc}(P_n) = \lceil n/3 \rceil$. -/
theorem insc_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    insc (pathGraph n) = (n + 2) / 3 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine le_antisymm ?_ ?_
  · let block : Fin ((m + 2 + 2) / 3) → Set (Fin (m + 2)) :=
      fun i ↦ {x : Fin (m + 2) | x.val / 3 = i.val}
    let fam : Finset (Set (Fin (m + 2))) := Finset.univ.image block
    have hcov : IsInducedCover (pathGraph (m + 2)) familyStar fam := by
      rw [isInducedCover_familyStar_iff]
      refine ⟨fun S hS ↦ ?_, fun v ↦ ?_⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
        exact isInducedStarSet_pathGraph_block i
      · exact ⟨block ⟨v.val / 3, by omega⟩,
          Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩
    have hle : fam.card ≤ (m + 2 + 2) / 3 :=
      Finset.card_image_le.trans_eq (Finset.card_fin ((m + 2 + 2) / 3))
    exact (insc_le_of_isInducedCover hcov).trans hle
  · obtain ⟨fam, hcard, hcov⟩ := exists_isInducedStarCover_card_eq_insc (pathGraph (m + 2))
    rw [isInducedCover_familyStar_iff] at hcov
    have hcnt := card_le_mul_card_of_cover fam id 3 hcov.2 fun S hS ↦ by
      simpa using ncard_le_three_of_isInducedStarSet_pathGraph (hcov.1 S hS)
    rw [Fintype.card_fin, hcard] at hcnt
    omega

/-- `FinGraph.path` specialization of `insc_pathGraph`. -/
theorem insc_finGraph_path {n : ℕ} (hn : 2 ≤ n) :
    insc (FinGraph.path n).2 = (n + 2) / 3 := by
  simpa using insc_pathGraph hn

end Papers.arxiv_2205_14466
