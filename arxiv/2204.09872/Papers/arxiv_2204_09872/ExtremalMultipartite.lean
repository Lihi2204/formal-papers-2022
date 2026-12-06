module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakshith B. R., B. J. Manjunatha,
   "Reciprocal distance energy of complete multipartite graphs", arXiv:2204.09872 (v1),
   https://arxiv.org/abs/2204.09872v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Papers.arxiv_2204_09872.GraphMatrices
public import Papers.arxiv_2204_09872.PartitionedEnergy
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Extremal Complete Multipartite Graphs for Reciprocal Distance Energy

Formalization under standard Lean axioms of the complete split graph $CS(n, k)$ from Section 1
(line 92) and all results of Section 3 (Lemmas 3.1–3.2 and Theorem 3.3, lines 287–347) of
Rakshith B. R. and B. J. Manjunatha, *Reciprocal distance energy of complete multipartite graphs*,
`arXiv:2204.09872v1`.

## Main declarations

- **Complete split graph, Turán part profile, and multipartite isomorphism classification**:
  - `completeSplitGraph`, `completeSplitGraph_def`, `completeSplitGraph_adj`,
    `instDecidableRelCompleteSplitGraphAdj`, `isCompleteMultipartite_completeSplitGraph`,
    `connected_completeSplitGraph`, `chromaticNumber_completeSplitGraph`,
    `completeSplitGraphIsoCompleteMultipartite`.
  - `turanGraphIsoCompleteMultipartite`, `completeMultipartiteGraphFinIsoOfPerm`,
    `nonempty_iso_completeMultipartiteGraphFin_iff_perm`,
    `nonempty_iso_completeMultipartiteGraphFin_iff_multiset`.
- **Cauchy's interlacing theorem**:
  - `cauchy_interlacing_eigenvalues₀`.
- **Strict spectral-radius and energy increase under part balancing**:
  - `reciprocalDistanceSpectralRadius_completeBipartiteFin`,
    `reciprocalDistanceSpectralRadius_lt_of_balance`,
    `reciprocalDistanceSpectralRadius_lt_of_adj_balance`,
    `reciprocalDistanceEnergy_lt_of_balance`,
    `reciprocalDistanceEnergy_lt_of_adj_balance`.
- **Extremal reciprocal distance energy of complete $k$-partite graphs**:
  - `reciprocalDistanceEnergy_completeSplitGraph_le_completeMultipartiteGraphFin`,
    `reciprocalDistanceEnergy_completeMultipartiteGraphFin_le_turanGraph`,
    `reciprocalDistanceEnergy_completeMultipartiteGraphFin_eq_completeSplitGraph_iff`,
    `reciprocalDistanceEnergy_completeMultipartiteGraphFin_eq_turanGraph_iff`.
  - `reciprocalDistanceEnergy_completeSplitGraph_le_and_le_turanGraph`,
    `reciprocalDistanceEnergy_eq_completeSplitGraph_iff`,
    `reciprocalDistanceEnergy_eq_turanGraph_iff`,
    `extremal_reciprocalDistanceEnergy_completeMultipartite`.
- **Non-degenerate intended-domain benchmark ($K_{3, 2, 1}$)**:
  - `strict_extremality_completeMultipartite_three_two_one`.

## Source correspondence

- Section 1, line 92 ($CS(n, k)$ and $T(n, k)$): `completeSplitGraph`,
  `completeSplitGraphIsoCompleteMultipartite`, `turanGraphIsoCompleteMultipartite`.
- Lemma 3.1 (lines 290–292): `cauchy_interlacing_eigenvalues₀`.
- Lemma 3.2 (lines 293–334): `reciprocalDistanceSpectralRadius_completeBipartiteFin`,
  `reciprocalDistanceSpectralRadius_lt_of_balance`,
  `reciprocalDistanceSpectralRadius_lt_of_adj_balance`.
- Theorem 3.3 (lines 335–347):
  `reciprocalDistanceEnergy_completeSplitGraph_le_completeMultipartiteGraphFin`,
  `reciprocalDistanceEnergy_completeMultipartiteGraphFin_le_turanGraph`,
  `reciprocalDistanceEnergy_completeMultipartiteGraphFin_eq_completeSplitGraph_iff`,
  `reciprocalDistanceEnergy_completeMultipartiteGraphFin_eq_turanGraph_iff`,
  `extremal_reciprocalDistanceEnergy_completeMultipartite`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2204_09872

/-! ### 1. Complete Split Graph, Turán Part Profile, and Multipartite Isomorphisms -/

section CompleteSplitAndTuran

/-- The **complete split graph** $CS(n, k)$ on `Fin n`, formed by taking a clique of size `k` on
`{u : Fin n | u.val < k}` and joining each of its vertices to the independent set
`{u : Fin n | k ≤ u.val}` of `n - k` vertices. -/
@[nolint defsWithUnderscore]
def completeSplitGraph (n k : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u.val < k ∨ v.val < k)
  symm := by refine ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := by refine ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `completeSplitGraph`. -/
theorem completeSplitGraph_def (n k : ℕ) :
    completeSplitGraph n k =
      { Adj := fun u v : Fin n ↦ u ≠ v ∧ (u.val < k ∨ v.val < k)
        symm := by refine ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := by refine ⟨fun _ h ↦ h.1 rfl⟩ } :=
  by rfl

@[simp, grind =]
theorem completeSplitGraph_adj {n k : ℕ} {u v : Fin n} :
    (completeSplitGraph n k).Adj u v ↔ u ≠ v ∧ (u.val < k ∨ v.val < k) :=
  by exact Iff.rfl

/-- Decidable adjacency instance for `completeSplitGraph`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelCompleteSplitGraphAdj (n k : ℕ) :
    DecidableRel (completeSplitGraph n k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (u.val < k ∨ v.val < k)))

/-- Every complete split graph `completeSplitGraph n k` is complete multipartite. -/
theorem isCompleteMultipartite_completeSplitGraph (n k : ℕ) :
    (completeSplitGraph n k).IsCompleteMultipartite := by
  refine ⟨fun u v w huv hvw huw ↦ ?_⟩
  by_cases h1 : u = v
  · exact hvw (h1 ▸ huw)
  · by_cases h2 : v = w
    · exact huv (h2 ▸ huw)
    · have hu : k ≤ u.val := by
        by_contra h; exact huv ⟨h1, Or.inl (Nat.lt_of_not_le h)⟩
      have hw : k ≤ w.val := by
        by_contra h; exact hvw ⟨h2, Or.inr (Nat.lt_of_not_le h)⟩
      rcases huw.2 with hlt | hlt <;> omega

/-- `completeSplitGraph n k` is connected whenever `1 ≤ k` and `k ≤ n`, or when `n = 1`. -/
theorem connected_completeSplitGraph {n k : ℕ} (h : (1 ≤ k ∧ k ≤ n) ∨ n = 1) :
    (completeSplitGraph n k).Connected := by
  rcases h with ⟨hk, hkn⟩ | rfl
  · let v₀ : Fin n := ⟨0, by omega⟩
    have : Nonempty (Fin n) := ⟨v₀⟩
    refine ⟨fun u v ↦ ?_⟩
    have hu : (completeSplitGraph n k).Reachable u v₀ := by
      by_cases huv₀ : u = v₀
      · subst huv₀; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨huv₀, Or.inr (by simp [v₀]; omega)⟩
    have hv : (completeSplitGraph n k).Reachable v₀ v := by
      by_cases hvv₀ : v₀ = v
      · subst hvv₀; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨hvv₀, Or.inl (by simp [v₀]; omega)⟩
    exact hu.trans hv
  · have : Nonempty (Fin 1) := ⟨0⟩
    exact ⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩

/-- The chromatic number of `completeSplitGraph n k` equals `k + 1` when `k < n` and `n` when
`n ≤ k`. -/
theorem chromaticNumber_completeSplitGraph (n k : ℕ) :
    (completeSplitGraph n k).chromaticNumber = if k < n then (k + 1 : ℕ) else (n : ℕ) := by
  split_ifs with hkn
  · apply le_antisymm
    · refine SimpleGraph.chromaticNumber_le_iff_colorable.mpr ⟨SimpleGraph.Coloring.mk
        (fun u : Fin n ↦ if hu : u.val < k then ⟨u.val, by omega⟩ else ⟨k, by omega⟩) ?_⟩
      intro u v hadj
      rw [completeSplitGraph_adj] at hadj
      split_ifs with hu hv hv'
      · exact fun h ↦ hadj.1 (Fin.ext (by simpa using congrArg Fin.val h))
      · exact fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
      · exact fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
      · exact absurd hadj.2 (by omega)
    · let f : Fin (k + 1) → Fin n := fun i ↦ ⟨i.val, by omega⟩
      refine SimpleGraph.le_chromaticNumber_of_pairwise_adj (by simp) f fun i j hij ↦ ?_
      change (completeSplitGraph n k).Adj (f i) (f j)
      rw [completeSplitGraph_adj]
      refine ⟨fun h ↦ hij (Fin.ext (by simpa [f] using congrArg Fin.val h)), ?_⟩
      have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      have := i.isLt; have := j.isLt; dsimp [f]; omega
  · have htop : completeSplitGraph n k = ⊤ := by
      ext u v
      simp only [completeSplitGraph_adj, SimpleGraph.top_adj]
      exact ⟨fun h ↦ h.1,
        fun h ↦ ⟨h, Or.inl (lt_of_lt_of_le u.isLt (Nat.le_of_not_lt hkn))⟩⟩
    rw [htop, SimpleGraph.chromaticNumber_top, Fintype.card_fin]

private lemma sigma_fin_ext {ι : Type*} {F : ι → ℕ} {x y : Σ i : ι, Fin (F i)}
    (h₁ : x.1 = y.1) (h₂ : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨i, a⟩; rcases y with ⟨j, b⟩
  dsimp at h₁ h₂; subst h₁; exact congrArg (Sigma.mk i) (Fin.ext h₂)

/-- Canonical graph isomorphism $CS(n, k - 1) \cong K_{n - (k - 1), 1, \dots, 1}$ for `1 ≤ k` and
`k ≤ n`, placing the independent set of size `n - (k - 1)` in part `0` and the `k - 1` clique
vertices in parts `1, ..., k - 1`. -/
@[nolint defsWithUnderscore]
def completeSplitGraphIsoCompleteMultipartite {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    completeSplitGraph n (k - 1) ≃g
      SimpleGraph.completeMultipartiteGraphFin
        (fun i : Fin k ↦ if i.val = 0 then n - (k - 1) else 1) :=
  let toFun : Fin n → Σ i : Fin k, Fin (if i.val = 0 then n - (k - 1) else 1) :=
    fun u ↦ if hu : u.val < k - 1 then ⟨⟨u.val + 1, by omega⟩, ⟨0, by simp⟩⟩
      else ⟨⟨0, hk⟩, ⟨u.val - (k - 1), by simp; omega⟩⟩
  let invFun : (Σ i : Fin k, Fin (if i.val = 0 then n - (k - 1) else 1)) → Fin n :=
    fun w ↦ if hw : w.1.val = 0 then
      ⟨(k - 1) + w.2.val, by have h2 := w.2.isLt; simp only [hw, ↓reduceIte] at h2; omega⟩
      else ⟨w.1.val - 1, by have := w.1.isLt; omega⟩
  { toFun := toFun
    invFun := invFun
    left_inv := by
      intro u
      by_cases hu : u.val < k - 1
      · have h1 : toFun u = ⟨⟨u.val + 1, by omega⟩, ⟨0, by simp⟩⟩ := by
          dsimp only [toFun]; exact dite_eq_left_of_eq_true (eq_true hu)
        change invFun (toFun u) = u
        rw [h1]; dsimp only [invFun]
        have hne : ¬((⟨u.val + 1, by omega⟩ : Fin k).val = 0) := by change u.val + 1 ≠ 0; omega
        rw [dite_eq_right_of_eq_false (eq_false hne)]; exact Fin.ext (by simp)
      · have h1 : toFun u = ⟨⟨0, hk⟩, ⟨u.val - (k - 1), by simp; omega⟩⟩ := by
          dsimp only [toFun]; exact dite_eq_right_of_eq_false (eq_false hu)
        change invFun (toFun u) = u
        rw [h1]; dsimp only [invFun]
        rw [dite_eq_left_of_eq_true (eq_true (rfl : (⟨0, hk⟩ : Fin k).val = 0))]
        exact Fin.ext (by simp; omega)
    right_inv := by
      rintro ⟨i, j⟩
      by_cases hi : i.val = 0
      · have h1 : invFun ⟨i, j⟩ =
            ⟨(k - 1) + j.val, by have h2 := j.isLt; simp only [hi, ↓reduceIte] at h2; omega⟩ := by
          dsimp only [invFun]; exact dite_eq_left_of_eq_true (eq_true hi)
        change toFun (invFun ⟨i, j⟩) = ⟨i, j⟩
        rw [h1]; dsimp only [toFun]
        have hge : ¬((k - 1) + j.val < k - 1) := by omega
        rw [dite_eq_right_of_eq_false (eq_false hge)]
        exact sigma_fin_ext (Fin.ext hi.symm) (by simp)
      · have h1 : invFun ⟨i, j⟩ = ⟨i.val - 1, by have := i.isLt; omega⟩ := by
          dsimp only [invFun]; exact dite_eq_right_of_eq_false (eq_false hi)
        change toFun (invFun ⟨i, j⟩) = ⟨i, j⟩
        rw [h1]; dsimp only [toFun]
        have hlt : i.val - 1 < k - 1 := by have := i.isLt; omega
        rw [dite_eq_left_of_eq_true (eq_true hlt)]
        have hj : j.val < 1 := by simpa [hi] using j.isLt
        exact sigma_fin_ext (Fin.ext (by simp; omega)) (by simp; omega)
    map_rel_iff' := by
      intro u v
      simp only [Equiv.coe_fn_mk, SimpleGraph.completeMultipartiteGraphFin_adj,
        completeSplitGraph_adj, toFun]
      by_cases hu : u.val < k - 1 <;> by_cases hv : v.val < k - 1
      · simp only [hu, hv, ↓reduceDIte, ne_eq, Fin.ext_iff, or_self, and_true]; omega
      · simp only [hu, hv, ↓reduceDIte, ne_eq, Fin.ext_iff, true_or, and_true]
        exact ⟨fun _ h ↦ hv (h ▸ hu), fun _ ↦ Nat.succ_ne_zero _⟩
      · simp only [hu, hv, ↓reduceDIte, ne_eq, Fin.ext_iff, or_true, and_true]
        exact ⟨fun _ h ↦ hu (h ▸ hv), fun _ ↦ (Nat.succ_ne_zero _).symm⟩
      · simp [hu, hv] }

/-- Canonical graph isomorphism between the Turán graph $T(n, k)$ (`1 ≤ k`) and the complete
$k$-partite graph with `n % k` parts of size `n / k + 1` and `k - n % k` parts of size `n / k`. -/
@[nolint defsWithUnderscore]
def turanGraphIsoCompleteMultipartite {n k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph.turanGraph n k ≃g
      SimpleGraph.completeMultipartiteGraphFin
        (fun i : Fin k ↦ if i.val < n % k then n / k + 1 else n / k) where
  toFun u :=
    ⟨⟨u.val % k, Nat.mod_lt u.val hk⟩,
      ⟨u.val / k, by
        have hu := u.isLt
        have hdiv_u := Nat.div_add_mod u.val k
        have hdiv_n := Nat.div_add_mod n k
        have hmod_n := Nat.mod_lt n hk
        dsimp
        split_ifs with hlt <;> by_contra! hge
        · have hmul := Nat.mul_le_mul_left k hge
          rw [Nat.mul_add, mul_one] at hmul; omega
        · have hmul := Nat.mul_le_mul_left k hge; omega⟩⟩
  invFun w :=
    ⟨k * w.2.val + w.1.val, by
      have hw2 := w.2.isLt; have hw1 := w.1.isLt
      have hdiv_n := Nat.div_add_mod n k
      split_ifs at hw2 with hlt
      · have hle : w.2.val ≤ n / k := by omega
        have := Nat.mul_le_mul_left k hle; omega
      · have hle : w.2.val + 1 ≤ n / k := by omega
        have hmul := Nat.mul_le_mul_left k hle
        rw [Nat.mul_add, mul_one] at hmul; omega⟩
  left_inv := by intro u; exact Fin.ext (Nat.div_add_mod u.val k)
  right_inv := by
    rintro ⟨i, j⟩
    refine sigma_fin_ext (Fin.ext ?_) ?_
    · dsimp; rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    · dsimp; rw [Nat.mul_add_div hk, Nat.div_eq_of_lt i.isLt, add_zero]
  map_rel_iff' := by intro u v; simp [SimpleGraph.turanGraph_adj, Fin.ext_iff]

private lemma exists_fin_equiv_of_list_perm {α : Type*} {l₁ l₂ : List α} (h : List.Perm l₁ l₂) :
    ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[σ i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | cons x _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨(finSuccEquiv _).trans ((Equiv.optionCongr σ).trans (finSuccEquiv _).symm), fun i ↦ ?_⟩
    exact Fin.cases (by simp) (fun j ↦ by simpa using hσ j) i
  | swap x y l =>
    let z0 : Fin (l.length + 2) := ⟨0, by simp⟩
    let z1 : Fin (l.length + 2) := ⟨1, by simp⟩
    refine ⟨Equiv.swap z0 z1, fun i ↦ ?_⟩
    rcases i with ⟨_ | _ | j, hj⟩
    · simp [z0, z1, Equiv.swap_apply_left]
    · simp [z0, z1, Equiv.swap_apply_right]
    · let i₂ : Fin (l.length + 2) := ⟨j + 2, hj⟩
      have hsw : Equiv.swap z0 z1 i₂ = i₂ :=
        Equiv.swap_apply_of_ne_of_ne (by simp [i₂, z0, Fin.ext_iff]) (by simp [i₂, z1, Fin.ext_iff])
      exact (congrArg (fun idx : Fin (l.length + 2) ↦
        (x :: y :: l)[idx.val]'(by have := idx.isLt; simp; omega)) hsw).symm
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, h₁⟩ := ih₁; obtain ⟨σ₂, h₂⟩ := ih₂
    exact ⟨σ₁.trans σ₂, fun i ↦ (h₁ i).trans (h₂ (σ₁ i))⟩

/-- Constructive isomorphism between `completeMultipartiteGraphFin p` and
`completeMultipartiteGraphFin q` induced by a permutation `σ` with `p i = q (σ i)`. -/
@[nolint defsWithUnderscore]
def completeMultipartiteGraphFinIsoOfPerm {k : ℕ} {p q : Fin k → ℕ} (σ : Equiv.Perm (Fin k))
    (hσ : ∀ i, p i = q (σ i)) :
    SimpleGraph.completeMultipartiteGraphFin p ≃g SimpleGraph.completeMultipartiteGraphFin q where
  toFun u := ⟨σ u.1, finCongr (hσ u.1) u.2⟩
  invFun w := ⟨σ.symm w.1, finCongr (by rw [hσ (σ.symm w.1), σ.apply_symm_apply]) w.2⟩
  left_inv := by rintro ⟨i, a⟩; exact sigma_fin_ext (σ.symm_apply_apply i) rfl
  right_inv := by rintro ⟨j, b⟩; exact sigma_fin_ext (σ.apply_symm_apply j) rfl
  map_rel_iff' := by intro u v; simp [σ.injective.ne_iff]

/-- Two `completeMultipartiteGraphFin` graphs `p, q : Fin k → ℕ` are isomorphic if and only if
`p` and `q` agree up to a permutation of `Fin k`. -/
theorem nonempty_iso_completeMultipartiteGraphFin_iff_perm {k : ℕ} (p q : Fin k → ℕ) :
    Nonempty (SimpleGraph.completeMultipartiteGraphFin p ≃g
      SimpleGraph.completeMultipartiteGraphFin q) ↔
      ∃ σ : Equiv.Perm (Fin k), ∀ i, p i = q (σ i) := by
  constructor
  · rintro ⟨e⟩
    let Sp : Finset (Fin k) := Finset.univ.filter fun i ↦ 1 ≤ p i
    let Sq : Finset (Fin k) := Finset.univ.filter fun j ↦ 1 ≤ q j
    let f : {i : Fin k // i ∈ Sp} → {j : Fin k // j ∈ Sq} := fun ⟨i, hi⟩ ↦
      let u₀ : Fin (p i) := ⟨0, (Finset.mem_filter.mp hi).2⟩
      ⟨(e ⟨i, u₀⟩).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by have := (e ⟨i, u₀⟩).2.isLt; omega⟩⟩
    let g : {j : Fin k // j ∈ Sq} → {i : Fin k // i ∈ Sp} := fun ⟨j, hj⟩ ↦
      let v₀ : Fin (q j) := ⟨0, (Finset.mem_filter.mp hj).2⟩
      ⟨(e.symm ⟨j, v₀⟩).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by have := (e.symm ⟨j, v₀⟩).2.isLt; omega⟩⟩
    have hf_part : ∀ (i : Fin k) (hi : i ∈ Sp) (a : Fin (p i)),
        (e ⟨i, a⟩).1 = (f ⟨i, hi⟩).1 := by
      intro i hi a
      let u₀ : Fin (p i) := ⟨0, (Finset.mem_filter.mp hi).2⟩
      have hnadj : ¬(SimpleGraph.completeMultipartiteGraphFin p).Adj ⟨i, a⟩ ⟨i, u₀⟩ := by simp
      have hnadj' : ¬(SimpleGraph.completeMultipartiteGraphFin q).Adj
          (e ⟨i, a⟩) (e ⟨i, u₀⟩) := fun h ↦ hnadj (e.map_rel_iff.mp h)
      simpa [SimpleGraph.completeMultipartiteGraphFin_adj, f, u₀] using hnadj'
    have hg_part : ∀ (j : Fin k) (hj : j ∈ Sq) (b : Fin (q j)),
        (e.symm ⟨j, b⟩).1 = (g ⟨j, hj⟩).1 := by
      intro j hj b
      let v₀ : Fin (q j) := ⟨0, (Finset.mem_filter.mp hj).2⟩
      have hnadj : ¬(SimpleGraph.completeMultipartiteGraphFin q).Adj ⟨j, b⟩ ⟨j, v₀⟩ := by simp
      have hnadj' : ¬(SimpleGraph.completeMultipartiteGraphFin p).Adj
          (e.symm ⟨j, b⟩) (e.symm ⟨j, v₀⟩) := fun h ↦ hnadj (e.symm.map_rel_iff.mp h)
      simpa [SimpleGraph.completeMultipartiteGraphFin_adj, g, v₀] using hnadj'
    let e₁ : {i : Fin k // i ∈ Sp} ≃ {j : Fin k // j ∈ Sq} :=
      { toFun := f
        invFun := g
        left_inv := fun ⟨i, hi⟩ ↦ by
          apply Subtype.ext
          let u₀ : Fin (p i) := ⟨0, (Finset.mem_filter.mp hi).2⟩
          have h := hg_part (f ⟨i, hi⟩).1 (f ⟨i, hi⟩).2 (e ⟨i, u₀⟩).2
          have heta : (⟨(f ⟨i, hi⟩).1, (e ⟨i, u₀⟩).2⟩ : Σ l : Fin k, Fin (q l)) = e ⟨i, u₀⟩ := rfl
          rw [heta, e.symm_apply_apply] at h
          exact h.symm
        right_inv := fun ⟨j, hj⟩ ↦ by
          apply Subtype.ext
          let v₀ : Fin (q j) := ⟨0, (Finset.mem_filter.mp hj).2⟩
          have h := hf_part (g ⟨j, hj⟩).1 (g ⟨j, hj⟩).2 (e.symm ⟨j, v₀⟩).2
          have heta : (⟨(g ⟨j, hj⟩).1, (e.symm ⟨j, v₀⟩).2⟩ : Σ l : Fin k, Fin (p l)) =
            e.symm ⟨j, v₀⟩ := rfl
          rw [heta, e.apply_symm_apply] at h
          exact h.symm }
    have hcard_eq : Sp.card = Sq.card := by simpa using Fintype.card_congr e₁
    let e₂ : {i : Fin k // i ∉ Sp} ≃ {j : Fin k // j ∉ Sq} :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
          Fintype.card_coe, hcard_eq])
    let σ : Equiv.Perm (Fin k) :=
      (Equiv.sumCompl (· ∈ Sp)).symm.trans
        ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ Sq)))
    refine ⟨σ, fun i ↦ ?_⟩
    by_cases hi : i ∈ Sp
    · have hσi : σ i = (e₁ ⟨i, hi⟩).1 := by
        dsimp [σ]; rw [Equiv.sumCompl_symm_apply_of_pos hi]; rfl
      have hiff : ∀ v : Σ l : Fin k, Fin (p l), v.1 = i ↔ (e v).1 = σ i := by
        rintro ⟨l, a⟩
        change l = i ↔ (e ⟨l, a⟩).1 = σ i
        have hl : l ∈ Sp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := a.isLt; omega⟩
        rw [hσi, hf_part l hl a]
        refine ⟨fun h ↦ by subst h; rfl, fun h ↦ ?_⟩
        have hsub : e₁ ⟨l, hl⟩ = e₁ ⟨i, hi⟩ := Subtype.ext h
        exact congrArg Subtype.val (e₁.injective hsub)
      let e_sub := e.toEquiv.subtypeEquiv (p := fun v ↦ v.1 = i) (q := fun w ↦ w.1 = σ i) hiff
      let e_left : Fin (p i) ≃ {v : Σ l : Fin k, Fin (p l) // v.1 = i} :=
        { toFun := fun a ↦ ⟨⟨i, a⟩, rfl⟩
          invFun := fun ⟨⟨_, a⟩, hl⟩ ↦ hl ▸ a
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, hl⟩ ↦ by dsimp at hl; subst hl; rfl }
      let e_right : Fin (q (σ i)) ≃ {w : Σ l : Fin k, Fin (q l) // w.1 = σ i} :=
        { toFun := fun b ↦ ⟨⟨σ i, b⟩, rfl⟩
          invFun := fun ⟨⟨_, b⟩, hl⟩ ↦ hl ▸ b
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, hl⟩ ↦ by dsimp at hl; subst hl; rfl }
      simpa using Fintype.card_congr (e_left.trans (e_sub.trans e_right.symm))
    · have hσi_not : σ i ∉ Sq := by
        dsimp [σ]; rw [Equiv.sumCompl_symm_apply_of_neg hi]; exact (e₂ ⟨i, hi⟩).2
      have hpi0 : p i = 0 := by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have hqi0 : q (σ i) = 0 := by
        by_contra hne; exact hσi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      rw [hpi0, hqi0]
  · rintro ⟨σ, hσ⟩
    exact ⟨completeMultipartiteGraphFinIsoOfPerm σ hσ⟩

/-- Two `completeMultipartiteGraphFin` graphs `p, q : Fin k → ℕ` are isomorphic if and only if
their part-size multisets `(List.ofFn p : Multiset ℕ)` and `(List.ofFn q : Multiset ℕ)` coincide. -/
theorem nonempty_iso_completeMultipartiteGraphFin_iff_multiset {k : ℕ} (p q : Fin k → ℕ) :
    Nonempty (SimpleGraph.completeMultipartiteGraphFin p ≃g
      SimpleGraph.completeMultipartiteGraphFin q) ↔
      (List.ofFn p : Multiset ℕ) = (List.ofFn q : Multiset ℕ) := by
  rw [nonempty_iso_completeMultipartiteGraphFin_iff_perm p q]
  constructor
  · rintro ⟨σ, hσ⟩
    have hu : Finset.univ.map σ.toEmbedding = (Finset.univ : Finset (Fin k)) := by ext x; simp
    calc (List.ofFn p : Multiset ℕ)
        = Finset.univ.val.map p := (Fin.univ_val_map p).symm
      _ = Finset.univ.val.map (q ∘ σ) :=
          congrArg (fun f ↦ Multiset.map f Finset.univ.val) (funext hσ)
      _ = (Finset.univ.map σ.toEmbedding).val.map q := by
          rw [Finset.map_val, Multiset.map_map]; rfl
      _ = Finset.univ.val.map q := by rw [hu]
      _ = (List.ofFn q : Multiset ℕ) := Fin.univ_val_map q
  · intro hms
    obtain ⟨σ₀, hσ₀⟩ := exists_fin_equiv_of_list_perm (Multiset.coe_eq_coe.mp hms)
    let e_p : Fin k ≃ Fin (List.ofFn p).length := finCongr List.length_ofFn.symm
    let e_q : Fin (List.ofFn q).length ≃ Fin k := finCongr List.length_ofFn
    refine ⟨e_p.trans (σ₀.trans e_q), fun i ↦ ?_⟩
    have h := hσ₀ (e_p i)
    simp only [Fin.getElem_fin, List.getElem_ofFn] at h
    exact h

end CompleteSplitAndTuran

/-! ### 2. Cauchy's Interlacing Theorem -/

section Interlacing

/-- **Cauchy's interlacing theorem**: for any Hermitian matrix `M : Matrix (Fin n) (Fin n) 𝕜`
and any principal submatrix embedding `f : Fin k ↪ Fin n`, the sorted eigenvalues of the principal
submatrix `M.submatrix f f` interlace those of `M`:
$$\lambda_{n - k + i}(M) \le \lambda_i(M[f]) \le \lambda_i(M)$$
for every `i : Fin k`. -/
theorem cauchy_interlacing_eigenvalues₀ {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.IsHermitian) (f : Fin k ↪ Fin n) (i : Fin k) :
    hM.eigenvalues₀
        ⟨n - k + i.val, by
          have hkn : k ≤ n := by simpa using Fintype.card_le_of_embedding f
          have hc := Fintype.card_fin n; omega⟩ ≤
        (hM.submatrix f).eigenvalues₀ ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩ ∧
      (hM.submatrix f).eigenvalues₀ ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩ ≤
        hM.eigenvalues₀
          ⟨i.val, by
            have hkn : k ≤ n := by simpa using Fintype.card_le_of_embedding f
            have hc := Fintype.card_fin n; omega⟩ := by
  let i' : Fin (Fintype.card (Fin k)) := ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩
  refine ⟨Eq.trans_le ?_ (hM.eigenvalues₀_le_eigenvalues₀_submatrix f i'),
    (hM.eigenvalues₀_submatrix_le f i').trans_eq (by congr 1)⟩
  congr 1; ext; simp only [Fin.val_cast, Fin.addNat_mk, Fintype.card_fin, i']; omega

end Interlacing

/-! ### 3. Strict Spectral-Radius Increase Under Part Balancing -/

section PartBalancing

private lemma reciprocalDistanceMatrix_completeMultipartite_apply {k : ℕ} (hk : 2 ≤ k)
    (p : Fin k → ℕ) (hp : ∀ i, 1 ≤ p i) (u w : Σ i : Fin k, Fin (p i)) :
    reciprocalDistanceMatrix (SimpleGraph.completeMultipartiteGraphFin p) u w =
      1 - (if u.1 = w.1 then (1 / 2 : ℝ) else 0) - (if u = w then (1 / 2 : ℝ) else 0) := by
  by_cases huw : u = w
  · subst huw; rw [reciprocalDistanceMatrix_self]; simp; ring
  · rw [reciprocalDistanceMatrix_of_ne _ huw, dist_completeMultipartiteGraphFin hk p hp huw]
    simp only [huw, ↓reduceIte]
    split_ifs <;> norm_num

private lemma quadForm_indicator_partition {V : Type*} [Fintype V] {k : ℕ} (f : V → Fin k)
    (x : V → ℝ) :
    ∑ u : V, ∑ w : V, (if f u = f w then (1 : ℝ) else 0) * x u * x w =
      ∑ i : Fin k, (∑ u : V, if f u = i then x u else 0) ^ 2 := by
  have hsq : ∀ i : Fin k,
      (∑ u : V, if f u = i then x u else 0) ^ 2 =
        ∑ u : V, ∑ w : V, (if f u = i then x u else 0) * (if f w = i then x w else 0) := fun i ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
  symm
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (f u))]
  have hrest : ∑ i ∈ Finset.univ.erase (f u),
      (if f u = i then x u else 0) * (if f w = i then x w else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1.symm]
  rw [hrest, add_zero]
  by_cases h : f u = f w
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

/-- Exact closed-form reciprocal distance spectral radius of the complete bipartite graph $K_{a, b}$
(`1 ≤ a`, `1 ≤ b`):
$$\lambda_1(RD(K_{a, b})) = \frac{a + b - 2 + \sqrt{a^2 + 14 a b + b^2}}{4}.$$ -/
theorem reciprocalDistanceSpectralRadius_completeBipartiteFin {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    reciprocalDistanceSpectralRadius (SimpleGraph.completeMultipartiteGraphFin ![a, b]) =
      ((a : ℝ) + (b : ℝ) - 2 + Real.sqrt ((a : ℝ) ^ 2 + 14 * (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2)) /
        4 := by
  let p : Fin 2 → ℕ := ![a, b]
  have hp : ∀ i : Fin 2, 1 ≤ p i := fun i ↦ by fin_cases i <;> simpa [p]
  let G := SimpleGraph.completeMultipartiteGraphFin p
  let A := reciprocalDistanceMatrix G
  have hSymm := isSymm_reciprocalDistanceMatrix G
  have : Nonempty (Σ i : Fin 2, Fin (p i)) := ⟨⟨0, ⟨0, ha⟩⟩⟩
  let Δ : ℝ := (a : ℝ) ^ 2 + 14 * (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2
  let μ : ℝ := ((a : ℝ) + (b : ℝ) - 2 + Real.sqrt Δ) / 4
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hΔ_gt : ((a : ℝ) - (b : ℝ)) ^ 2 < Δ := by dsimp [Δ]; nlinarith
  have hΔ_nonneg : 0 ≤ Δ := le_trans (sq_nonneg _) hΔ_gt.le
  have hsqrt_gt : |(a : ℝ) - (b : ℝ)| < Real.sqrt Δ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hΔ_gt
  let α : ℝ := (b : ℝ)
  let β : ℝ := μ - ((a : ℝ) - 1) / 2
  have hβ_eq : β = ((b : ℝ) - (a : ℝ) + Real.sqrt Δ) / 4 := by dsimp [β, μ]; ring
  have hβ_pos : 0 < β := by
    have hab : (a : ℝ) - (b : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := le_abs_self _
    rw [hβ_eq]; linarith
  let y : (Σ i : Fin 2, Fin (p i)) → ℝ := fun u ↦ if u.1 = 0 then α else β
  have hy_pos : ∀ u, 0 < y u := fun u ↦ by dsimp [y]; split_ifs <;> [exact hb_pos; exact hβ_pos]
  have hdiag_sum : ∀ (i : Fin 2) (u : Fin (p i)),
      ∑ v : Fin (p i), A ⟨i, u⟩ ⟨i, v⟩ * y ⟨i, v⟩ =
        (((p i : ℝ) - 1) / 2) * (if i = 0 then α else β) := by
    intro i u
    have hterm : ∀ v : Fin (p i), A ⟨i, u⟩ ⟨i, v⟩ * y ⟨i, v⟩ =
        (if u = v then (0 : ℝ) else 1 / 2) * (if i = 0 then α else β) := fun v ↦ by
      rw [show A ⟨i, u⟩ ⟨i, v⟩ = reciprocalDistanceMatrix G ⟨i, u⟩ ⟨i, v⟩ from rfl,
        reciprocalDistanceMatrix_completeMultipartite_apply (by decide) p hp]
      by_cases huv : u = v
      · subst huv; simp only [↓reduceIte, y]; ring
      · have hne : (⟨i, u⟩ : Σ l : Fin 2, Fin (p l)) ≠ ⟨i, v⟩ :=
          fun h ↦ huv (eq_of_heq (Sigma.mk.inj h).2)
        simp only [hne, huv, ↓reduceIte, y]; ring
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    simp only [↓reduceIte, zero_add]
    have her : ∑ x ∈ Finset.univ.erase u, (if u = x then (0 : ℝ) else 1 / 2) =
        ∑ _x ∈ Finset.univ.erase u, (1 / 2 : ℝ) :=
      Finset.sum_congr rfl fun x hx ↦ by simp [Ne.symm (Finset.mem_erase.mp hx).1]
    rw [her, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin,
      nsmul_eq_mul, Nat.cast_sub (hp i), Nat.cast_one]
    ring
  have hoff_sum : ∀ (i j : Fin 2), i ≠ j → ∀ (u : Fin (p i)),
      ∑ v : Fin (p j), A ⟨i, u⟩ ⟨j, v⟩ * y ⟨j, v⟩ =
        (p j : ℝ) * (if j = 0 then α else β) := by
    intro i j hij u
    have hterm : ∀ v : Fin (p j),
        A ⟨i, u⟩ ⟨j, v⟩ * y ⟨j, v⟩ = (if j = 0 then α else β) := fun v ↦ by
      rw [show A ⟨i, u⟩ ⟨j, v⟩ = reciprocalDistanceMatrix G ⟨i, u⟩ ⟨j, v⟩ from rfl,
        reciprocalDistanceMatrix_completeMultipartite_apply (by decide) p hp]
      have hne : (⟨i, u⟩ : Σ l : Fin 2, Fin (p l)) ≠ ⟨j, v⟩ := fun h ↦ hij (congrArg Sigma.fst h)
      simp only [hne, hij, ↓reduceIte, y]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hAy : A *ᵥ y = μ • y := by
    funext ⟨i, u⟩
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fintype.sum_sigma, Fin.sum_univ_two]
    revert u
    fin_cases i <;> intro u
    · change ∑ v : Fin (p 0), A ⟨0, u⟩ ⟨0, v⟩ * y ⟨0, v⟩ +
        ∑ v : Fin (p 1), A ⟨0, u⟩ ⟨1, v⟩ * y ⟨1, v⟩ = μ * y ⟨0, u⟩
      rw [hdiag_sum 0 u, hoff_sum 0 1 (by decide) u]
      simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), p, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, y, α, β]
      ring
    · change ∑ v : Fin (p 0), A ⟨1, u⟩ ⟨0, v⟩ * y ⟨0, v⟩ +
        ∑ v : Fin (p 1), A ⟨1, u⟩ ⟨1, v⟩ * y ⟨1, v⟩ = μ * y ⟨1, u⟩
      rw [hoff_sum 1 0 (by decide) u, hdiag_sum 1 u]
      simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), p, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, y, α, hβ_eq, μ]
      have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_nonneg
      ring_nf
      rw [hsq]
      dsimp only [Δ]
      ring
  have hρ₁ := Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (reciprocalDistanceMatrix_nonneg G) hy_pos hAy
  have hρ₂ := hSymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg
    (reciprocalDistanceMatrix_nonneg G)
  rw [reciprocalDistanceSpectralRadius_def, ← hρ₂, hρ₁]

/-- **Strict increase of reciprocal distance spectral radius under part balancing**: if a complete
$k$-partite graph with positive part sizes `p : Fin k → ℕ` has two parts `s ≠ t` with
`p t + 2 ≤ p s`, moving one vertex from part `s` to part `t` strictly increases
`reciprocalDistanceSpectralRadius`. -/
theorem reciprocalDistanceSpectralRadius_lt_of_balance {k : ℕ} (p : Fin k → ℕ)
    (hp : ∀ i, 1 ≤ p i) {s t : Fin k} (hst : s ≠ t) (hdiff : p t + 2 ≤ p s) :
    reciprocalDistanceSpectralRadius (SimpleGraph.completeMultipartiteGraphFin p) <
      reciprocalDistanceSpectralRadius
        (SimpleGraph.completeMultipartiteGraphFin
          (Function.update (Function.update p s (p s - 1)) t (p t + 1))) := by
  have hk : 2 ≤ k := by
    have := s.isLt; have := t.isLt; by_contra!; exact hst (Fin.ext (by omega))
  have hpt_ge : 1 ≤ p t := hp t
  let p' : Fin k → ℕ := Function.update (Function.update p s (p s - 1)) t (p t + 1)
  have hp'_t : p' t = p t + 1 := by simp [p']
  have hp'_s : p' s = p s - 1 := by simp [p', hst]
  have hp'_other : ∀ i : Fin k, i ≠ s → i ≠ t → p' i = p i := fun i his hit ↦ by
    simp [p', his, hit]
  have hp' : ∀ i : Fin k, 1 ≤ p' i := fun i ↦ by
    by_cases hit : i = t
    · subst hit; rw [hp'_t]; omega
    · by_cases his : i = s
      · subst his; rw [hp'_s]; omega
      · rw [hp'_other i his hit]; exact hp i
  let V₁ := Σ i : Fin k, Fin (p i)
  let G₁ := SimpleGraph.completeMultipartiteGraphFin p
  let G₂ := SimpleGraph.completeMultipartiteGraphFin p'
  let A₁ := reciprocalDistanceMatrix G₁
  have hSymm₁ := isSymm_reciprocalDistanceMatrix G₁
  have hconn₁ := connected_completeMultipartiteGraphFin hk p hp
  have : Nonempty V₁ := ⟨⟨s, ⟨0, hp s⟩⟩⟩
  let lam₁ := reciprocalDistanceSpectralRadius G₁
  have hlam₁_eq : lam₁ = hSymm₁.maxEigenvalue := reciprocalDistanceSpectralRadius_def G₁
  -- Step 1: Obtain a nonnegative Euclidean unit eigenvector `x` of `A₁` for `lam₁`.
  obtain ⟨v, hv_unit, hv_eig⟩ := hSymm₁.exists_unit_eigenvector_maxEigenvalue
  let x : V₁ → ℝ := fun u ↦ |v u|
  have hx_nonneg : ∀ u, 0 ≤ x u := fun u ↦ abs_nonneg (v u)
  have hx_unit : dotProduct x x = 1 :=
    (Finset.sum_congr rfl fun u _ ↦ abs_mul_abs_self (v u)).trans hv_unit
  have hv_ray : dotProduct v (A₁ *ᵥ v) = hSymm₁.maxEigenvalue := by
    rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_unit, mul_one]
  have hx_ray_ge : hSymm₁.maxEigenvalue ≤ dotProduct x (A₁ *ᵥ x) := by
    rw [← hv_ray]
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    calc v u * (A₁ u w * v w) ≤ |v u * (A₁ u w * v w)| := le_abs_self _
      _ = |v u| * (|A₁ u w| * |v w|) := by rw [abs_mul, abs_mul]
      _ = x u * (A₁ u w * x w) := by rw [abs_of_nonneg (reciprocalDistanceMatrix_nonneg G₁ u w)]
  have hx_ray_le : dotProduct x (A₁ *ᵥ x) ≤ hSymm₁.maxEigenvalue := by
    simpa [hx_unit] using hSymm₁.dotProduct_mulVec_le_maxEigenvalue_mul x
  have hx_eig : A₁ *ᵥ x = lam₁ • x := by
    rw [hlam₁_eq]
    refine hSymm₁.mulVec_eq_maxEigenvalue_smul_of_dotProduct ?_
    rw [hx_unit, mul_one]; exact le_antisymm hx_ray_le hx_ray_ge
  -- Step 2: Strict positivity `0 < lam₁` and `∀ u, 0 < x u`.
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx_unit
  obtain ⟨u₀, hu₀_ne⟩ := Function.ne_iff.mp hx_ne
  have hu₀_pos : 0 < x u₀ := lt_of_le_of_ne (hx_nonneg u₀) (Ne.symm hu₀_ne)
  have hAx_pos_of_ne : ∀ u : V₁, u ≠ u₀ → 0 < (A₁ *ᵥ x) u := fun u hu ↦ by
    rw [Matrix.mulVec, dotProduct]
    exact lt_of_lt_of_le (mul_pos (Connected.reciprocalDistanceMatrix_pos_of_ne hconn₁ hu) hu₀_pos)
      (Finset.single_le_sum
        (fun z _ ↦ mul_nonneg (reciprocalDistanceMatrix_nonneg G₁ u z) (hx_nonneg z))
        (Finset.mem_univ u₀))
  obtain ⟨w₀, hw₀_ne⟩ : ∃ w₀ : V₁, w₀ ≠ u₀ := by
    by_cases hus : u₀.1 = s
    · exact ⟨⟨t, ⟨0, hp t⟩⟩, fun h ↦ hst (hus.symm.trans (congrArg Sigma.fst h.symm))⟩
    · exact ⟨⟨s, ⟨0, hp s⟩⟩, fun h ↦ hus (congrArg Sigma.fst h.symm)⟩
  have hlam₁_pos : 0 < lam₁ := by
    have hAw₀ := hAx_pos_of_ne w₀ hw₀_ne
    have heq := congrFun hx_eig w₀
    simp only [Pi.smul_apply, smul_eq_mul] at heq
    rw [heq] at hAw₀
    by_contra! hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle (hx_nonneg w₀)]
  have hx_pos : ∀ u : V₁, 0 < x u := fun u ↦ by
    by_cases hu : u = u₀
    · subst hu; exact hu₀_pos
    · have hAu := hAx_pos_of_ne u hu
      have heq := congrFun hx_eig u
      simp only [Pi.smul_apply, smul_eq_mul] at heq
      rw [heq] at hAu
      exact pos_of_mul_pos_right hAu hlam₁_pos.le
  -- Step 3: Partwise constancy of `x` and identity `(2 * lam₁ + p i + 1) * c i = 2 * T`.
  let T : ℝ := ∑ w : V₁, x w
  let B : Fin k → ℝ := fun i ↦ ∑ w : V₁, if w.1 = i then x w else 0
  have hrow_eq : ∀ u : V₁, (lam₁ + 1 / 2) * x u = T - (1 / 2 : ℝ) * B u.1 := fun u ↦ by
    have heig_u : (A₁ *ᵥ x) u = lam₁ * x u := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hx_eig u
    have hexp : (A₁ *ᵥ x) u = T - (1 / 2 : ℝ) * B u.1 - (1 / 2 : ℝ) * x u := by
      rw [Matrix.mulVec, dotProduct]
      have hterm : ∀ w : V₁, A₁ u w * x w =
          x w - (1 / 2 : ℝ) * (if w.1 = u.1 then x w else 0) -
            (1 / 2 : ℝ) * (if u = w then x w else 0) := fun w ↦ by
        rw [show A₁ u w = reciprocalDistanceMatrix G₁ u w from rfl,
          reciprocalDistanceMatrix_completeMultipartite_apply hk p hp u w]
        by_cases huw : u = w
        · subst huw; simp; ring
        · by_cases hfst : u.1 = w.1
          · simp [huw, hfst, eq_comm]; ring
          · simp [huw, hfst, Ne.symm hfst]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hself : (∑ w : V₁, if u = w then x w else 0) = x u := by simp
      rw [hself]
    linarith
  let c : Fin k → ℝ := fun i ↦ x ⟨i, ⟨0, hp i⟩⟩
  have hc_pos : ∀ i : Fin k, 0 < c i := fun i ↦ hx_pos ⟨i, ⟨0, hp i⟩⟩
  have hx_const : ∀ (i : Fin k) (a : Fin (p i)), x ⟨i, a⟩ = c i := fun i a ↦ by
    have h1 := hrow_eq ⟨i, a⟩; have h2 := hrow_eq ⟨i, ⟨0, hp i⟩⟩
    exact mul_left_cancel₀ (by linarith) (h1.trans h2.symm)
  have hB_eq : ∀ i : Fin k, B i = (p i : ℝ) * c i := fun i ↦ by
    dsimp [B]
    rw [Fintype.sum_sigma, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i,
        ∑ a : Fin (p j), (if j = i then x ⟨j, a⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [(Finset.mem_erase.mp hj).1]
    rw [hrest, add_zero]
    simp only [↓reduceIte, hx_const i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hT_pos : 0 < T :=
    lt_of_lt_of_le (hc_pos s)
      (Finset.single_le_sum (fun w _ ↦ hx_nonneg w)
        (Finset.mem_univ (⟨s, ⟨0, hp s⟩⟩ : Σ i : Fin k, Fin (p i))))
  have hc_formula : ∀ i : Fin k, (2 * lam₁ + (p i : ℝ) + 1) * c i = 2 * T := fun i ↦ by
    have h := hrow_eq ⟨i, ⟨0, hp i⟩⟩
    dsimp at h
    rw [show x ⟨i, ⟨0, hp i⟩⟩ = c i from rfl, hB_eq i] at h
    linarith
  -- Step 4: Reindex `G₂` onto `V₁` by moving `uStar` from part `s` to part `t`.
  let uStar : Σ i : Fin k, Fin (p i) := ⟨s, ⟨p s - 1, by omega⟩⟩
  let part₂ : V₁ → Fin k := fun u ↦ if u = uStar then t else u.1
  let H₂ : SimpleGraph V₁ := SimpleGraph.comap part₂ ⊤
  let toV₂ : V₁ → Σ i : Fin k, Fin (p' i) := fun u ↦
    if his : u.1 = s then
      if ha : u.2.val < p s - 1 then ⟨s, ⟨u.2.val, by rw [hp'_s]; exact ha⟩⟩
      else ⟨t, ⟨p t, by rw [hp'_t]; exact Nat.lt_succ_self _⟩⟩
    else if hit : u.1 = t then
      ⟨t, ⟨u.2.val, by
        rw [hp'_t]; exact Nat.lt_succ_of_lt (u.2.isLt.trans_eq (congrArg p hit))⟩⟩
    else ⟨u.1, ⟨u.2.val, by rw [hp'_other u.1 his hit]; exact u.2.isLt⟩⟩
  let fromV₂ : (Σ i : Fin k, Fin (p' i)) → V₁ := fun w ↦
    if his : w.1 = s then
      ⟨s, ⟨w.2.val, by
        have := w.2.isLt.trans_eq ((congrArg p' his).trans hp'_s); omega⟩⟩
    else if hit : w.1 = t then
      if hb : w.2.val < p t then ⟨t, ⟨w.2.val, hb⟩⟩ else uStar
    else ⟨w.1, ⟨w.2.val, w.2.isLt.trans_eq (hp'_other w.1 his hit)⟩⟩
  have hto_s_lt : ∀ (a : Fin (p s)) (ha : a.val < p s - 1),
      toV₂ ⟨s, a⟩ = ⟨s, ⟨a.val, by rw [hp'_s]; exact ha⟩⟩ := fun a ha ↦ by
    dsimp only [toV₂]
    rw [dite_eq_left_of_eq_true (eq_true rfl), dite_eq_left_of_eq_true (eq_true ha)]
  have hto_s_ge : ∀ (a : Fin (p s)), ¬(a.val < p s - 1) →
      toV₂ ⟨s, a⟩ = ⟨t, ⟨p t, by rw [hp'_t]; exact Nat.lt_succ_self _⟩⟩ := fun a ha ↦ by
    dsimp only [toV₂]
    rw [dite_eq_left_of_eq_true (eq_true rfl), dite_eq_right_of_eq_false (eq_false ha)]
  have hto_t : ∀ a : Fin (p t),
      toV₂ ⟨t, a⟩ = ⟨t, ⟨a.val, by rw [hp'_t]; exact Nat.lt_succ_of_lt a.isLt⟩⟩ := fun a ↦ by
    dsimp only [toV₂]
    rw [dite_eq_right_of_eq_false (eq_false hst.symm), dite_eq_left_of_eq_true (eq_true rfl)]
  have hto_other : ∀ {i : Fin k} (his : i ≠ s) (hit : i ≠ t) (a : Fin (p i)),
      toV₂ ⟨i, a⟩ = ⟨i, ⟨a.val, by rw [hp'_other i his hit]; exact a.isLt⟩⟩ :=
    fun his hit a ↦ by
      dsimp only [toV₂]
      rw [dite_eq_right_of_eq_false (eq_false his), dite_eq_right_of_eq_false (eq_false hit)]
  have hfr_s : ∀ b : Fin (p' s),
      fromV₂ ⟨s, b⟩ = ⟨s, ⟨b.val, by have := b.isLt.trans_eq hp'_s; omega⟩⟩ := fun b ↦ by
    dsimp only [fromV₂]; rw [dite_eq_left_of_eq_true (eq_true rfl)]
  have hfr_t_lt : ∀ (b : Fin (p' t)) (hb : b.val < p t),
      fromV₂ ⟨t, b⟩ = ⟨t, ⟨b.val, hb⟩⟩ := fun b hb ↦ by
    dsimp only [fromV₂]
    rw [dite_eq_right_of_eq_false (eq_false hst.symm), dite_eq_left_of_eq_true (eq_true rfl),
      dite_eq_left_of_eq_true (eq_true hb)]
  have hfr_t_ge : ∀ (b : Fin (p' t)), ¬(b.val < p t) → fromV₂ ⟨t, b⟩ = uStar := fun b hb ↦ by
    dsimp only [fromV₂]
    rw [dite_eq_right_of_eq_false (eq_false hst.symm), dite_eq_left_of_eq_true (eq_true rfl),
      dite_eq_right_of_eq_false (eq_false hb)]
  have hfr_other : ∀ {i : Fin k} (his : i ≠ s) (hit : i ≠ t) (b : Fin (p' i)),
      fromV₂ ⟨i, b⟩ = ⟨i, ⟨b.val, b.isLt.trans_eq (hp'_other i his hit)⟩⟩ :=
    fun his hit b ↦ by
      dsimp only [fromV₂]
      rw [dite_eq_right_of_eq_false (eq_false his), dite_eq_right_of_eq_false (eq_false hit)]
  have htoV₂_fst : ∀ u : V₁, (toV₂ u).1 = part₂ u := by
    rintro ⟨i, a⟩
    by_cases his : i = s
    · cases his
      by_cases ha : a.val < p s - 1
      · have hne : (⟨s, a⟩ : Σ l : Fin k, Fin (p l)) ≠ uStar := fun h ↦ by
          have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); dsimp [uStar] at this; omega
        rw [hto_s_lt a ha]; dsimp only [part₂]; simp only [hne, ↓reduceIte]
      · have heq : (⟨s, a⟩ : Σ l : Fin k, Fin (p l)) = uStar :=
          sigma_fin_ext rfl (by dsimp [uStar]; have := a.isLt; omega)
        rw [hto_s_ge a ha]; dsimp only [part₂]; simp only [heq, ↓reduceIte]
    · have hne : (⟨i, a⟩ : Σ l : Fin k, Fin (p l)) ≠ uStar := fun h ↦ his (congrArg Sigma.fst h)
      by_cases hit : i = t
      · cases hit; rw [hto_t a]; dsimp only [part₂]; simp only [hne, ↓reduceIte]
      · rw [hto_other his hit a]; dsimp only [part₂]; simp only [hne, ↓reduceIte]
  let iso₂ : H₂ ≃g G₂ :=
    { toFun := toV₂
      invFun := fromV₂
      left_inv := by
        rintro ⟨i, a⟩
        by_cases his : i = s
        · cases his
          by_cases ha : a.val < p s - 1
          · rw [hto_s_lt a ha, hfr_s]
          · rw [hto_s_ge a ha, hfr_t_ge _ (lt_irrefl _)]
            exact sigma_fin_ext rfl (by dsimp [uStar]; have := a.isLt; omega)
        · by_cases hit : i = t
          · cases hit; rw [hto_t a, hfr_t_lt _ a.isLt]
          · rw [hto_other his hit a, hfr_other his hit]
      right_inv := by
        rintro ⟨i, b⟩
        by_cases his : i = s
        · cases his
          rw [hfr_s b, hto_s_lt _ (b.isLt.trans_eq hp'_s)]
        · by_cases hit : i = t
          · cases hit
            by_cases hb : b.val < p t
            · rw [hfr_t_lt b hb, hto_t]
            · rw [hfr_t_ge b hb]; dsimp only [uStar]
              rw [hto_s_ge _ (lt_irrefl _)]
              exact sigma_fin_ext rfl (by have := b.isLt.trans_eq hp'_t; dsimp; omega)
          · rw [hfr_other his hit b, hto_other his hit]
      map_rel_iff' := by intro u w; simp [H₂, G₂, htoV₂_fst] }
  let A₂ := reciprocalDistanceMatrix H₂
  have hSymm₂ := isSymm_reciprocalDistanceMatrix H₂
  have hA₂_apply : ∀ u w : V₁,
      A₂ u w = 1 - (if part₂ u = part₂ w then (1 / 2 : ℝ) else 0) -
        (if u = w then (1 / 2 : ℝ) else 0) := fun u w ↦ by
    by_cases huw : u = w
    · subst huw; change reciprocalDistanceMatrix H₂ u u = _; rw [reciprocalDistanceMatrix_self]
      simp; ring
    · change reciprocalDistanceMatrix H₂ u w = _
      rw [reciprocalDistanceMatrix_of_ne H₂ huw, ← iso₂.dist_eq u w,
        dist_completeMultipartiteGraphFin hk p' hp' (iso₂.injective.ne huw)]
      change ((if (toV₂ u).1 = (toV₂ w).1 then (2 : ℕ) else 1 : ℕ) : ℝ)⁻¹ = _
      rw [htoV₂_fst u, htoV₂_fst w]; simp only [huw, ↓reduceIte]; split_ifs <;> norm_num
  -- Step 4b: Compute the Rayleigh difference `x ⬝ᵥ (A₂ *ᵥ x) - x ⬝ᵥ (A₁ *ᵥ x)`.
  let B' : Fin k → ℝ := fun i ↦ ∑ u : V₁, if part₂ u = i then x u else 0
  have hB'_diff : ∀ i : Fin k,
      B' i = B i + (if t = i then c s else 0) - (if s = i then c s else 0) := fun i ↦ by
    have hx_star : x uStar = c s := hx_const s ⟨p s - 1, by omega⟩
    dsimp [B', B]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ uStar),
      ← Finset.add_sum_erase Finset.univ (fun w : V₁ ↦ if w.1 = i then x w else 0)
        (Finset.mem_univ uStar)]
    have her_eq : ∑ u ∈ Finset.univ.erase uStar, (if part₂ u = i then x u else 0) =
        ∑ u ∈ Finset.univ.erase uStar, (if u.1 = i then x u else 0) :=
      Finset.sum_congr rfl fun u hu ↦ by simp [part₂, (Finset.mem_erase.mp hu).1]
    rw [her_eq, show part₂ uStar = t by simp [part₂], show uStar.1 = s from rfl, hx_star]; ring
  have hquad_diff :
      dotProduct x (A₂ *ᵥ x) - dotProduct x (A₁ *ᵥ x) =
        c s * (((p s : ℝ) - 1) * c s - (p t : ℝ) * c t) := by
    have hpoint : dotProduct x (A₂ *ᵥ x) - dotProduct x (A₁ *ᵥ x) =
        (1 / 2 : ℝ) * (∑ u : V₁, ∑ w : V₁, (if u.1 = w.1 then (1 : ℝ) else 0) * x u * x w -
          ∑ u : V₁, ∑ w : V₁, (if part₂ u = part₂ w then (1 : ℝ) else 0) * x u * x w) := by
      rw [mul_sub]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      change x u * (A₂ u w * x w) - x u * (A₁ u w * x w) = _
      rw [hA₂_apply u w, show A₁ u w = reciprocalDistanceMatrix G₁ u w from rfl,
        reciprocalDistanceMatrix_completeMultipartite_apply hk p hp u w]
      split_ifs <;> ring
    rw [hpoint, quadForm_indicator_partition Sigma.fst x, quadForm_indicator_partition part₂ x]
    change (1 / 2 : ℝ) * ((∑ i : Fin k, B i ^ 2) - ∑ i : Fin k, B' i ^ 2) = _
    have ht_mem : t ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
      ← Finset.add_sum_erase (Finset.univ.erase s) _ ht_mem]
    have hrest0 : ∑ i ∈ (Finset.univ.erase s).erase t, (B i ^ 2 - B' i ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hB'_diff i]
        simp [(Finset.mem_erase.mp hi).1.symm,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1.symm]
    rw [hrest0, add_zero, hB'_diff s, hB'_diff t]
    simp only [↓reduceIte, hst, hst.symm, hB_eq s, hB_eq t]; ring
  -- Step 5: Lower bound `((p s : ℝ) + (p t : ℝ) - 1) / 2 < lam₁` via submatrix interlacing.
  let p_bip : Fin 2 → ℕ := ![p s, p t]
  have hp_bip : ∀ j : Fin 2, 1 ≤ p_bip j := fun j ↦ by fin_cases j <;> simp [p_bip, hp]
  let G_bip := SimpleGraph.completeMultipartiteGraphFin p_bip
  let emb_bip : (Σ j : Fin 2, Fin (p_bip j)) ↪ V₁ :=
    { toFun := fun ⟨j, u⟩ ↦ match j with | 0 => ⟨s, u⟩ | 1 => ⟨t, u⟩
      inj' := by
        rintro ⟨j₁, u₁⟩ ⟨j₂, u₂⟩ h
        fin_cases j₁ <;> fin_cases j₂
        · exact Sigma.ext rfl (Sigma.mk.inj h).2
        · exact absurd (congrArg Sigma.fst h) hst
        · exact absurd (congrArg Sigma.fst h) hst.symm
        · exact Sigma.ext rfl (Sigma.mk.inj h).2 }
  have hemb_fst : ∀ x : Σ j : Fin 2, Fin (p_bip j),
      (emb_bip x).1 = if x.1 = 0 then s else t := by
    rintro ⟨j, u⟩; revert u; fin_cases j <;> intro u <;> rfl
  have hsub_eq : A₁.submatrix emb_bip emb_bip = reciprocalDistanceMatrix G_bip := by
    ext x y
    change reciprocalDistanceMatrix G₁ (emb_bip x) (emb_bip y) =
      reciprocalDistanceMatrix G_bip x y
    rw [reciprocalDistanceMatrix_completeMultipartite_apply hk p hp,
      reciprocalDistanceMatrix_completeMultipartite_apply (by decide) p_bip hp_bip]
    have hiff : ((if x.1 = 0 then s else t) = if y.1 = 0 then s else t) ↔ x.1 = y.1 := by
      rcases x with ⟨j₁, _⟩; rcases y with ⟨j₂, _⟩
      fin_cases j₁ <;> fin_cases j₂ <;> simp [hst, hst.symm]
    simp only [emb_bip.injective.eq_iff, hemb_fst x, hemb_fst y, hiff]
  have hbip_le_lam₁ : reciprocalDistanceSpectralRadius G_bip ≤ lam₁ := by
    have : Nonempty (Σ j : Fin 2, Fin (p_bip j)) := ⟨⟨0, ⟨0, hp s⟩⟩⟩
    have hH₁ := isHermitian_reciprocalDistanceMatrix G₁
    have hH_bip := isHermitian_reciprocalDistanceMatrix G_bip
    have hinter := hH₁.eigenvalues₀_submatrix_le emb_bip ⟨0, Fintype.card_pos⟩
    have hcongr : (hH₁.submatrix emb_bip).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        hH_bip.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      have hfn : ∀ {M₁ M₂ : Matrix (Σ j : Fin 2, Fin (p_bip j)) (Σ j : Fin 2, Fin (p_bip j)) ℝ}
          (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian), M₁ = M₂ →
          h₁.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = h₂.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
        intro _ _ _ _ h; subst h; rfl
      exact hfn (hH₁.submatrix emb_bip) hH_bip hsub_eq
    rw [reciprocalDistanceSpectralRadius_eq_eigenvalues₀_zero G_bip, ← hcongr]
    exact hinter.trans_eq (reciprocalDistanceSpectralRadius_eq_eigenvalues₀_zero G₁).symm
  have hlam₁_lower : ((p s : ℝ) + (p t : ℝ) - 1) / 2 < lam₁ := by
    have hbip_val := reciprocalDistanceSpectralRadius_completeBipartiteFin (hp s) (hp t)
    have ha_pos : (0 : ℝ) < (p s : ℝ) := by exact_mod_cast hp s
    have hb_pos : (0 : ℝ) < (p t : ℝ) := by exact_mod_cast hp t
    have hsq_lt : ((p s : ℝ) + (p t : ℝ)) ^ 2 <
        (p s : ℝ) ^ 2 + 14 * (p s : ℝ) * (p t : ℝ) + (p t : ℝ) ^ 2 := by nlinarith
    have hsqrt_gt : (p s : ℝ) + (p t : ℝ) <
        Real.sqrt ((p s : ℝ) ^ 2 + 14 * (p s : ℝ) * (p t : ℝ) + (p t : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ (p s : ℝ) + (p t : ℝ))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    have hgt : ((p s : ℝ) + (p t : ℝ) - 1) / 2 < reciprocalDistanceSpectralRadius G_bip := by
      change _ <
        reciprocalDistanceSpectralRadius (SimpleGraph.completeMultipartiteGraphFin ![p s, p t])
      rw [hbip_val]; linarith
    exact lt_of_lt_of_le hgt hbip_le_lam₁
  -- Step 6: Conclude `lam₁ < reciprocalDistanceSpectralRadius G₂`.
  have hdiff_real : (p t : ℝ) + 2 ≤ (p s : ℝ) := by exact_mod_cast hdiff
  have hpt_real : (1 : ℝ) ≤ (p t : ℝ) := by exact_mod_cast hpt_ge
  let D_s : ℝ := 2 * lam₁ + (p s : ℝ) + 1
  let D_t : ℝ := 2 * lam₁ + (p t : ℝ) + 1
  have hDs_pos : 0 < D_s := by dsimp [D_s]; linarith
  have hDt_pos : 0 < D_t := by dsimp [D_t]; linarith
  have hlin_pos : 0 < ((p s : ℝ) - 1) * c s - (p t : ℝ) * c t := by
    have hcs : D_s * c s = 2 * T := hc_formula s
    have hct : D_t * c t = 2 * T := hc_formula t
    have hprod_eq :
        D_s * D_t * (((p s : ℝ) - 1) * c s - (p t : ℝ) * c t) =
          2 * T * (2 * lam₁ * ((p s : ℝ) - (p t : ℝ) - 1) +
            ((p s : ℝ) - 2 * (p t : ℝ) - 1)) := by
      calc D_s * D_t * (((p s : ℝ) - 1) * c s - (p t : ℝ) * c t)
          = ((p s : ℝ) - 1) * (D_s * c s) * D_t - (p t : ℝ) * (D_t * c t) * D_s := by ring
        _ = ((p s : ℝ) - 1) * (2 * T) * D_t - (p t : ℝ) * (2 * T) * D_s := by rw [hcs, hct]
        _ = 2 * T * (2 * lam₁ * ((p s : ℝ) - (p t : ℝ) - 1) +
              ((p s : ℝ) - 2 * (p t : ℝ) - 1)) := by dsimp [D_s, D_t]; ring
    have hprod_pos : 0 < D_s * D_t * (((p s : ℝ) - 1) * c s - (p t : ℝ) * c t) := by
      rw [hprod_eq]; exact mul_pos (by linarith) (by nlinarith)
    exact pos_of_mul_pos_right hprod_pos (mul_pos hDs_pos hDt_pos).le
  have hquad_gt : lam₁ < dotProduct x (A₂ *ᵥ x) := by
    have hpos : 0 < c s * (((p s : ℝ) - 1) * c s - (p t : ℝ) * c t) := mul_pos (hc_pos s) hlin_pos
    have hx_A₁ : dotProduct x (A₁ *ᵥ x) = lam₁ := by
      rw [hx_eig, dotProduct_smul, smul_eq_mul, hx_unit, mul_one]
    linarith [hquad_diff]
  have hA₂_le_H₂ : dotProduct x (A₂ *ᵥ x) ≤ reciprocalDistanceSpectralRadius H₂ := by
    rw [reciprocalDistanceSpectralRadius_def]
    simpa [hx_unit] using hSymm₂.dotProduct_mulVec_le_maxEigenvalue_mul x
  rw [← Iso.reciprocalDistanceSpectralRadius_eq iso₂]
  exact lt_of_lt_of_le hquad_gt hA₂_le_H₂

/-- **Adjacent-part balancing strict spectral-radius increase**: if `p ⟨s + 1, hs⟩ + 2 ≤ p s`,
replacing `(p s, p (s + 1))` by `(p s - 1, p (s + 1) + 1)` strictly increases
`reciprocalDistanceSpectralRadius`. -/
theorem reciprocalDistanceSpectralRadius_lt_of_adj_balance {k : ℕ} (p : Fin k → ℕ)
    (hp : ∀ i, 1 ≤ p i) (s : Fin k) (hs : s.val + 1 < k)
    (hdiff : p ⟨s.val + 1, hs⟩ + 2 ≤ p s) :
    reciprocalDistanceSpectralRadius (SimpleGraph.completeMultipartiteGraphFin p) <
      reciprocalDistanceSpectralRadius
        (SimpleGraph.completeMultipartiteGraphFin
          (Function.update (Function.update p s (p s - 1))
            ⟨s.val + 1, hs⟩ (p ⟨s.val + 1, hs⟩ + 1))) :=
  reciprocalDistanceSpectralRadius_lt_of_balance p hp
    (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) hdiff

/-- **Strict increase of reciprocal distance energy under part balancing** for any two indices
`s ≠ t` with `p t + 2 ≤ p s`. -/
theorem reciprocalDistanceEnergy_lt_of_balance {k : ℕ} (p : Fin k → ℕ)
    (hp : ∀ i, 1 ≤ p i) {s t : Fin k} (hst : s ≠ t) (hdiff : p t + 2 ≤ p s) :
    reciprocalDistanceEnergy (SimpleGraph.completeMultipartiteGraphFin p) <
      reciprocalDistanceEnergy
        (SimpleGraph.completeMultipartiteGraphFin
          (Function.update (Function.update p s (p s - 1)) t (p t + 1))) := by
  have hk : 2 ≤ k := by have := s.isLt; have := t.isLt; by_contra!; exact hst (Fin.ext (by omega))
  let p' := Function.update (Function.update p s (p s - 1)) t (p t + 1)
  have hp' : ∀ i : Fin k, 1 ≤ p' i := fun i ↦ by
    by_cases hit : i = t
    · subst hit; simp [p']
    · by_cases his : i = s
      · subst his; have := hp t; simp [p', hst]; omega
      · simp [p', his, hit, hp i]
  rw [reciprocalDistanceEnergy_completeMultipartiteGraphFin hk p hp,
    reciprocalDistanceEnergy_completeMultipartiteGraphFin hk p' hp']
  exact mul_lt_mul_of_pos_left (reciprocalDistanceSpectralRadius_lt_of_balance p hp hst hdiff)
    zero_lt_two

/-- **Strict increase of reciprocal distance energy under adjacent-part balancing**. -/
theorem reciprocalDistanceEnergy_lt_of_adj_balance {k : ℕ} (p : Fin k → ℕ)
    (hp : ∀ i, 1 ≤ p i) (s : Fin k) (hs : s.val + 1 < k)
    (hdiff : p ⟨s.val + 1, hs⟩ + 2 ≤ p s) :
    reciprocalDistanceEnergy (SimpleGraph.completeMultipartiteGraphFin p) <
      reciprocalDistanceEnergy
        (SimpleGraph.completeMultipartiteGraphFin
          (Function.update (Function.update p s (p s - 1))
            ⟨s.val + 1, hs⟩ (p ⟨s.val + 1, hs⟩ + 1))) :=
  reciprocalDistanceEnergy_lt_of_balance p hp
    (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) hdiff

end PartBalancing

/-! ### 4. Extremal Reciprocal Distance Energy Among Complete $k$-Partite Graphs -/

section Extremality

private lemma sum_sq_le_sq_sum {k : ℕ} (p : Fin k → ℕ) :
    ∑ i : Fin k, (p i) ^ 2 ≤ (∑ i : Fin k, p i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, sq]
  exact Finset.single_le_sum (f := fun j ↦ p i * p j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

private lemma sum_update_balance {k : ℕ} (p : Fin k → ℕ) {s t : Fin k} (hst : s ≠ t)
    (hps : 1 ≤ p s) :
    ∑ i : Fin k, Function.update (Function.update p s (p s - 1)) t (p t + 1) i =
      ∑ i : Fin k, p i := by
  let p' := Function.update (Function.update p s (p s - 1)) t (p t + 1)
  have ht_mem : t ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩
  rw [← Finset.add_sum_erase Finset.univ p' (Finset.mem_univ s),
    ← Finset.add_sum_erase (Finset.univ.erase s) p' ht_mem,
    ← Finset.add_sum_erase Finset.univ p (Finset.mem_univ s),
    ← Finset.add_sum_erase (Finset.univ.erase s) p ht_mem]
  have hrest : ∑ i ∈ (Finset.univ.erase s).erase t, p' i =
      ∑ i ∈ (Finset.univ.erase s).erase t, p i :=
    Finset.sum_congr rfl fun i hi ↦ by
      simp [p', (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1]
  rw [hrest, show p' s = p s - 1 by simp [p', hst], show p' t = p t + 1 by simp [p']]
  omega

private lemma sum_sq_update_balance_lt {k : ℕ} (p : Fin k → ℕ) {s t : Fin k} (hst : s ≠ t)
    (hdiff : p t + 2 ≤ p s) :
    ∑ i : Fin k, (Function.update (Function.update p s (p s - 1)) t (p t + 1) i) ^ 2 <
      ∑ i : Fin k, (p i) ^ 2 := by
  let p' := Function.update (Function.update p s (p s - 1)) t (p t + 1)
  have ht_mem : t ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (p' i) ^ 2) (Finset.mem_univ s),
    ← Finset.add_sum_erase (Finset.univ.erase s) (fun i ↦ (p' i) ^ 2) ht_mem,
    ← Finset.add_sum_erase Finset.univ (fun i ↦ (p i) ^ 2) (Finset.mem_univ s),
    ← Finset.add_sum_erase (Finset.univ.erase s) (fun i ↦ (p i) ^ 2) ht_mem]
  have hrest : ∑ i ∈ (Finset.univ.erase s).erase t, (p' i) ^ 2 =
      ∑ i ∈ (Finset.univ.erase s).erase t, (p i) ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      simp [p', (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1]
  rw [hrest, show p' s = p s - 1 by simp [p', hst], show p' t = p t + 1 by simp [p']]
  set d := p s - 1
  have hd_eq : p s = d + 1 := by omega
  have hd_gt : p t + 1 ≤ d := by omega
  rw [hd_eq]; nlinarith

private lemma exists_perm_turan_of_balanced {k n : ℕ} (hk : 1 ≤ k) (p : Fin k → ℕ)
    (hsum : ∑ i : Fin k, p i = n) (hbal : ∀ i j : Fin k, p i ≤ p j + 1) :
    ∃ σ : Equiv.Perm (Fin k),
      ∀ i : Fin k, p i = (if (σ i).val < n % k then n / k + 1 else n / k) := by
  let q := n / k
  let r := n % k
  have hn_eq : k * q + r = n := Nat.div_add_mod n k
  have hr_lt : r < k := Nat.mod_lt n hk
  have hp_le : ∀ i : Fin k, p i ≤ q + 1 := fun i ↦ by
    by_contra! hgt
    have hall : ∀ j : Fin k, q + 1 ≤ p j := fun j ↦ by have := hbal i j; omega
    have hsum_ge : k * q + k ≤ ∑ j : Fin k, p j := by
      calc k * q + k = ∑ _j : Fin k, (q + 1) := by simp [Nat.mul_add]
        _ ≤ ∑ j : Fin k, p j := Finset.sum_le_sum fun j _ ↦ hall j
    omega
  have hp_ge : ∀ i : Fin k, q ≤ p i := fun i ↦ by
    by_contra! hlt
    have hall : ∀ j : Fin k, p j ≤ q := fun j ↦ by have := hbal j i; omega
    rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)] at hsum
    have her : ∑ j ∈ Finset.univ.erase i, p j ≤ (k - 1) * q := by
      calc ∑ j ∈ Finset.univ.erase i, p j
          ≤ ∑ _j ∈ Finset.univ.erase i, q := Finset.sum_le_sum fun j _ ↦ hall j
        _ = (k - 1) * q := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
              smul_eq_mul]
    have hmul : q + (k - 1) * q = k * q := by
      rcases k with _ | k'
      · omega
      · simp [Nat.succ_mul]; ring
    omega
  let S : Finset (Fin k) := Finset.univ.filter fun i ↦ p i = q + 1
  let T : Finset (Fin k) := Finset.univ.filter fun i ↦ i.val < r
  have hp_split : ∀ i : Fin k, p i = q + if i ∈ S then 1 else 0 := fun i ↦ by
    by_cases hi : p i = q + 1
    · simp [S, hi]
    · have hq_eq : p i = q := by have := hp_le i; have := hp_ge i; omega
      simp [S, hq_eq]
  have hS_card : S.card = r := by
    have h1 : ∑ i : Fin k, p i = k * q + S.card := by
      simp_rw [hp_split, Finset.sum_add_distrib]; simp
    omega
  have hT_card : T.card = r := by
    let f : Fin r ↪ Fin k := ⟨fun j ↦ ⟨j.val, lt_trans j.isLt hr_lt⟩,
      fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hT_eq : T = Finset.univ.map f := by
      ext x
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
      exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hT_eq, Finset.card_map, Finset.card_fin]
  let e₁ : {i : Fin k // i ∈ S} ≃ {i : Fin k // i ∈ T} :=
    Fintype.equivOfCardEq (by simp [hS_card, hT_card])
  let e₂ : {i : Fin k // i ∉ S} ≃ {i : Fin k // i ∉ T} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
        Fintype.card_coe, hS_card, hT_card])
  let σ : Equiv.Perm (Fin k) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨σ, fun i ↦ ?_⟩
  change p i = if (σ i).val < r then q + 1 else q
  by_cases hi : i ∈ S
  · have hσi : σ i ∈ T := by
      dsimp [σ]; rw [Equiv.sumCompl_symm_apply_of_pos hi]; exact (e₁ ⟨i, hi⟩).2
    simp [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hσi).2]
  · have hσi : σ i ∉ T := by
      dsimp [σ]; rw [Equiv.sumCompl_symm_apply_of_neg hi]; exact (e₂ ⟨i, hi⟩).2
    have hi_ne : p i ≠ q + 1 := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have hi_eq : p i = q := by have := hp_le i; have := hp_ge i; omega
    have hge : ¬((σ i).val < r) := fun h ↦ hσi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [hi_eq, hge]

private lemma exists_perm_split_of_unbalanced {k n : ℕ} (hk : 1 ≤ k) (p : Fin k → ℕ)
    (hp : ∀ i : Fin k, 1 ≤ p i) (hsum : ∑ i : Fin k, p i = n)
    (hunbal : ¬∃ i j : Fin k, i ≠ j ∧ 2 ≤ p i ∧ 2 ≤ p j) :
    ∃ σ : Equiv.Perm (Fin k),
      ∀ i : Fin k, p i = (if (σ i).val = 0 then n - (k - 1) else 1) := by
  by_cases hall1 : ∀ i : Fin k, p i = 1
  · have hn_eq : n = k := by rw [← hsum]; simp [hall1]
    refine ⟨Equiv.refl _, fun i ↦ ?_⟩
    simp only [Equiv.refl_apply, hall1 i, hn_eq]; split_ifs <;> omega
  · push Not at hall1
    obtain ⟨i₀, hi₀_ne⟩ := hall1
    have hi₀_ge2 : 2 ≤ p i₀ := by have := hp i₀; omega
    have hother1 : ∀ j : Fin k, j ≠ i₀ → p j = 1 := fun j hj ↦ by
      by_contra hj_ne1
      exact hunbal ⟨i₀, j, hj.symm, hi₀_ge2, by have := hp j; omega⟩
    have hpi₀_eq : p i₀ = n - (k - 1) := by
      have h1 : n = p i₀ + (k - 1) := by
        rw [← hsum, ← Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀)]
        have hcongr : ∑ j ∈ Finset.univ.erase i₀, p j = ∑ _j ∈ Finset.univ.erase i₀, 1 :=
          Finset.sum_congr rfl fun j hj ↦ hother1 j (Finset.mem_erase.mp hj).1
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_fin, smul_eq_mul, mul_one]
      omega
    let z0 : Fin k := ⟨0, hk⟩
    let σ : Equiv.Perm (Fin k) := Equiv.swap i₀ z0
    refine ⟨σ, fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi; simp [σ, z0, hpi₀_eq]
    · have hσ_ne : σ i ≠ z0 := fun h ↦
        hi (σ.injective (h.trans (Equiv.swap_apply_left i₀ z0).symm))
      have hval_ne : (σ i).val ≠ 0 := fun h ↦ hσ_ne (Fin.ext h)
      simp only [hval_ne, ↓reduceIte, hother1 i hi]

private lemma upper_extremal_aux {k n : ℕ} (hk : 2 ≤ k) :
    ∀ (M : ℕ) (p : Fin k → ℕ), (∀ i, 1 ≤ p i) → ∑ i, p i = n → ∑ i, (p i) ^ 2 = M →
      reciprocalDistanceEnergy (SimpleGraph.completeMultipartiteGraphFin p) ≤
          reciprocalDistanceEnergy (SimpleGraph.turanGraph n k) ∧
        (reciprocalDistanceEnergy (SimpleGraph.completeMultipartiteGraphFin p) =
            reciprocalDistanceEnergy (SimpleGraph.turanGraph n k) ↔
          Nonempty (SimpleGraph.completeMultipartiteGraphFin p ≃g SimpleGraph.turanGraph n k)) := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro p hp hsum hsq
    by_cases hbal : ∀ s t : Fin k, p s ≤ p t + 1
    · obtain ⟨σ, hσ⟩ := exists_perm_turan_of_balanced (by omega) p hsum hbal
      let e := (completeMultipartiteGraphFinIsoOfPerm σ hσ).trans
        (turanGraphIsoCompleteMultipartite (by omega)).symm
      have heq := Iso.reciprocalDistanceEnergy_eq e
      exact ⟨heq.le, ⟨fun _ ↦ ⟨e⟩, fun _ ↦ heq⟩⟩
    · push Not at hbal
      obtain ⟨s, t, hlt_st⟩ := hbal
      have hdiff : p t + 2 ≤ p s := by omega
      have hst : s ≠ t := fun h ↦ by subst h; omega
      let p' := Function.update (Function.update p s (p s - 1)) t (p t + 1)
      have hp' : ∀ i : Fin k, 1 ≤ p' i := fun i ↦ by
        by_cases hit : i = t
        · subst hit; simp [p']
        · by_cases his : i = s
          · subst his; have := hp t; simp [p', hst]; omega
          · simp [p', his, hit, hp i]
      have hsum' : ∑ i : Fin k, p' i = n := (sum_update_balance p hst (hp s)).trans hsum
      have hsq_lt : ∑ i : Fin k, (p' i) ^ 2 < M := hsq ▸ sum_sq_update_balance_lt p hst hdiff
      have hstrict : reciprocalDistanceEnergy (SimpleGraph.completeMultipartiteGraphFin p) <
          reciprocalDistanceEnergy (SimpleGraph.turanGraph n k) :=
        lt_of_lt_of_le (reciprocalDistanceEnergy_lt_of_balance p hp hst hdiff)
          (ih (∑ i, (p' i) ^ 2) hsq_lt p' hp' hsum' rfl).1
      exact ⟨hstrict.le, ⟨fun heq ↦ absurd heq hstrict.ne,
        fun ⟨e⟩ ↦ absurd (Iso.reciprocalDistanceEnergy_eq e) hstrict.ne⟩⟩

private lemma lower_extremal_aux {k n : ℕ} (hk : 2 ≤ k) :
    ∀ (D : ℕ) (p : Fin k → ℕ), (∀ i, 1 ≤ p i) → ∑ i, p i = n →
      n ^ 2 - ∑ i, (p i) ^ 2 = D →
      reciprocalDistanceEnergy (completeSplitGraph n (k - 1)) ≤
          reciprocalDistanceEnergy (SimpleGraph.completeMultipartiteGraphFin p) ∧
        (reciprocalDistanceEnergy (SimpleGraph.completeMultipartiteGraphFin p) =
            reciprocalDistanceEnergy (completeSplitGraph n (k - 1)) ↔
          Nonempty (SimpleGraph.completeMultipartiteGraphFin p ≃g
            completeSplitGraph n (k - 1))) := by
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro p hp hsum hD
    have hkn : k ≤ n := by
      rw [← hsum]
      exact (by simp : k = ∑ _i : Fin k, 1).trans_le (Finset.sum_le_sum fun i _ ↦ hp i)
    by_cases hunbal : ∃ i j : Fin k, i ≠ j ∧ 2 ≤ p i ∧ 2 ≤ p j
    · obtain ⟨i, j, hij, hi2, hj2⟩ := hunbal
      obtain ⟨s, t, hst, ht2, hts_le⟩ : ∃ s t : Fin k, s ≠ t ∧ 2 ≤ p t ∧ p t ≤ p s :=
        (le_total (p j) (p i)).elim (fun h ↦ ⟨i, j, hij, hj2, h⟩)
          (fun h ↦ ⟨j, i, hij.symm, hi2, h⟩)
      let p'' := Function.update (Function.update p s (p s + 1)) t (p t - 1)
      have hp''_t : p'' t = p t - 1 := by simp [p'']
      have hp''_s : p'' s = p s + 1 := by simp [p'', hst]
      have hp''_other : ∀ l : Fin k, l ≠ s → l ≠ t → p'' l = p l :=
        fun l hls hlt ↦ by simp [p'', hls, hlt]
      have hp'' : ∀ l : Fin k, 1 ≤ p'' l := fun l ↦ by
        by_cases hlt : l = t
        · subst hlt; rw [hp''_t]; omega
        · by_cases hls : l = s
          · subst hls; rw [hp''_s]; omega
          · rw [hp''_other l hls hlt]; exact hp l
      have hdiff'' : p'' t + 2 ≤ p'' s := by rw [hp''_t, hp''_s]; omega
      have hbal_p'' :
          Function.update (Function.update p'' s (p'' s - 1)) t (p'' t + 1) = p := by
        ext l; by_cases hlt : l = t
        · subst hlt; simp [hp''_t]; omega
        · by_cases hls : l = s
          · subst hls; simp [hst, hp''_s]
          · simp [hlt, hls, hp''_other l hls hlt]
      have hsum'' : ∑ l : Fin k, p'' l = n := by
        have h := sum_update_balance p'' hst (hp'' s); rw [hbal_p''] at h; exact h.symm.trans hsum
      have hsq_gt : ∑ l : Fin k, (p l) ^ 2 < ∑ l : Fin k, (p'' l) ^ 2 := by
        have h := sum_sq_update_balance_lt p'' hst hdiff''; rwa [hbal_p''] at h
      have hsq_le_n2 : ∑ l : Fin k, (p'' l) ^ 2 ≤ n ^ 2 := hsum'' ▸ sum_sq_le_sq_sum p''
      have hD_lt : n ^ 2 - ∑ l : Fin k, (p'' l) ^ 2 < D := by omega
      have hE_lt : reciprocalDistanceEnergy (SimpleGraph.completeMultipartiteGraphFin p'') <
          reciprocalDistanceEnergy (SimpleGraph.completeMultipartiteGraphFin p) := by
        have h := reciprocalDistanceEnergy_lt_of_balance p'' hp'' hst hdiff''; rwa [hbal_p''] at h
      have hstrict : reciprocalDistanceEnergy (completeSplitGraph n (k - 1)) <
          reciprocalDistanceEnergy (SimpleGraph.completeMultipartiteGraphFin p) :=
        lt_of_le_of_lt (ih (n ^ 2 - ∑ l, (p'' l) ^ 2) hD_lt p'' hp'' hsum'' rfl).1 hE_lt
      exact ⟨hstrict.le, ⟨fun heq ↦ absurd heq.symm hstrict.ne,
        fun ⟨e⟩ ↦ absurd (Iso.reciprocalDistanceEnergy_eq e).symm hstrict.ne⟩⟩
    · obtain ⟨σ, hσ⟩ := exists_perm_split_of_unbalanced (by omega) p hp hsum hunbal
      let e := (completeMultipartiteGraphFinIsoOfPerm σ hσ).trans
        (completeSplitGraphIsoCompleteMultipartite (by omega) hkn).symm
      have heq := Iso.reciprocalDistanceEnergy_eq e
      exact ⟨heq.symm.le, ⟨fun _ ↦ ⟨e⟩, fun _ ↦ heq⟩⟩

/-- **Lower bound on complete $k$-partite reciprocal distance energy**: for `2 ≤ k` and positive
part sizes `p : Fin k → ℕ` summing to `n`, `completeSplitGraph n (k - 1)` achieves the minimum
reciprocal distance energy. -/
theorem reciprocalDistanceEnergy_completeSplitGraph_le_completeMultipartiteGraphFin {k n : ℕ}
    (hk : 2 ≤ k) (p : Fin k → ℕ) (hp : ∀ i, 1 ≤ p i) (hsum : ∑ i, p i = n) :
    reciprocalDistanceEnergy (completeSplitGraph n (k - 1)) ≤
      reciprocalDistanceEnergy (SimpleGraph.completeMultipartiteGraphFin p) :=
  (lower_extremal_aux hk _ p hp hsum rfl).1

/-- **Upper bound on complete $k$-partite reciprocal distance energy**: for `2 ≤ k` and positive
part sizes `p : Fin k → ℕ` summing to `n`, `SimpleGraph.turanGraph n k` achieves the maximum
reciprocal distance energy. -/
theorem reciprocalDistanceEnergy_completeMultipartiteGraphFin_le_turanGraph {k n : ℕ}
    (hk : 2 ≤ k) (p : Fin k → ℕ) (hp : ∀ i, 1 ≤ p i) (hsum : ∑ i, p i = n) :
    reciprocalDistanceEnergy (SimpleGraph.completeMultipartiteGraphFin p) ≤
      reciprocalDistanceEnergy (SimpleGraph.turanGraph n k) :=
  (upper_extremal_aux hk _ p hp hsum rfl).1

/-- **Equality characterization at the lower bound** for `completeMultipartiteGraphFin p`:
equality with `completeSplitGraph n (k - 1)` holds if and only if the two graphs are isomorphic. -/
theorem reciprocalDistanceEnergy_completeMultipartiteGraphFin_eq_completeSplitGraph_iff {k n : ℕ}
    (hk : 2 ≤ k) (p : Fin k → ℕ) (hp : ∀ i, 1 ≤ p i) (hsum : ∑ i, p i = n) :
    reciprocalDistanceEnergy (SimpleGraph.completeMultipartiteGraphFin p) =
        reciprocalDistanceEnergy (completeSplitGraph n (k - 1)) ↔
      Nonempty (SimpleGraph.completeMultipartiteGraphFin p ≃g completeSplitGraph n (k - 1)) :=
  (lower_extremal_aux hk _ p hp hsum rfl).2

/-- **Equality characterization at the upper bound** for `completeMultipartiteGraphFin p`:
equality with `SimpleGraph.turanGraph n k` holds if and only if the two graphs are isomorphic. -/
theorem reciprocalDistanceEnergy_completeMultipartiteGraphFin_eq_turanGraph_iff {k n : ℕ}
    (hk : 2 ≤ k) (p : Fin k → ℕ) (hp : ∀ i, 1 ≤ p i) (hsum : ∑ i, p i = n) :
    reciprocalDistanceEnergy (SimpleGraph.completeMultipartiteGraphFin p) =
        reciprocalDistanceEnergy (SimpleGraph.turanGraph n k) ↔
      Nonempty (SimpleGraph.completeMultipartiteGraphFin p ≃g SimpleGraph.turanGraph n k) :=
  (upper_extremal_aux hk _ p hp hsum rfl).2

/-- Helper decomposing any finite connected complete $k$-partite graph on $n \ge 2$ vertices into
`completeMultipartiteGraphFin p` with `2 ≤ k`, `∀ i, 1 ≤ p i`, and `∑ i, p i = n`. -/
private lemma exists_iso_completeMultipartiteGraphFin_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n k : ℕ} (hn : 2 ≤ n) (hconn : G.Connected)
    (hmp : G.IsCompleteMultipartite) (hcard : Fintype.card V = n)
    (hchrom : G.chromaticNumber = k) :
    2 ≤ k ∧ ∃ (p : Fin k → ℕ), (∀ i, 1 ≤ p i) ∧ (∑ i, p i = n) ∧
      Nonempty (G ≃g SimpleGraph.completeMultipartiteGraphFin p) := by
  classical
  obtain ⟨u₀, v₀, huv₀⟩ := Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card V)
  have hne_bot : G ≠ ⊥ := fun hbot ↦ by
    obtain ⟨w⟩ := hconn u₀ v₀
    cases w with
    | nil => exact huv₀ rfl
    | cons hadj _ => rw [hbot] at hadj; exact hadj
  have hk2_enat : (2 : ℕ∞) ≤ G.chromaticNumber :=
    SimpleGraph.two_le_chromaticNumber_iff_ne_bot.mpr hne_bot
  rw [hchrom] at hk2_enat
  have hk : 2 ≤ k := by exact_mod_cast hk2_enat
  let S := hmp.setoid
  let W : Quotient S → Type _ := fun c ↦ {x : V // S.r c.out x}
  let e_mp : G ≃g SimpleGraph.completeMultipartiteGraph W := hmp.iso
  have hW_ne : ∀ c : Quotient S, Nonempty (W c) := fun c ↦ ⟨⟨c.out, S.refl c.out⟩⟩
  have hchrom_W : (SimpleGraph.completeMultipartiteGraph W).chromaticNumber =
      Fintype.card (Quotient S) :=
    SimpleGraph.completeMultipartiteGraph.chromaticNumber W (fun c ↦ (hW_ne c).some)
  have hcard_Q : Fintype.card (Quotient S) = k := by
    have hcongr := SimpleGraph.chromaticNumber_congr e_mp
    rw [hchrom, hchrom_W] at hcongr; exact_mod_cast hcongr.symm
  let eQ : Fin k ≃ Quotient S := (Fintype.equivFinOfCardEq hcard_Q).symm
  let p : Fin k → ℕ := fun i ↦ Fintype.card (W (eQ i))
  have hp : ∀ i : Fin k, 1 ≤ p i := fun i ↦ by
    have : Nonempty (W (eQ i)) := hW_ne (eQ i); exact Fintype.card_pos
  let eq_sig : (Σ c : Quotient S, W c) ≃ (Σ i : Fin k, Fin (p i)) :=
    (Equiv.sigmaCongrLeft eQ).symm.trans (Equiv.sigmaCongrRight fun i ↦ Fintype.equivFin (W (eQ i)))
  let e_sig : SimpleGraph.completeMultipartiteGraph W ≃g
      SimpleGraph.completeMultipartiteGraphFin p :=
    { eq_sig with
      map_rel_iff' := fun {u v} ↦ by
        rcases u with ⟨_, _⟩; rcases v with ⟨_, _⟩
        simp [eq_sig, Equiv.sigmaCongrLeft, eQ.symm.injective.ne_iff] }
  let eG := e_mp.trans e_sig
  have hsum : ∑ i : Fin k, p i = n := by
    have hc := Fintype.card_congr eG.toEquiv
    rw [hcard, Fintype.card_sigma] at hc; simpa using hc.symm
  exact ⟨hk, p, hp, hsum, ⟨eG⟩⟩

/-- **Extremal reciprocal distance energy theorem for complete $k$-partite graphs** (both bounds
and equality characterizations): for any finite connected complete $k$-partite graph `G` on `n`
vertices (`Fintype.card V = n`, `G.chromaticNumber = k`),
$$\mathcal{E}_{RD}(CS(n, k - 1)) \le \mathcal{E}_{RD}(G) \le \mathcal{E}_{RD}(T(n, k)),$$
with equality on the left if and only if $G \cong CS(n, k - 1)$ and equality on the right if and
only if $G \cong T(n, k)$. -/
theorem extremal_reciprocalDistanceEnergy_completeMultipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n k : ℕ} (hconn : G.Connected) (hmp : G.IsCompleteMultipartite)
    (hcard : Fintype.card V = n) (hchrom : G.chromaticNumber = k) :
    (reciprocalDistanceEnergy (completeSplitGraph n (k - 1)) ≤ reciprocalDistanceEnergy G ∧
        reciprocalDistanceEnergy G ≤ reciprocalDistanceEnergy (SimpleGraph.turanGraph n k)) ∧
      (reciprocalDistanceEnergy G = reciprocalDistanceEnergy (completeSplitGraph n (k - 1)) ↔
        Nonempty (G ≃g completeSplitGraph n (k - 1))) ∧
      (reciprocalDistanceEnergy G = reciprocalDistanceEnergy (SimpleGraph.turanGraph n k) ↔
        Nonempty (G ≃g SimpleGraph.turanGraph n k)) := by
  have : Nonempty V := hconn.nonempty
  have hn_pos : 1 ≤ n := hcard ▸ Fintype.card_pos
  rcases eq_or_lt_of_le hn_pos with hn1 | hn2
  · subst hn1
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hG_bot : G = ⊥ := by ext u v; simp [Subsingleton.elim u v]
    have hk1 : k = 1 := by
      rw [hG_bot, SimpleGraph.chromaticNumber_bot] at hchrom; exact_mod_cast hchrom.symm
    subst hk1
    let eV : V ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
    let e_sp : G ≃g completeSplitGraph 1 0 :=
      { eV with map_rel_iff' := by intro u v; simp [Subsingleton.elim u v] }
    let e_tu : G ≃g SimpleGraph.turanGraph 1 1 :=
      { eV with map_rel_iff' := by intro u v; simp [Subsingleton.elim u v] }
    have hE_sp := Iso.reciprocalDistanceEnergy_eq e_sp
    have hE_tu := Iso.reciprocalDistanceEnergy_eq e_tu
    exact ⟨⟨hE_sp.symm.le, hE_tu.le⟩, ⟨fun _ ↦ ⟨e_sp⟩, fun _ ↦ hE_sp⟩,
      ⟨fun _ ↦ ⟨e_tu⟩, fun _ ↦ hE_tu⟩⟩
  · obtain ⟨hk, p, hp, hsum, ⟨eG⟩⟩ :=
      exists_iso_completeMultipartiteGraphFin_of_connected hn2 hconn hmp hcard hchrom
    have hE_eq := Iso.reciprocalDistanceEnergy_eq eG
    have hlo := reciprocalDistanceEnergy_completeSplitGraph_le_completeMultipartiteGraphFin
      hk p hp hsum
    have hhi := reciprocalDistanceEnergy_completeMultipartiteGraphFin_le_turanGraph hk p hp hsum
    have hiff_sp := reciprocalDistanceEnergy_completeMultipartiteGraphFin_eq_completeSplitGraph_iff
      hk p hp hsum
    have hiff_tu := reciprocalDistanceEnergy_completeMultipartiteGraphFin_eq_turanGraph_iff
      hk p hp hsum
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [hE_eq, hiff_sp]; exact ⟨fun ⟨e⟩ ↦ ⟨eG.trans e⟩, fun ⟨e⟩ ↦ ⟨eG.symm.trans e⟩⟩
    · rw [hE_eq, hiff_tu]; exact ⟨fun ⟨e⟩ ↦ ⟨eG.trans e⟩, fun ⟨e⟩ ↦ ⟨eG.symm.trans e⟩⟩

/-- **Double inequality for reciprocal distance energy** of any finite connected complete
$k$-partite graph `G` on `n` vertices. -/
theorem reciprocalDistanceEnergy_completeSplitGraph_le_and_le_turanGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n k : ℕ} (hconn : G.Connected) (hmp : G.IsCompleteMultipartite)
    (hcard : Fintype.card V = n) (hchrom : G.chromaticNumber = k) :
    reciprocalDistanceEnergy (completeSplitGraph n (k - 1)) ≤ reciprocalDistanceEnergy G ∧
      reciprocalDistanceEnergy G ≤ reciprocalDistanceEnergy (SimpleGraph.turanGraph n k) :=
  (extremal_reciprocalDistanceEnergy_completeMultipartite hconn hmp hcard hchrom).1

/-- **Lower-bound equality characterization** for any finite connected complete $k$-partite graph
`G` on `n` vertices: $\mathcal{E}_{RD}(G) = \mathcal{E}_{RD}(CS(n, k - 1))$ iff
$G \cong CS(n, k - 1)$. -/
theorem reciprocalDistanceEnergy_eq_completeSplitGraph_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n k : ℕ} (hconn : G.Connected) (hmp : G.IsCompleteMultipartite)
    (hcard : Fintype.card V = n) (hchrom : G.chromaticNumber = k) :
    reciprocalDistanceEnergy G = reciprocalDistanceEnergy (completeSplitGraph n (k - 1)) ↔
      Nonempty (G ≃g completeSplitGraph n (k - 1)) :=
  (extremal_reciprocalDistanceEnergy_completeMultipartite hconn hmp hcard hchrom).2.1

/-- **Upper-bound equality characterization** for any finite connected complete $k$-partite graph
`G` on `n` vertices: $\mathcal{E}_{RD}(G) = \mathcal{E}_{RD}(T(n, k))$ iff $G \cong T(n, k)$. -/
theorem reciprocalDistanceEnergy_eq_turanGraph_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n k : ℕ} (hconn : G.Connected) (hmp : G.IsCompleteMultipartite)
    (hcard : Fintype.card V = n) (hchrom : G.chromaticNumber = k) :
    reciprocalDistanceEnergy G = reciprocalDistanceEnergy (SimpleGraph.turanGraph n k) ↔
      Nonempty (G ≃g SimpleGraph.turanGraph n k) :=
  (extremal_reciprocalDistanceEnergy_completeMultipartite hconn hmp hcard hchrom).2.2

end Extremality

/-! ### 5. Concrete Non-Degenerate Benchmark: $K_{3, 2, 1}$ ($n = 6, k = 3$) -/

section Benchmark

/-- Concrete non-degenerate benchmark on $G = K_{3, 2, 1}$ (`n = 6`, `k = 3`): `G` is connected,
complete multipartite, has `6` vertices and chromatic number `3`, is non-isomorphic to both
`completeSplitGraph 6 2` ($K_{4, 1, 1}$) and `SimpleGraph.turanGraph 6 3` ($K_{2, 2, 2}$), and
satisfies the strict double inequality
$$\mathcal{E}_{RD}(CS(6, 2)) < \mathcal{E}_{RD}(K_{3, 2, 1}) < \mathcal{E}_{RD}(T(6, 3)).$$ -/
theorem strict_extremality_completeMultipartite_three_two_one :
    let G := SimpleGraph.completeMultipartiteGraphFin ![3, 2, 1]
    G.Connected ∧
      G.IsCompleteMultipartite ∧
      Fintype.card (Σ i : Fin 3, Fin (![3, 2, 1] i)) = 6 ∧
      G.chromaticNumber = (3 : ℕ) ∧
      ¬Nonempty (G ≃g completeSplitGraph 6 2) ∧
      ¬Nonempty (G ≃g SimpleGraph.turanGraph 6 3) ∧
      reciprocalDistanceEnergy (completeSplitGraph 6 2) < reciprocalDistanceEnergy G ∧
      reciprocalDistanceEnergy G < reciprocalDistanceEnergy (SimpleGraph.turanGraph 6 3) := by
  intro G
  have hp : ∀ i : Fin 3, 1 ≤ (![3, 2, 1] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hconn : G.Connected := connected_completeMultipartiteGraphFin (by decide) ![3, 2, 1] hp
  have hmp : G.IsCompleteMultipartite :=
    SimpleGraph.completeMultipartiteGraph.isCompleteMultipartite _
  have hcard : Fintype.card (Σ i : Fin 3, Fin (![3, 2, 1] i)) = 6 := by decide
  have hchrom : G.chromaticNumber = (3 : ℕ) := by
    have h := SimpleGraph.completeMultipartiteGraph.chromaticNumber
      (fun i : Fin 3 ↦ Fin (![3, 2, 1] i)) (fun i ↦ ⟨0, hp i⟩)
    simpa using h
  have hnot_sp : ¬Nonempty (G ≃g completeSplitGraph 6 2) := by
    rintro ⟨e⟩
    let e_sp := completeSplitGraphIsoCompleteMultipartite (n := 6) (k := 3) (by decide) (by decide)
    have hms := (nonempty_iso_completeMultipartiteGraphFin_iff_multiset _ _).mp ⟨e.trans e_sp⟩
    have hc4 := congrArg (Multiset.count 4) hms
    revert hc4; decide
  have hnot_tu : ¬Nonempty (G ≃g SimpleGraph.turanGraph 6 3) := by
    rintro ⟨e⟩
    let e_tu := turanGraphIsoCompleteMultipartite (n := 6) (k := 3) (by decide)
    have hms := (nonempty_iso_completeMultipartiteGraphFin_iff_multiset _ _).mp ⟨e.trans e_tu⟩
    have hc3 := congrArg (Multiset.count 3) hms
    revert hc3; decide
  obtain ⟨⟨hlo, hhi⟩, hiff_sp, hiff_tu⟩ :=
    extremal_reciprocalDistanceEnergy_completeMultipartite hconn hmp hcard hchrom
  have hne_sp : reciprocalDistanceEnergy G ≠ reciprocalDistanceEnergy (completeSplitGraph 6 2) :=
    fun h ↦ hnot_sp (hiff_sp.mp h)
  have hne_tu : reciprocalDistanceEnergy G ≠
      reciprocalDistanceEnergy (SimpleGraph.turanGraph 6 3) :=
    fun h ↦ hnot_tu (hiff_tu.mp h)
  exact ⟨hconn, hmp, hcard, hchrom, hnot_sp, hnot_tu,
    lt_of_le_of_ne hlo hne_sp.symm, lt_of_le_of_ne hhi hne_tu⟩

end Benchmark

end Papers.arxiv_2204_09872
