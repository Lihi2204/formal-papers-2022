module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Ghodousian, Sara Zal, "Comparison of
   solutions resulted from direct problems formulated as FRE", arXiv:2207.12183,
   https://arxiv.org/abs/2207.12183. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.CompositionalInference
public import Mathlib.Data.Matrix.Basic

/-!
# Direct Fuzzy Relational Equation Problems and Similarity-Difference Reformulation

This module develops the foundational definitions, fold calculus, monotonicity laws, and
similarity-difference reformulation for direct problems formulated as fuzzy relational equations
(FRE) $x \circ A = b$ on the real unit interval $[0, 1]$.

## Main declarations

- `snormFold`: finite fold of a triangular conorm `SNorm` over a `Finset`, together
  with empty/insert/singleton evaluation, congruence, monotonicity, order-dominance bounds
  (`snormFold_godel_eq_sup`, `sup_le_snormFold`, `snormFold_le_drastic`), single-support reduction
  (`snormFold_eq_sup_of_subsingleton`), and drastic-sum saturation
  (`snormFold_drastic_eq_one_of_two_ne_zero`, `snormFold_drastic_eq_one_iff`).
- `Papers.arxiv_2207_12183.freCol`, `Papers.arxiv_2207_12183.freSolve`,
  `Papers.arxiv_2207_12183.freMaxCol`, `Papers.arxiv_2207_12183.freMaxSolve`: direct
  $(S, T)$-composition and $\max$-$T$ composition for fuzzy relational equations $x \circ A = b$,
  coincidence at $S = S_{\mathrm{G}}$, monotonicity in $S$, $T$, $x$, and $A$, and upper/lower
  bounds against $(S_{\mathrm{D}}, T_{\mathrm{G}})$ and $(\max, T_{\mathrm{G}})$.
- `Papers.arxiv_2207_12183.min_le_lukasiewiczBiResid`,
  `Papers.arxiv_2207_12183.min_eq_lukasiewiczBiResid_iff_max_eq_one`,
  `min_lt_lukasiewiczBiResid_iff_max_lt_one`: exact order and equality comparisons
  between $\min(u, v)$ and the Łukasiewicz bi-residuum $1 - |u - v|$.
- `Papers.arxiv_2207_12183.diffMaxCol`, `Papers.arxiv_2207_12183.diffMaxSolve`,
  `Papers.arxiv_2207_12183.symm_inf'_eq_diffMaxCol`,
  `one_sub_inf_abs_eq_coe_diffMaxCol`: the similarity-difference direct problem
  $\max_i (1 - |x_i - a_{ij}|)$ and its equivalence with $1 - \min_i |x_i - a_{ij}|$ when
  `NeZero n`.

## Source correspondence

All references refer to `main.tex` (`arXiv:2207.12183`):

- Eq. (1) (`\label{GrindEQ__1_}`): `Papers.arxiv_2207_12183.freMaxSolve`,
  `Papers.arxiv_2207_12183.freSolve`.
- Eq. (2) (`\label{GrindEQ__2_}`): `Papers.arxiv_2207_12183.freMaxCol`,
  `Papers.arxiv_2207_12183.freCol`, `Papers.arxiv_2207_12183.snormFold`,
  `Papers.arxiv_2207_12183.freCol_godel_eq_freMaxCol`,
  `Papers.arxiv_2207_12183.freSolve_godel_eq_freMaxSolve`.
- Eq. (3) (`\label{GrindEQ__3_}`): `Papers.arxiv_2207_12183.symm_inf'_eq_diffMaxCol`,
  `Papers.arxiv_2207_12183.one_sub_inf_abs_eq_coe_diffMaxCol`.
- Eq. (4) (`\label{GrindEQ__4_}`): `Papers.arxiv_2207_12183.diffMaxCol`,
  `Papers.arxiv_2207_12183.diffMaxSolve`, `Papers.arxiv_2207_12183.symm_inf'_eq_diffMaxCol`,
  `Papers.arxiv_2207_12183.one_sub_inf_abs_eq_coe_diffMaxCol`.
- Eq. (5) (`\label{5}`): `Papers.arxiv_2207_12183.min_le_lukasiewiczBiResid`.
-/

@[expose] public section

namespace Papers.arxiv_2207_12183

open unitInterval

section SNormFold

/-- Finite fold of a triangular conorm `S : SNorm` over a finite index set `s : Finset ι` with
neutral seed `0 : unitInterval`. -/
noncomputable def snormFold (S : SNorm) {ι : Type*} (s : Finset ι) (v : ι → unitInterval) :
    unitInterval :=
  have _hcomm : Std.Commutative (fun a b ↦ S a b) := ⟨S.comm⟩
  have _hassoc : Std.Associative (fun a b ↦ S a b) := ⟨S.assoc⟩
  s.fold (fun a b ↦ S a b) 0 v

/-- Definitional unfolding of `snormFold` in terms of `Finset.fold`. -/
lemma snormFold_def (S : SNorm) {ι : Type*} (s : Finset ι) (v : ι → unitInterval) :
    snormFold S s v =
      (have _hcomm : Std.Commutative (fun a b ↦ S a b) := ⟨S.comm⟩
       have _hassoc : Std.Associative (fun a b ↦ S a b) := ⟨S.assoc⟩
       s.fold (fun a b ↦ S a b) 0 v) := rfl

/-- Folding any triangular conorm over the empty finset returns `0`. -/
@[simp, grind =]
lemma snormFold_empty (S : SNorm) {ι : Type*} (v : ι → unitInterval) :
    snormFold S ∅ v = 0 := rfl

/-- Folding a triangular conorm over `insert a s` (with `a ∉ s`) applies `S (v a)` to the fold
over `s`. -/
@[simp, grind =]
lemma snormFold_insert (S : SNorm) {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι}
    (ha : a ∉ s) (v : ι → unitInterval) :
    snormFold S (insert a s) v = S (v a) (snormFold S s v) := by
  have _hcomm : Std.Commutative (fun a b ↦ S a b) := ⟨S.comm⟩
  have _hassoc : Std.Associative (fun a b ↦ S a b) := ⟨S.assoc⟩
  exact Finset.fold_insert ha

/-- Folding any triangular conorm over a singleton `{a}` returns `v a`. -/
@[simp, grind =]
lemma snormFold_singleton (S : SNorm) {ι : Type*} (a : ι) (v : ι → unitInterval) :
    snormFold S {a} v = v a := by
  have _hcomm : Std.Commutative (fun a b ↦ S a b) := ⟨S.comm⟩
  have _hassoc : Std.Associative (fun a b ↦ S a b) := ⟨S.assoc⟩
  change ({a} : Finset ι).fold (fun x y ↦ S x y) 0 v = v a
  rw [Finset.fold_singleton, S.zero_right]

/-- Congruence for `snormFold`: pointwise equal families on `s` have equal `S`-folds. -/
lemma snormFold_congr (S : SNorm) {ι : Type*} {s : Finset ι} {u v : ι → unitInterval}
    (h : ∀ i ∈ s, u i = v i) : snormFold S s u = snormFold S s v := by
  have _hcomm : Std.Commutative (fun a b ↦ S a b) := ⟨S.comm⟩
  have _hassoc : Std.Associative (fun a b ↦ S a b) := ⟨S.assoc⟩
  exact Finset.fold_congr h

/-- Pointwise monotonicity of `snormFold` in the indexed family `v` over `s`. -/
theorem snormFold_mono (S : SNorm) {ι : Type*} (s : Finset ι) {u v : ι → unitInterval}
    (h : ∀ i ∈ s, u i ≤ v i) : snormFold S s u ≤ snormFold S s v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [snormFold_insert S ha, snormFold_insert S ha]
    exact S.mono (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Dominance monotonicity of `snormFold` in the triangular conorm argument: if `S₁ ≤ S₂`, then
`snormFold S₁ s v ≤ snormFold S₂ s v`. -/
theorem snormFold_le_of_le {S₁ S₂ : SNorm} (hS : S₁ ≤ S₂) {ι : Type*} (s : Finset ι)
    (v : ι → unitInterval) : snormFold S₁ s v ≤ snormFold S₂ s v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [snormFold_insert S₁ ha, snormFold_insert S₂ ha]
    exact (hS (v a) (snormFold S₁ s v)).trans (S₂.mono le_rfl ih)

/-- Each member entry `v i` (`i ∈ s`) is bounded above by `snormFold S s v`. -/
lemma le_snormFold_of_mem (S : SNorm) {ι : Type*} {s : Finset ι} {v : ι → unitInterval}
    {i : ι} (hi : i ∈ s) : v i ≤ snormFold S s v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hi
  | insert a s ha ih =>
    rw [snormFold_insert S ha]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact S.left_le (v i) (snormFold S s v)
    · exact (ih his).trans (S.right_le (v a) (snormFold S s v))

/-- An `S`-fold over `s` vanishes if and only if every member entry on `s` vanishes. -/
theorem snormFold_eq_zero_iff (S : SNorm) {ι : Type*} (s : Finset ι) (v : ι → unitInterval) :
    snormFold S s v = 0 ↔ ∀ i ∈ s, v i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [snormFold_insert S ha, S.eq_zero_iff, ih, Finset.forall_mem_insert]

/-- Folding the Gödel triangular conorm `SNorm.godel` (`max`) coincides with `Finset.sup` on
`unitInterval`. -/
@[simp, grind =]
lemma snormFold_godel_eq_sup {ι : Type*} (s : Finset ι) (v : ι → unitInterval) :
    snormFold SNorm.godel s v = s.sup v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [snormFold_insert _ ha, SNorm.godel_apply, ih, Finset.sup_insert]

/-- Any `S`-fold over `s` dominates the supremum `s.sup v`. -/
theorem sup_le_snormFold (S : SNorm) {ι : Type*} (s : Finset ι) (v : ι → unitInterval) :
    s.sup v ≤ snormFold S s v :=
  Finset.sup_le fun _ hi ↦ le_snormFold_of_mem S hi

/-- Any `S`-fold over `s` is bounded above by the drastic s-norm fold over `s`. -/
theorem snormFold_le_drastic (S : SNorm) {ι : Type*} (s : Finset ι) (v : ι → unitInterval) :
    snormFold S s v ≤ snormFold SNorm.drastic s v :=
  snormFold_le_of_le S.le_drastic s v

/-- If `i₀ ∈ s` and all other entries of `v` on `s` vanish, then `snormFold S s v = v i₀` for any
triangular conorm `S`. -/
theorem snormFold_eq_of_mem_eq_zero_all_others (S : SNorm) {ι : Type*} {s : Finset ι}
    {v : ι → unitInterval} {i₀ : ι} (hi₀ : i₀ ∈ s) (hother : ∀ i ∈ s, i ≠ i₀ → v i = 0) :
    snormFold S s v = v i₀ := by
  classical
  rw [← Finset.insert_erase hi₀, snormFold_insert S (Finset.notMem_erase i₀ s)]
  have hzero : snormFold S (s.erase i₀) v = 0 :=
    (snormFold_eq_zero_iff S (s.erase i₀) v).mpr fun j hj ↦
      hother j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  rw [hzero, S.zero_right]

/-- If at most one element of `s` has a nonzero value under `v`, then `snormFold S s v` equals
the supremum `s.sup v` for every triangular conorm `S`. -/
theorem snormFold_eq_sup_of_subsingleton (S : SNorm) {ι : Type*} {s : Finset ι}
    {v : ι → unitInterval} (hsub : ∀ i ∈ s, ∀ j ∈ s, v i ≠ 0 → v j ≠ 0 → i = j) :
    snormFold S s v = s.sup v := by
  classical
  by_cases hex : ∃ i₀ ∈ s, v i₀ ≠ 0
  · rcases hex with ⟨i₀, hi₀, hvi₀⟩
    have hother : ∀ i ∈ s, i ≠ i₀ → v i = 0 := fun i hi hne ↦ by
      by_contra hvi
      exact hne (hsub i hi i₀ hi₀ hvi hvi₀)
    rw [snormFold_eq_of_mem_eq_zero_all_others S hi₀ hother]
    refine le_antisymm (Finset.le_sup hi₀) (Finset.sup_le fun i hi ↦ ?_)
    by_cases heq : i = i₀
    · rw [heq]
    · rw [hother i hi heq]; exact nonneg'
  · push Not at hex
    have hzero : snormFold S s v = 0 := (snormFold_eq_zero_iff S s v).mpr hex
    have hsup : s.sup v = 0 := le_antisymm
      (Finset.sup_le fun i hi ↦ by rw [hex i hi]) nonneg'
    rw [hzero, hsup]

/-- If `s` contains at least two distinct indices where `v` is nonzero, then folding the drastic
triangular conorm `SNorm.drastic` over `s` saturates to `1`. -/
theorem snormFold_drastic_eq_one_of_two_ne_zero {ι : Type*} {s : Finset ι}
    {v : ι → unitInterval}
    (htwo : ∃ i₁ ∈ s, ∃ i₂ ∈ s, i₁ ≠ i₂ ∧ v i₁ ≠ 0 ∧ v i₂ ≠ 0) :
    snormFold SNorm.drastic s v = 1 := by
  classical
  rcases htwo with ⟨i₁, hi₁, i₂, hi₂, hne, hv₁, hv₂⟩
  rw [← Finset.insert_erase hi₁, snormFold_insert _ (Finset.notMem_erase i₁ s)]
  have hi₂_erase : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, hi₂⟩
  have hr : snormFold SNorm.drastic (s.erase i₁) v ≠ 0 := fun h0 ↦
    hv₂ (le_antisymm ((le_snormFold_of_mem SNorm.drastic hi₂_erase).trans_eq h0) nonneg')
  have hmin : min (v i₁) (snormFold SNorm.drastic (s.erase i₁) v) ≠ 0 :=
    mt unitInterval.min_eq_zero_iff.mp (not_or.mpr ⟨hv₁, hr⟩)
  simp only [SNorm.drastic_apply, hmin, ↓reduceIte]

/-- The drastic s-norm fold over `s` equals `1` if and only if either some entry on `s` equals `1`
or at least two distinct entries on `s` are nonzero. -/
theorem snormFold_drastic_eq_one_iff {ι : Type*} (s : Finset ι) (v : ι → unitInterval) :
    snormFold SNorm.drastic s v = 1 ↔
      (∃ i ∈ s, v i = 1) ∨ (∃ i₁ ∈ s, ∃ i₂ ∈ s, i₁ ≠ i₂ ∧ v i₁ ≠ 0 ∧ v i₂ ≠ 0) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases htwo : ∃ i₁ ∈ s, ∃ i₂ ∈ s, i₁ ≠ i₂ ∧ v i₁ ≠ 0 ∧ v i₂ ≠ 0
    · exact Or.inr htwo
    · left
      have hsub : ∀ i ∈ s, ∀ j ∈ s, v i ≠ 0 → v j ≠ 0 → i = j := by
        intro i hi j hj hvi hvj
        by_contra hne
        exact htwo ⟨i, hi, j, hj, hne, hvi, hvj⟩
      rw [snormFold_eq_sup_of_subsingleton SNorm.drastic hsub] at h
      by_cases hex : ∃ i₀ ∈ s, v i₀ ≠ 0
      · rcases hex with ⟨i₀, hi₀, hvi₀⟩
        refine ⟨i₀, hi₀, le_antisymm le_one' ?_⟩
        rw [← h]
        refine Finset.sup_le fun i hi ↦ ?_
        by_cases heq : i = i₀
        · rw [heq]
        · have hvi0 : v i = 0 := by
            by_contra hvi
            exact heq (hsub i hi i₀ hi₀ hvi hvi₀)
          rw [hvi0]; exact nonneg'
      · push Not at hex
        have hsup : s.sup v = 0 := le_antisymm
          (Finset.sup_le fun i hi ↦ by rw [hex i hi]) nonneg'
        exact False.elim (zero_ne_one (hsup.symm.trans h))
  · rintro (⟨i, hi, hvi⟩ | htwo)
    · exact le_antisymm le_one' (hvi ▸ le_snormFold_of_mem SNorm.drastic hi)
    · exact snormFold_drastic_eq_one_of_two_ne_zero htwo

end SNormFold

section DirectProblem

/-- The `j`-th component of the generalized `(S, T)` direct fuzzy relational composition
$x \circ_{(S, T)} a_j = \mathop{S}_{i=1}^n \{ T(x_i, a_{ij}) \}$. -/
noncomputable def freCol (S : SNorm) (T : TNorm) {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) : unitInterval :=
  snormFold S Finset.univ (fun i ↦ T (x i) (A i j))

/-- Function-level definitional unfolding of `freCol`. -/
lemma freCol_def (S : SNorm) (T : TNorm) {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) :
    freCol S T x A = fun j ↦ snormFold S Finset.univ (fun i ↦ T (x i) (A i j)) := rfl

/-- Pointwise evaluation of `freCol`. -/
@[simp, grind =]
lemma freCol_apply (S : SNorm) (T : TNorm) {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    freCol S T x A j = snormFold S Finset.univ (fun i ↦ T (x i) (A i j)) := rfl

/-- Solution vector $b = x \circ_{(S, T)} A$ of the generalized direct fuzzy relational equation
problem. -/
noncomputable def freSolve (S : SNorm) (T : TNorm) {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) : Fin m → unitInterval :=
  fun j ↦ freCol S T x A j

/-- Function-level definitional unfolding of `freSolve`. -/
lemma freSolve_def (S : SNorm) (T : TNorm) {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) :
    freSolve S T x A = fun j ↦ freCol S T x A j := rfl

/-- Componentwise evaluation of `freSolve`. -/
@[simp, grind =]
lemma freSolve_apply (S : SNorm) (T : TNorm) {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    freSolve S T x A j = freCol S T x A j := rfl

/-- The `j`-th component of the standard $\max$-$T$ direct fuzzy relational composition
$x \circ a_j = \max_{i=1}^n \{ T(x_i, a_{ij}) \}$. -/
noncomputable def freMaxCol (T : TNorm) {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) : unitInterval :=
  Finset.univ.sup (fun i ↦ T (x i) (A i j))

/-- Function-level definitional unfolding of `freMaxCol`. -/
lemma freMaxCol_def (T : TNorm) {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) :
    freMaxCol T x A = fun j ↦ Finset.univ.sup (fun i ↦ T (x i) (A i j)) := rfl

/-- Pointwise evaluation of `freMaxCol`. -/
@[simp, grind =]
lemma freMaxCol_apply (T : TNorm) {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    freMaxCol T x A j = Finset.univ.sup (fun i ↦ T (x i) (A i j)) := rfl

/-- Solution vector $b = x \circ_T A$ of the standard $\max$-$T$ direct fuzzy relational equation
problem. -/
noncomputable def freMaxSolve (T : TNorm) {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) : Fin m → unitInterval :=
  fun j ↦ freMaxCol T x A j

/-- Function-level definitional unfolding of `freMaxSolve`. -/
lemma freMaxSolve_def (T : TNorm) {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) :
    freMaxSolve T x A = fun j ↦ freMaxCol T x A j := rfl

/-- Componentwise evaluation of `freMaxSolve`. -/
@[simp, grind =]
lemma freMaxSolve_apply (T : TNorm) {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    freMaxSolve T x A j = freMaxCol T x A j := rfl

/-- Evaluating `freCol` at the Gödel triangular conorm `SNorm.godel` yields `freMaxCol`. -/
lemma freCol_godel_eq_freMaxCol (T : TNorm) {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    freCol SNorm.godel T x A j = freMaxCol T x A j :=
  snormFold_godel_eq_sup Finset.univ (fun i ↦ T (x i) (A i j))

/-- Evaluating `freSolve` at the Gödel triangular conorm `SNorm.godel` yields `freMaxSolve`. -/
lemma freSolve_godel_eq_freMaxSolve (T : TNorm) {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) :
    freSolve SNorm.godel T x A = freMaxSolve T x A :=
  funext fun j ↦ freCol_godel_eq_freMaxCol T x A j

/-- Monotonicity of `freCol` in the triangular conorm `S`: if `S₁ ≤ S₂`, then
`freCol S₁ T x A j ≤ freCol S₂ T x A j`. -/
theorem freCol_mono_snorm {S₁ S₂ : SNorm} (hS : S₁ ≤ S₂) (T : TNorm) {n m : ℕ}
    (x : Fin n → unitInterval) (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    freCol S₁ T x A j ≤ freCol S₂ T x A j :=
  snormFold_le_of_le hS Finset.univ (fun i ↦ T (x i) (A i j))

/-- Monotonicity of `freCol` in the triangular norm `T`: if `T₁ ≤ T₂`, then
`freCol S T₁ x A j ≤ freCol S T₂ x A j`. -/
theorem freCol_mono_tnorm (S : SNorm) {T₁ T₂ : TNorm} (hT : T₁ ≤ T₂) {n m : ℕ}
    (x : Fin n → unitInterval) (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    freCol S T₁ x A j ≤ freCol S T₂ x A j :=
  snormFold_mono S Finset.univ fun i _ ↦ hT (x i) (A i j)

/-- Monotonicity of `freCol` in the input vector `x`: if `x₁ ≤ x₂`, then
`freCol S T x₁ A j ≤ freCol S T x₂ A j`. -/
theorem freCol_mono_vec (S : SNorm) (T : TNorm) {n m : ℕ} {x₁ x₂ : Fin n → unitInterval}
    (hx : x₁ ≤ x₂) (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    freCol S T x₁ A j ≤ freCol S T x₂ A j :=
  snormFold_mono S Finset.univ fun i _ ↦ T.mono_left (A i j) (hx i)

/-- Columnwise monotonicity of `freCol` in the fuzzy matrix `A`. -/
theorem freCol_mono_matrix (S : SNorm) (T : TNorm) {n m : ℕ} (x : Fin n → unitInterval)
    {A₁ A₂ : Matrix (Fin n) (Fin m) unitInterval} {j : Fin m}
    (hA : ∀ i, A₁ i j ≤ A₂ i j) :
    freCol S T x A₁ j ≤ freCol S T x A₂ j :=
  snormFold_mono S Finset.univ fun i _ ↦ T.mono_right (x i) (hA i)

/-- Monotonicity of `freMaxCol` in the triangular norm `T`: if `T₁ ≤ T₂`, then
`freMaxCol T₁ x A j ≤ freMaxCol T₂ x A j`. -/
theorem freMaxCol_mono_tnorm {T₁ T₂ : TNorm} (hT : T₁ ≤ T₂) {n m : ℕ}
    (x : Fin n → unitInterval) (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    freMaxCol T₁ x A j ≤ freMaxCol T₂ x A j :=
  Finset.sup_mono_fun fun i _ ↦ hT (x i) (A i j)

/-- Monotonicity of `freMaxCol` in the input vector `x`. -/
theorem freMaxCol_mono_vec (T : TNorm) {n m : ℕ} {x₁ x₂ : Fin n → unitInterval}
    (hx : x₁ ≤ x₂) (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    freMaxCol T x₁ A j ≤ freMaxCol T x₂ A j :=
  Finset.sup_mono_fun fun i _ ↦ T.mono_left (A i j) (hx i)

/-- Columnwise monotonicity of `freMaxCol` in the fuzzy matrix `A`. -/
theorem freMaxCol_mono_matrix (T : TNorm) {n m : ℕ} (x : Fin n → unitInterval)
    {A₁ A₂ : Matrix (Fin n) (Fin m) unitInterval} {j : Fin m}
    (hA : ∀ i, A₁ i j ≤ A₂ i j) :
    freMaxCol T x A₁ j ≤ freMaxCol T x A₂ j :=
  Finset.sup_mono_fun fun i _ ↦ T.mono_right (x i) (hA i)

/-- Every `max`-`T` composition is bounded above by the `max`-`min` (Gödel) composition. -/
theorem freMaxCol_le_freMaxCol_godel (T : TNorm) {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    freMaxCol T x A j ≤ freMaxCol TNorm.godel x A j :=
  freMaxCol_mono_tnorm T.le_godel x A j

/-- Every `max`-`T` composition is bounded above by the `(S, T)` composition for any `S : SNorm`. -/
theorem freMaxCol_le_freCol (S : SNorm) (T : TNorm) {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    freMaxCol T x A j ≤ freCol S T x A j :=
  sup_le_snormFold S Finset.univ (fun i ↦ T (x i) (A i j))

/-- Every `(S, T)` composition is bounded above by the drastic-Gödel `(S_D, min)` composition. -/
theorem freCol_le_freCol_drastic_godel (S : SNorm) (T : TNorm) {n m : ℕ}
    (x : Fin n → unitInterval) (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    freCol S T x A j ≤ freCol SNorm.drastic TNorm.godel x A j :=
  (freCol_mono_snorm S.le_drastic T x A j).trans
    (freCol_mono_tnorm SNorm.drastic T.le_godel x A j)

end DirectProblem

section SimilarityDifference

/-- The Łukasiewicz bi-residuum `1 - |u - v|` equals `1` if and only if `u = v`. -/
theorem lukasiewiczBiResid_eq_one_iff {u v : unitInterval} :
    lukasiewiczBiResid u v = 1 ↔ u = v := by
  rw [Subtype.ext_iff, coe_lukasiewiczBiResid, Set.Icc.coe_one, sub_eq_self, abs_eq_zero,
    sub_eq_zero, Subtype.coe_inj]

/-- The Łukasiewicz bi-residuum `1 - |u - v|` equals `0` if and only if `{u, v} = {0, 1}`. -/
theorem lukasiewiczBiResid_eq_zero_iff {u v : unitInterval} :
    lukasiewiczBiResid u v = 0 ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hval : |(u : ℝ) - (v : ℝ)| = 1 := by
      have hc := congrArg Subtype.val h
      rw [coe_lukasiewiczBiResid, Set.Icc.coe_zero] at hc
      linarith
    rcases le_total (u : ℝ) (v : ℝ) with huv | hvu
    · rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub] at hval
      left
      exact ⟨Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith [u.2.1, v.2.2]),
        Subtype.ext (by simp only [Set.Icc.coe_one]; linarith [u.2.1, v.2.2])⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hvu)] at hval
      right
      exact ⟨Subtype.ext (by simp only [Set.Icc.coe_one]; linarith [u.2.2, v.2.1]),
        Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith [u.2.2, v.2.1])⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact lukasiewiczBiResid_zero_one
    · exact lukasiewiczBiResid_one_zero

private lemma coe_min_eq (u v : unitInterval) :
    ((min u v : unitInterval) : ℝ) = min (u : ℝ) (v : ℝ) := by
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv, min_eq_left (Subtype.coe_le_coe.mpr huv)]
  · rw [min_eq_right hvu, min_eq_right (Subtype.coe_le_coe.mpr hvu)]

private lemma coe_max_eq (u v : unitInterval) :
    ((max u v : unitInterval) : ℝ) = max (u : ℝ) (v : ℝ) := by
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv, max_eq_right (Subtype.coe_le_coe.mpr huv)]
  · rw [max_eq_left hvu, max_eq_left (Subtype.coe_le_coe.mpr hvu)]

/-- Identity $1 - |u - v| = \min(u, v) + (1 - \max(u, v))$ in $\mathbb{R}$ for $u, v \in [0, 1]$. -/
theorem coe_lukasiewiczBiResid_eq_min_add_one_sub_max (u v : unitInterval) :
    (lukasiewiczBiResid u v : ℝ) = min (u : ℝ) (v : ℝ) + (1 - max (u : ℝ) (v : ℝ)) := by
  rw [coe_lukasiewiczBiResid]
  rcases le_total (u : ℝ) (v : ℝ) with huv | hvu
  · rw [min_eq_left huv, max_eq_right huv, abs_of_nonpos (sub_nonpos.mpr huv)]
    ring
  · rw [min_eq_right hvu, max_eq_left hvu, abs_of_nonneg (sub_nonneg.mpr hvu)]
    ring

/-- Fundamental pointwise inequality $\min(u, v) \le 1 - |u - v|$ for all $u, v \in [0, 1]$. -/
theorem min_le_lukasiewiczBiResid (u v : unitInterval) :
    min u v ≤ lukasiewiczBiResid u v := by
  rw [← Subtype.coe_le_coe, coe_lukasiewiczBiResid_eq_min_add_one_sub_max,
    ← coe_min_eq, ← coe_max_eq]
  linarith [(max u v).2.2]

/-- Equality $\min(u, v) = 1 - |u - v|$ holds if and only if $\max(u, v) = 1$. -/
theorem min_eq_lukasiewiczBiResid_iff_max_eq_one {u v : unitInterval} :
    min u v = lukasiewiczBiResid u v ↔ max u v = 1 := by
  rw [Subtype.ext_iff, Subtype.ext_iff, coe_lukasiewiczBiResid_eq_min_add_one_sub_max,
    ← coe_min_eq, ← coe_max_eq, Set.Icc.coe_one]
  constructor <;> intro h <;> linarith

/-- Strict inequality $\min(u, v) < 1 - |u - v|$ holds if and only if $\max(u, v) < 1$. -/
theorem min_lt_lukasiewiczBiResid_iff_max_lt_one {u v : unitInterval} :
    min u v < lukasiewiczBiResid u v ↔ max u v < 1 := by
  rw [← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe,
    coe_lukasiewiczBiResid_eq_min_add_one_sub_max, ← coe_min_eq, ← coe_max_eq, Set.Icc.coe_one]
  constructor <;> intro h <;> linarith

/-- The `j`-th component $\max_{i=1}^n \{ 1 - |x_i - a_{ij}| \}$ of the similarity-difference
direct problem. -/
def diffMaxCol {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) : unitInterval :=
  Finset.univ.sup (fun i ↦ lukasiewiczBiResid (x i) (A i j))

/-- Function-level definitional unfolding of `diffMaxCol`. -/
lemma diffMaxCol_def {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) :
    diffMaxCol x A = fun j ↦ Finset.univ.sup (fun i ↦ lukasiewiczBiResid (x i) (A i j)) := rfl

/-- Pointwise evaluation of `diffMaxCol`. -/
@[simp, grind =]
lemma diffMaxCol_apply {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    diffMaxCol x A j = Finset.univ.sup (fun i ↦ lukasiewiczBiResid (x i) (A i j)) := rfl

/-- Solution vector $b_j = \max_{i=1}^n \{ 1 - |x_i - a_{ij}| \}$ of the similarity-difference
direct problem. -/
def diffMaxSolve {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) : Fin m → unitInterval :=
  fun j ↦ diffMaxCol x A j

/-- Function-level definitional unfolding of `diffMaxSolve`. -/
lemma diffMaxSolve_def {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) :
    diffMaxSolve x A = fun j ↦ diffMaxCol x A j := rfl

/-- Componentwise evaluation of `diffMaxSolve`. -/
@[simp, grind =]
lemma diffMaxSolve_apply {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    diffMaxSolve x A j = diffMaxCol x A j := rfl

/-- Equivalence in `unitInterval` for `n ≠ 0` between the minimum-difference and
maximum-similarity formulations:
$1 - \min_i (1 - (1 - |x_i - a_{ij}|)) = \max_i (1 - |x_i - a_{ij}|)$. -/
theorem symm_inf'_eq_diffMaxCol {n m : ℕ} [NeZero n] (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    σ (Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ σ (lukasiewiczBiResid (x i) (A i j)))) = diffMaxCol x A j := by
  refine le_antisymm ?_ ?_
  · rw [symm_le_comm, diffMaxCol_apply]
    refine Finset.le_inf' Finset.univ_nonempty _ fun i hi ↦ ?_
    rw [symm_le_symm]
    exact Finset.le_sup (f := fun k ↦ lukasiewiczBiResid (x k) (A k j)) hi
  · rw [diffMaxCol_apply]
    refine Finset.sup_le fun i hi ↦ ?_
    rw [le_symm_comm]
    exact Finset.inf'_le (fun k ↦ σ (lukasiewiczBiResid (x k) (A k j))) hi

/-- Equivalence in $\mathbb{R}$ for `n ≠ 0` between the minimum-difference and maximum-similarity
formulations: $1 - \min_{i=1}^n |x_i - a_{ij}| = \max_{i=1}^n (1 - |x_i - a_{ij}|)$. -/
theorem one_sub_inf_abs_eq_coe_diffMaxCol {n m : ℕ} [NeZero n] (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    1 - Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |(x i : ℝ) - (A i j : ℝ)|) =
      (diffMaxCol x A j : ℝ) := by
  let g : Fin n → unitInterval := fun i ↦ σ (lukasiewiczBiResid (x i) (A i j))
  have hcoe : ∀ i : Fin n, (g i : ℝ) = |(x i : ℝ) - (A i j : ℝ)| := fun i ↦ by
    simp only [g, coe_symm_eq, coe_lukasiewiczBiResid]
    ring
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |(x i : ℝ) - (A i j : ℝ)|) =
      ((Finset.univ.inf' Finset.univ_nonempty g : unitInterval) : ℝ) := by
    refine le_antisymm ?_ ?_
    · rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty g with ⟨i₀, hi₀, heq⟩
      rw [heq, hcoe i₀]
      exact Finset.inf'_le (fun i ↦ |(x i : ℝ) - (A i j : ℝ)|) hi₀
    · refine Finset.le_inf' Finset.univ_nonempty _ fun i hi ↦ ?_
      rw [← hcoe i, Subtype.coe_le_coe]
      exact Finset.inf'_le g hi
  rw [hinf, ← coe_symm_eq, symm_inf'_eq_diffMaxCol]

end SimilarityDifference

end Papers.arxiv_2207_12183
