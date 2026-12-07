module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentino Smaldore, "Bent functions and
   strongly regular graphs", arXiv:2212.11325 (v2), https://arxiv.org/abs/2212.11325v2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11325.StronglyRegular
public import Papers.arxiv_2212_11325.SymmetricDifference

/-!
# Vectorial Bent Functions and Strongly Regular Symmetric-Difference Cayley Graphs

This module formalizes Section 5 of Valentino Smaldore, *Bent functions and strongly regular
graphs* (`arXiv:2212.11325v2`), under standard Lean axioms. Building on
`Papers.arxiv_2212_11325.StronglyRegular` and `Papers.arxiv_2212_11325.SymmetricDifference`, it
develops linear and affine vectorial Boolean functions $\mathcal{A}_{n,m}$, directional
nonlinearity $nl(F)$ and vectorial Hamming nonlinearity $Nl(F)$ (with $m = 1$ scalar specialization
and the bound $nl(F) \le Nl(F)$), $(n, m)$-bent functions and their component-combination
equivalence, distinctness of component supports, and strong regularity ($\lambda = \mu$) of the
Cayley graphs $\mathrm{Cay}(\mathbb{Z}_2^n, \bigtriangleup_{i \in I} \Omega_{f_i})$ (both for
indexed and set-collection $n$-ary symmetric differences).

## Main declarations

* `Papers.arxiv_2212_11325.IsLinearVecBoolFunc`, `Papers.arxiv_2212_11325.IsAffineVecBoolFunc`,
  `Papers.arxiv_2212_11325.affineVecBoolSet`: linear and affine vectorial Boolean functions.
* `Papers.arxiv_2212_11325.vecComponentNonlinearity`,
  `Papers.arxiv_2212_11325.vecHammingNonlinearity`,
  `Papers.arxiv_2212_11325.vecComponentNonlinearity_le_vecHammingNonlinearity`: $nl(F)$,
  $Nl(F)$, $m = 1$ scalar specialization, and $nl(F) \le Nl(F)$.
* `Papers.arxiv_2212_11325.IsVectorialBent`,
  `Papers.arxiv_2212_11325.isVectorialBent_iff_forall_ne_zero_isBent`: $(n, m)$-bent functions
  and equivalence with bentness of all nonzero linear combinations of components.
* `Papers.arxiv_2212_11325.indexedSymmDiff_component_support_eq`,
  `Papers.arxiv_2212_11325.indexedSymmDiff_component_support_eq_narySymmDiff`,
  `Papers.arxiv_2212_11325.indexedSymmDiff_component_support_eq_narySymmDiff_of_map_zero`,
  `Papers.arxiv_2212_11325.addCayley_indexedSymmDiff_eq_addCayley_narySymmDiff`,
  `Papers.arxiv_2212_11325.vectorialBent_cayley_symmDiff_isSRG`,
  `Papers.arxiv_2212_11325.vectorialBent_cayley_narySymmDiff_isSRG`: symmetric-difference
  support identities and strong regularity ($\lambda = \mu$) of the associated Cayley graphs.
* `Papers.arxiv_2212_11325.vecBentFourTwo`, `Papers.arxiv_2212_11325.vecBentFourTwoShifted`,
  `Papers.arxiv_2212_11325.not_isSRGWith_vecBentFourTwoShifted_singleton_zero`: explicit
  $(4, 2)$-bent witness and loopless-Cayley counterexample when $F(0) \neq 0$.

## Source correspondence

* `main.tex` lines 193–202: $\mathcal{A}_{n,m}$, equations (1)–(2)
  for $nl(F)$ and $Nl(F)$, and $(n, m)$-bent functions (`IsVectorialBent`,
  `isVectorialBent_iff_forall_ne_zero_isBent`).
* `main.tex` lines 229–231: strong regularity of
  $\mathrm{Cay}(\mathbb{Z}_2^n, \bigtriangleup_{i \in I} \Omega_i)$
  (`vectorialBent_cayley_symmDiff_isSRG`,
  `addCayley_indexedSymmDiff_eq_addCayley_narySymmDiff`).

## Formalization Notes

In equation (1) (`main.tex` line 195), $v \in \mathbb{Z}_2^n \setminus \{0\}$ in $F \cdot v$ for
$F : \mathbb{Z}_2^n \to \mathbb{Z}_2^m$ is a minor typographical slip for
$v \in \mathbb{Z}_2^m \setminus \{0\}$. In `main.tex` lines 229–231, loopless simple-graph strong
regularity requires $0 \notin \bigtriangleup_{i \in I} \Omega_i$ for odd $|I|$, ensured by
$F(0) = 0$; `not_isSRGWith_vecBentFourTwoShifted_singleton_zero` gives an explicit $(4, 2)$-bent
counterexample when $F(0) \neq 0$.
-/

public section

namespace Papers.arxiv_2212_11325

section VectorialNonlinearities

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma zmod2_ne_zero_iff {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp

private lemma add_self_zmod2_vec {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i; exact CharTwo.add_self_eq_zero (x i)

private lemma neg_zmod2_vec {n : ℕ} (x : Fin n → ZMod 2) : -x = x := by
  ext i; exact CharTwo.neg_eq (x i)

/-- A vectorial Boolean function $L : \mathbb{Z}_2^n \to \mathbb{Z}_2^m$ is *linear* if
$L(x + y) = L(x) + L(y)$ for all $x, y \in \mathbb{Z}_2^n$. -/
def IsLinearVecBoolFunc {n m : ℕ} (L : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : Prop :=
  ∀ x y : Fin n → ZMod 2, L (x + y) = L x + L y

/-- Definitional expansion of `IsLinearVecBoolFunc`. -/
lemma isLinearVecBoolFunc_def {n m : ℕ} (L : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    IsLinearVecBoolFunc L = ∀ x y : Fin n → ZMod 2, L (x + y) = L x + L y := by rfl

/-- Unfolding equivalence for `IsLinearVecBoolFunc`. -/
@[simp, grind =]
lemma isLinearVecBoolFunc_iff {n m : ℕ} {L : (Fin n → ZMod 2) → (Fin m → ZMod 2)} :
    IsLinearVecBoolFunc L ↔ ∀ x y : Fin n → ZMod 2, L (x + y) = L x + L y := by rfl

/-- Coordinatewise characterization of linear vectorial Boolean functions. -/
theorem isLinearVecBoolFunc_iff_forall_coord {n m : ℕ}
    (L : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    IsLinearVecBoolFunc L ↔ ∀ i : Fin m, IsLinearBoolFunc (fun x ↦ L x i) := by
  simp only [isLinearVecBoolFunc_iff, isLinearBoolFunc_iff]
  exact ⟨fun h i x y ↦ congrFun (h x y) i, fun h x y ↦ funext fun i ↦ h i x y⟩

/-- A vectorial Boolean function $\Phi : \mathbb{Z}_2^n \to \mathbb{Z}_2^m$ is *affine* if it is
the sum of a linear vectorial Boolean function and a constant vector in $\mathbb{Z}_2^m$. -/
def IsAffineVecBoolFunc {n m : ℕ} (Φ : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : Prop :=
  ∃ L, IsLinearVecBoolFunc L ∧ ∃ c : Fin m → ZMod 2, ∀ x, Φ x = L x + c

/-- Definitional expansion of `IsAffineVecBoolFunc`. -/
lemma isAffineVecBoolFunc_def {n m : ℕ} (Φ : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    IsAffineVecBoolFunc Φ =
      (∃ L, IsLinearVecBoolFunc L ∧ ∃ c : Fin m → ZMod 2, ∀ x, Φ x = L x + c) := by rfl

/-- Unfolding equivalence for `IsAffineVecBoolFunc`. -/
@[simp, grind =]
lemma isAffineVecBoolFunc_iff {n m : ℕ} {Φ : (Fin n → ZMod 2) → (Fin m → ZMod 2)} :
    IsAffineVecBoolFunc Φ ↔
      ∃ L, IsLinearVecBoolFunc L ∧ ∃ c : Fin m → ZMod 2, ∀ x, Φ x = L x + c := by rfl

/-- The set $\mathcal{A}_{n, m}$ of affine vectorial Boolean functions
$\mathbb{Z}_2^n \to \mathbb{Z}_2^m$. -/
def affineVecBoolSet (n m : ℕ) : Set ((Fin n → ZMod 2) → (Fin m → ZMod 2)) :=
  {Φ | IsAffineVecBoolFunc Φ}

/-- Definitional expansion of `affineVecBoolSet`. -/
lemma affineVecBoolSet_def (n m : ℕ) : affineVecBoolSet n m = {Φ | IsAffineVecBoolFunc Φ} := by rfl

/-- Membership in `affineVecBoolSet n m` unfolds to `IsAffineVecBoolFunc`. -/
@[simp, grind =]
lemma mem_affineVecBoolSet_iff {n m : ℕ} {Φ : (Fin n → ZMod 2) → (Fin m → ZMod 2)} :
    Φ ∈ affineVecBoolSet n m ↔ IsAffineVecBoolFunc Φ := by rfl

/-- Constant vectorial Boolean functions are affine. -/
theorem isAffineVecBoolFunc_const {n m : ℕ} (c : Fin m → ZMod 2) :
    IsAffineVecBoolFunc (fun _ : Fin n → ZMod 2 ↦ c) :=
  ⟨0, fun _ _ ↦ by simp, c, fun _ ↦ by simp⟩

/-- The zero vectorial Boolean function belongs to $\mathcal{A}_{n, m}$. -/
theorem zero_mem_affineVecBoolSet (n m : ℕ) :
    (0 : (Fin n → ZMod 2) → (Fin m → ZMod 2)) ∈ affineVecBoolSet n m :=
  isAffineVecBoolFunc_const 0

/-- The set $\mathcal{A}_{n, m}$ of affine vectorial Boolean functions is nonempty. -/
theorem affineVecBoolSet_nonempty (n m : ℕ) : (affineVecBoolSet n m).Nonempty :=
  ⟨0, zero_mem_affineVecBoolSet n m⟩

/-- Coordinatewise characterization of affine vectorial Boolean functions. -/
theorem isAffineVecBoolFunc_iff_forall_coord {n m : ℕ}
    (Φ : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    IsAffineVecBoolFunc Φ ↔ ∀ i : Fin m, IsAffineBoolFunc (fun x ↦ Φ x i) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨L, hL, c, hΦ⟩ i
    exact isAffineBoolFunc_iff.mpr
      ⟨fun x ↦ L x i, (isLinearVecBoolFunc_iff_forall_coord L).mp hL i, c i,
        fun x ↦ congrFun (hΦ x) i⟩
  · simp only [isAffineBoolFunc_iff] at h
    choose l hl c hc using h
    exact ⟨fun x i ↦ l i x, (isLinearVecBoolFunc_iff_forall_coord _).mpr hl, c,
      fun x ↦ funext fun i ↦ hc i x⟩

/-- For $m = 1$, vectorial affine Boolean functions coincide with scalar affine Boolean
functions. -/
theorem isAffineVecBoolFunc_fin_one_iff {n : ℕ}
    (Φ : (Fin n → ZMod 2) → (Fin 1 → ZMod 2)) :
    IsAffineVecBoolFunc Φ ↔ IsAffineBoolFunc (fun x ↦ Φ x 0) := by
  rw [isAffineVecBoolFunc_iff_forall_coord]
  exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩

/-- Directional (component) nonlinearity
$nl(F) = \min_{v \in \mathbb{Z}_2^m \setminus \{0\}} Nl(F \cdot v)$ of a vectorial Boolean
function $F : \mathbb{Z}_2^n \to \mathbb{Z}_2^m$. -/
noncomputable def vecComponentNonlinearity {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : ℕ :=
  sInf {nonlinearity (fun x ↦ dotProduct (F x) v) | (v : Fin m → ZMod 2) (_ : v ≠ 0)}

/-- Definitional expansion of `vecComponentNonlinearity`. -/
lemma vecComponentNonlinearity_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    vecComponentNonlinearity F =
      sInf {nonlinearity (fun x ↦ dotProduct (F x) v) | (v : Fin m → ZMod 2) (_ : v ≠ 0)} := by rfl

/-- Symmetry of the inner product in `vecComponentNonlinearity`: $F(x) \cdot v = v \cdot F(x)$. -/
theorem vecComponentNonlinearity_eq_sInf_dotProduct_left {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    vecComponentNonlinearity F =
      sInf {nonlinearity (fun x ↦ dotProduct v (F x)) | (v : Fin m → ZMod 2) (_ : v ≠ 0)} := by
  rw [vecComponentNonlinearity_def]; congr 1; ext k; simp only [Set.mem_ofPred, dotProduct_comm]

private lemma nonempty_ne_zero_vec {m : ℕ} (hm : 1 ≤ m) : ∃ v : Fin m → ZMod 2, v ≠ 0 := by
  refine ⟨Pi.single ⟨0, hm⟩ 1, fun h ↦ ?_⟩; have h0 := congrFun h ⟨0, hm⟩; simp at h0

/-- Every nonzero direction $v \in \mathbb{Z}_2^m \setminus \{0\}$ has component nonlinearity at
least $nl(F)$. -/
theorem vecComponentNonlinearity_le {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    {v : Fin m → ZMod 2} (hv : v ≠ 0) :
    vecComponentNonlinearity F ≤ nonlinearity (fun x ↦ dotProduct (F x) v) :=
  Nat.sInf_le ⟨v, hv, rfl⟩

/-- When $1 \le m$, there exists a nonzero direction $v \in \mathbb{Z}_2^m \setminus \{0\}$
attaining $nl(F)$. -/
theorem exists_ne_zero_nonlinearity_eq_vecComponentNonlinearity {n m : ℕ} (hm : 1 ≤ m)
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    ∃ v : Fin m → ZMod 2,
      v ≠ 0 ∧ nonlinearity (fun x ↦ dotProduct (F x) v) = vecComponentNonlinearity F := by
  obtain ⟨v₀, hv₀⟩ := nonempty_ne_zero_vec hm
  obtain ⟨v, hv, heq⟩ := Nat.sInf_mem (s := {nonlinearity (fun x ↦ dotProduct (F x) v) |
    (v : Fin m → ZMod 2) (_ : v ≠ 0)}) ⟨_, v₀, hv₀, rfl⟩
  exact ⟨v, hv, heq⟩

/-- Greatest-lower-bound characterization of `vecComponentNonlinearity` when $1 \le m$. -/
theorem le_vecComponentNonlinearity_iff {n m : ℕ} (hm : 1 ≤ m)
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} {k : ℕ} :
    k ≤ vecComponentNonlinearity F ↔
      ∀ v : Fin m → ZMod 2, v ≠ 0 → k ≤ nonlinearity (fun x ↦ dotProduct (F x) v) := by
  refine ⟨fun hk v hv ↦ hk.trans (vecComponentNonlinearity_le F hv), fun h ↦ ?_⟩
  obtain ⟨v, hv, hveq⟩ := exists_ne_zero_nonlinearity_eq_vecComponentNonlinearity hm F
  exact hveq ▸ h v hv

/-- For $m = 1$, directional nonlinearity $nl(F)$ coincides with the scalar nonlinearity of the
single coordinate $x \mapsto F(x)_0$. -/
theorem vecComponentNonlinearity_fin_one_eq {n : ℕ} (F : (Fin n → ZMod 2) → (Fin 1 → ZMod 2)) :
    vecComponentNonlinearity F = nonlinearity (fun x ↦ F x 0) := by
  apply le_antisymm
  · have hv : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ≠ 0 := fun h ↦ by simpa using congrFun h 0
    have hdot : (fun x ↦ dotProduct (F x) (fun _ : Fin 1 ↦ (1 : ZMod 2))) = fun x ↦ F x 0 := by
      ext x; simp [dotProduct]
    simpa [hdot] using vecComponentNonlinearity_le F hv
  · rw [le_vecComponentNonlinearity_iff (by decide : 1 ≤ 1)]; intro v hv
    have hv0 : v 0 = 1 := zmod2_ne_zero_iff.mp fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
    have hdot : (fun x ↦ dotProduct (F x) v) = fun x ↦ F x 0 := by ext x; simp [dotProduct, hv0]
    rw [hdot]

/-- Direct Hamming nonlinearity
$Nl(F) = \min_{\Phi \in \mathcal{A}_{n, m}} |\{x \in \mathbb{Z}_2^n \mid F(x) \neq \Phi(x)\}|$
of a vectorial Boolean function $F : \mathbb{Z}_2^n \to \mathbb{Z}_2^m$. -/
noncomputable def vecHammingNonlinearity {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : ℕ :=
  sInf (hammingDist F '' affineVecBoolSet n m)

/-- Definitional expansion of `vecHammingNonlinearity`. -/
lemma vecHammingNonlinearity_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    vecHammingNonlinearity F = sInf (hammingDist F '' affineVecBoolSet n m) := by rfl

/-- Every affine vectorial Boolean function $\Phi \in \mathcal{A}_{n, m}$ has Hamming distance at
least $Nl(F)$ from $F$. -/
theorem vecHammingNonlinearity_le_hammingDist {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) {Φ : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hΦ : Φ ∈ affineVecBoolSet n m) : vecHammingNonlinearity F ≤ hammingDist F Φ :=
  Nat.sInf_le ⟨Φ, hΦ, rfl⟩

/-- There exists an affine vectorial Boolean function $\Phi \in \mathcal{A}_{n, m}$ attaining
$Nl(F)$. -/
theorem exists_affine_hammingDist_eq_vecHammingNonlinearity {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    ∃ Φ ∈ affineVecBoolSet n m, hammingDist F Φ = vecHammingNonlinearity F :=
  (Set.mem_image _ _ _).mp (Nat.sInf_mem ((affineVecBoolSet_nonempty n m).image _))

/-- Greatest-lower-bound characterization of `vecHammingNonlinearity`. -/
theorem le_vecHammingNonlinearity_iff {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} {k : ℕ} :
    k ≤ vecHammingNonlinearity F ↔ ∀ Φ ∈ affineVecBoolSet n m, k ≤ hammingDist F Φ := by
  refine ⟨fun hk Φ hΦ ↦ hk.trans (vecHammingNonlinearity_le_hammingDist F hΦ), fun h ↦ ?_⟩
  obtain ⟨Φ, hΦ, hΦeq⟩ := exists_affine_hammingDist_eq_vecHammingNonlinearity F
  exact hΦeq ▸ h Φ hΦ

/-- For $m = 1$, vectorial Hamming nonlinearity $Nl(F)$ coincides with the scalar nonlinearity of
$x \mapsto F(x)_0$. -/
theorem vecHammingNonlinearity_fin_one_eq {n : ℕ} (F : (Fin n → ZMod 2) → (Fin 1 → ZMod 2)) :
    vecHammingNonlinearity F = nonlinearity (fun x ↦ F x 0) := by
  have hdist : ∀ Φ : (Fin n → ZMod 2) → (Fin 1 → ZMod 2),
      hammingDist F Φ = hammingDist (fun x ↦ F x 0) (fun x ↦ Φ x 0) := fun Φ ↦ by
    simp only [hammingDist]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, funext_iff, Fin.forall_fin_one]
  apply le_antisymm
  · rw [le_nonlinearity_iff]; intro φ hφ
    let Φ : (Fin n → ZMod 2) → (Fin 1 → ZMod 2) := fun x _ ↦ φ x
    have hΦ : Φ ∈ affineVecBoolSet n 1 := mem_affineVecBoolSet_iff.mpr
      ((isAffineVecBoolFunc_fin_one_iff Φ).mpr (mem_affineBoolSet_iff.mp hφ))
    simpa [Φ, hdist Φ] using vecHammingNonlinearity_le_hammingDist F hΦ
  · rw [le_vecHammingNonlinearity_iff]; intro Φ hΦ; rw [hdist Φ]
    exact nonlinearity_le_hammingDist _ (mem_affineBoolSet_iff.mpr
      ((isAffineVecBoolFunc_fin_one_iff Φ).mp (mem_affineVecBoolSet_iff.mp hΦ)))

/-- When $1 \le m$, directional nonlinearity never exceeds vectorial Hamming nonlinearity:
$nl(F) \le Nl(F)$. -/
theorem vecComponentNonlinearity_le_vecHammingNonlinearity {n m : ℕ} (hm : 1 ≤ m)
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    vecComponentNonlinearity F ≤ vecHammingNonlinearity F := by
  obtain ⟨v, hv⟩ := nonempty_ne_zero_vec hm
  rw [le_vecHammingNonlinearity_iff]; intro Φ hΦ
  obtain ⟨L, hL, c, hc⟩ := mem_affineVecBoolSet_iff.mp hΦ
  let φ : (Fin n → ZMod 2) → ZMod 2 := fun x ↦ dotProduct (Φ x) v
  have hφ : φ ∈ affineBoolSet n := by
    rw [mem_affineBoolSet_iff, isAffineBoolFunc_iff]
    refine ⟨fun x ↦ dotProduct (L x) v, isLinearBoolFunc_iff.mpr fun x y ↦ ?_,
      dotProduct c v, fun x ↦ by simp only [φ, hc x, add_dotProduct]⟩
    rw [hL x y, add_dotProduct]
  have hdist : hammingDist (fun x ↦ dotProduct (F x) v) φ ≤ hammingDist F Φ := by
    apply Finset.card_le_card; intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact fun hFx ↦ hx (by simp [φ, hFx])
  exact (vecComponentNonlinearity_le F hv).trans ((nonlinearity_le_hammingDist _ hφ).trans hdist)

end VectorialNonlinearities

section VectorialBent

/-- A vectorial Boolean function $F : \mathbb{Z}_2^n \to \mathbb{Z}_2^m$ (with $1 \le m$) is
*vectorial bent*, or *$(n, m)$-bent*, if $nl(F) = \frac{2^n - 2^{n/2}}{2}$. -/
def IsVectorialBent {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : Prop :=
  1 ≤ m ∧ (vecComponentNonlinearity F : ℝ) = ((2 : ℝ) ^ n - (2 : ℝ) ^ ((n : ℝ) / 2)) / 2

/-- Definitional expansion of `IsVectorialBent`. -/
lemma isVectorialBent_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    IsVectorialBent F = (1 ≤ m ∧
      (vecComponentNonlinearity F : ℝ) = ((2 : ℝ) ^ n - (2 : ℝ) ^ ((n : ℝ) / 2)) / 2) := by rfl

/-- Unfolding equivalence for `IsVectorialBent`. -/
@[simp, grind =]
lemma isVectorialBent_iff {n m : ℕ} {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} :
    IsVectorialBent F ↔ 1 ≤ m ∧
      (vecComponentNonlinearity F : ℝ) = ((2 : ℝ) ^ n - (2 : ℝ) ^ ((n : ℝ) / 2)) / 2 := by rfl

/-- For $1 \le m$, a vectorial Boolean function $F : \mathbb{Z}_2^n \to \mathbb{Z}_2^m$ is
$(n, m)$-bent if and only if every nonzero linear combination $x \mapsto F(x) \cdot v$ of its
components is a bent Boolean function. -/
theorem isVectorialBent_iff_forall_ne_zero_isBent {n m : ℕ} (hm : 1 ≤ m)
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    IsVectorialBent F ↔ ∀ v : Fin m → ZMod 2, v ≠ 0 → IsBent (fun x ↦ dotProduct (F x) v) := by
  rw [isVectorialBent_iff]; refine ⟨?_, fun hall ↦ ?_⟩
  · rintro ⟨_, hnl⟩ v hv; rw [isBent_iff]
    apply le_antisymm (nonlinearity_le_bent_bound (fun x ↦ dotProduct (F x) v))
    rw [← hnl]; exact_mod_cast vecComponentNonlinearity_le F hv
  · obtain ⟨v, hv, hveq⟩ := exists_ne_zero_nonlinearity_eq_vecComponentNonlinearity hm F
    exact ⟨hm, hveq ▸ isBent_iff.mp (hall v hv)⟩

/-- Every nonzero linear combination $x \mapsto F(x) \cdot v$ of the components of a vectorial
bent function is bent. -/
theorem IsVectorialBent.isBent_dotProduct {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : IsVectorialBent F)
    {v : Fin m → ZMod 2} (hv : v ≠ 0) : IsBent (fun x ↦ dotProduct (F x) v) :=
  (isVectorialBent_iff_forall_ne_zero_isBent hF.1 F).mp hF v hv

/-- Symmetric inner-product variant of `IsVectorialBent.isBent_dotProduct`:
$x \mapsto v \cdot F(x)$ is bent for every $v \neq 0$. -/
theorem IsVectorialBent.isBent_dotProduct_left {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : IsVectorialBent F)
    {v : Fin m → ZMod 2} (hv : v ≠ 0) : IsBent (fun x ↦ dotProduct v (F x)) := by
  simpa [dotProduct_comm] using hF.isBent_dotProduct hv

/-- For $m = 1$, vectorial $(n, 1)$-bentness coincides with scalar bentness of
$x \mapsto F(x)_0$. -/
theorem isVectorialBent_fin_one_iff {n : ℕ} (F : (Fin n → ZMod 2) → (Fin 1 → ZMod 2)) :
    IsVectorialBent F ↔ IsBent (fun x ↦ F x 0) := by
  rw [isVectorialBent_iff, vecComponentNonlinearity_fin_one_eq, isBent_iff]; simp

/-- Every vectorial bent function on $\mathbb{Z}_2^n$ requires $n$ to be even. -/
theorem IsVectorialBent.even {n m : ℕ} {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hF : IsVectorialBent F) : Even n := by
  obtain ⟨v, hv⟩ := nonempty_ne_zero_vec hF.1
  exact (hF.isBent_dotProduct hv).even

/-- For $2 \le n$, the component supports $\Omega_{f_i}$ of a vectorial bent function
$F = (f_1, \ldots, f_m)$ are pairwise distinct. -/
theorem IsVectorialBent.injective_component_support {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : IsVectorialBent F) (hn : 2 ≤ n) :
    Function.Injective (fun i : Fin m ↦ boolSupport (fun x ↦ F x i)) := by
  intro i j hsup
  dsimp only at hsup
  by_contra hij
  have hfeq : ∀ x : Fin n → ZMod 2, F x i = F x j := fun x ↦ by
    have hmem : x ∈ boolSupport (fun y ↦ F y i) ↔ x ∈ boolSupport (fun y ↦ F y j) := by rw [hsup]
    rw [mem_boolSupport_iff, mem_boolSupport_iff] at hmem
    rcases zmod2_eq_zero_or_one (F x i) with hi0 | hi1 <;>
      rcases zmod2_eq_zero_or_one (F x j) with hj0 | hj1 <;> simp_all
  let v : Fin m → ZMod 2 := Pi.single i 1 + Pi.single j 1
  have hv : v ≠ 0 := fun hv0 ↦ by
    have hvi := congrFun hv0 i; simp [v, Pi.single_eq_of_ne hij] at hvi
  have hdot : (fun x ↦ dotProduct (F x) v) = 0 := by
    ext x; simp [v, dotProduct_add, hfeq x, CharTwo.add_self_eq_zero]
  have hbent0 : IsBent (0 : (Fin n → ZMod 2) → ZMod 2) := hdot ▸ hF.isBent_dotProduct hv
  have hnl0 : nonlinearity (0 : (Fin n → ZMod 2) → ZMod 2) = 0 := by
    apply Nat.eq_zero_of_le_zero
    have h0mem : (0 : (Fin n → ZMod 2) → ZMod 2) ∈ affineBoolSet n :=
      mem_affineBoolSet_iff.mpr (isAffineBoolFunc_const 0)
    have hle := nonlinearity_le_hammingDist (0 : (Fin n → ZMod 2) → ZMod 2) h0mem
    rwa [hammingDist_self] at hle
  have hreal := isBent_iff.mp hbent0
  rw [hnl0, Nat.cast_zero] at hreal
  have hn_lt : (n : ℝ) / 2 < (n : ℝ) := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow_lt : (2 : ℝ) ^ ((n : ℝ) / 2) < (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast (2 : ℝ) n]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hn_lt
  linarith

/-- For $2 \le n$, the set-coerced component supports of a vectorial bent function are pairwise
distinct. -/
theorem IsVectorialBent.injective_coe_component_support {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : IsVectorialBent F) (hn : 2 ≤ n) :
    Function.Injective
      (fun i : Fin m ↦ (boolSupport (fun x ↦ F x i) : Set (Fin n → ZMod 2))) :=
  Finset.coe_injective.comp (hF.injective_component_support hn)

end VectorialBent

section CayleySymmDiffSRG

private lemma natCast_zmod2_eq_one_iff_odd (c : ℕ) : (c : ZMod 2) = 1 ↔ Odd c := by
  rcases Nat.even_or_odd c with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h0 : ((k + k : ℕ) : ZMod 2) = 0 := by push_cast; exact CharTwo.add_self_eq_zero _
    rw [h0]; exact ⟨fun h ↦ absurd h zero_ne_one, fun ⟨m, hm⟩ ↦ by omega⟩
  · have h1 : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
      push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
    rw [h1]; exact ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ rfl⟩

/-- The indexed symmetric difference $\bigtriangleup_{i \in I} \Omega_{f_i}$ of the component
supports of $F : \mathbb{Z}_2^n \to \mathbb{Z}_2^m$ equals the support of the component sum
$x \mapsto \sum_{i \in I} f_i(x)$. -/
theorem indexedSymmDiff_component_support_eq {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (I : Finset (Fin m)) :
    indexedSymmDiff I (fun i ↦ (boolSupport (fun x ↦ F x i) : Set (Fin n → ZMod 2))) =
      (boolSupport (fun x ↦ ∑ i ∈ I, F x i) : Set (Fin n → ZMod 2)) := by
  ext x; rw [mem_indexedSymmDiff_iff_odd, mem_coe_boolSupport_iff]
  have hboole : ∀ c : ZMod 2, c = if c = 1 then (1 : ZMod 2) else 0 := by decide
  have hsum : ∑ i ∈ I, F x i = ((I.filter fun i ↦ F x i = 1).card : ZMod 2) := by
    conv_lhs => arg 2; ext i; rw [hboole (F x i)]
    simp [Finset.sum_boole]
  have hfilt : (I.filter fun i ↦ x ∈ (boolSupport (fun y ↦ F y i) : Set (Fin n → ZMod 2))) =
      I.filter fun i ↦ F x i = 1 := by ext i; simp
  rw [hsum, hfilt, natCast_zmod2_eq_one_iff_odd]

/-- For an $(n, m)$-bent function $F$ with $2 \le n$, injectivity of $i \mapsto \Omega_{f_i}$
identifies the indexed symmetric difference $\bigtriangleup_{i \in I} \Omega_{f_i}$ with the
set-collection $n$-ary symmetric difference $\bigtriangleup \{\Omega_{f_i} \mid i \in I\}$. -/
theorem indexedSymmDiff_component_support_eq_narySymmDiff {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : IsVectorialBent F) (hn : 2 ≤ n)
    (I : Finset (Fin m)) :
    indexedSymmDiff I (fun i ↦ (boolSupport (fun x ↦ F x i) : Set (Fin n → ZMod 2))) =
      narySymmDiff ((fun i ↦ (boolSupport (fun x ↦ F x i) : Set (Fin n → ZMod 2))) ''
        (I : Set (Fin m))) :=
  indexedSymmDiff_eq_narySymmDiff_image ((hF.injective_coe_component_support hn).injOn)

/-- For an $(n, m)$-bent function $F$ with $F(0) = 0$ (across all dimensions $n$, including
$n = 0$), the indexed symmetric difference $\bigtriangleup_{i \in I} \Omega_{f_i}$ coincides with
the set-collection $n$-ary symmetric difference $\bigtriangleup \{\Omega_{f_i} \mid i \in I\}$. -/
theorem indexedSymmDiff_component_support_eq_narySymmDiff_of_map_zero {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : IsVectorialBent F) (hf0 : F 0 = 0)
    (I : Finset (Fin m)) :
    indexedSymmDiff I (fun i ↦ (boolSupport (fun x ↦ F x i) : Set (Fin n → ZMod 2))) =
      narySymmDiff ((fun i ↦ (boolSupport (fun x ↦ F x i) : Set (Fin n → ZMod 2))) ''
        (I : Set (Fin m))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hsup_empty : ∀ i : Fin m,
        (boolSupport (fun x : Fin 0 → ZMod 2 ↦ F x i) : Set (Fin 0 → ZMod 2)) = ∅ := fun i ↦ by
      ext x
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0, mem_coe_boolSupport_iff, hf0]
      simp
    simp_rw [hsup_empty]
    have hlhs : indexedSymmDiff I (fun _ : Fin m ↦ (∅ : Set (Fin 0 → ZMod 2))) = ∅ := by
      ext x
      rw [mem_indexedSymmDiff_iff_odd]
      simp
    rw [hlhs]
    ext x
    rw [mem_narySymmDiff_iff_odd]
    have hset : {A ∈ (fun _ : Fin m ↦ (∅ : Set (Fin 0 → ZMod 2))) '' (I : Set (Fin m)) |
        x ∈ A} = ∅ := by
      ext A; simp only [Set.mem_ofPred, Set.mem_image, Finset.mem_coe, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro ⟨_, _, rfl⟩ hx; exact hx
    rw [hset]; simp
  · have hn2 : 2 ≤ n := by obtain ⟨k, rfl⟩ := hF.even; omega
    exact indexedSymmDiff_component_support_eq_narySymmDiff hF hn2 I

/-- Equality of Boolean Cayley graphs defined by the indexed symmetric difference and the
set-collection $n$-ary symmetric difference of component supports for an $(n, m)$-bent function
with $F(0) = 0$. -/
theorem addCayley_indexedSymmDiff_eq_addCayley_narySymmDiff {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : IsVectorialBent F) (hf0 : F 0 = 0)
    (I : Finset (Fin m)) :
    SimpleGraph.addCayley
        (indexedSymmDiff I (fun i ↦ (boolSupport (fun x ↦ F x i) : Set (Fin n → ZMod 2)))) =
      SimpleGraph.addCayley
        (narySymmDiff ((fun i ↦ (boolSupport (fun x ↦ F x i) : Set (Fin n → ZMod 2))) ''
          (I : Set (Fin m)))) := by
  rw [indexedSymmDiff_component_support_eq_narySymmDiff_of_map_zero hF hf0 I]

/-- For every nonempty index set $I \subseteq \{1, \ldots, m\}$, the sum $\sum_{i \in I} f_i$ of
components of a vectorial bent function $F = (f_1, \ldots, f_m)$ is a bent Boolean function. -/
theorem IsVectorialBent.isBent_sum_components {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : IsVectorialBent F)
    {I : Finset (Fin m)} (hI : I.Nonempty) :
    IsBent (fun x ↦ ∑ i ∈ I, F x i) := by
  obtain ⟨i₀, hi₀⟩ := hI
  let v : Fin m → ZMod 2 := fun i ↦ if i ∈ I then 1 else 0
  have hv : v ≠ 0 := fun hv0 ↦ by have h0 := congrFun hv0 i₀; simp [v, hi₀] at h0
  have hdot : (fun x ↦ ∑ i ∈ I, F x i) = fun x ↦ dotProduct (F x) v := by
    ext x; simp [v, dotProduct]
  exact hdot ▸ hF.isBent_dotProduct hv

private lemma zmodAutoCorr_fin_eq {n : ℕ} (g : (Fin n → ZMod 2) → ZMod 2)
    (u : Fin n → ZMod 2) :
    BooleanFunction.zmodAutoCorr g u =
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod 2, BooleanFunction.zmod2Sign (g x + g (x + u)) := by
  rw [BooleanFunction.zmodAutoCorr_apply,
    @BooleanFunction.autoCorrG_apply (Fin n → ZMod 2) _ BooleanFunction.instFintypeZModCube]
  have hcard : @Fintype.card (Fin n → ZMod 2) BooleanFunction.instFintypeZModCube = 2 ^ n := by
    rw [@Fintype.card_congr _ _ BooleanFunction.instFintypeZModCube Pi.instFintype (Equiv.refl _)]
    simp [Fintype.card_fin]
  have huniv : @Finset.univ (Fin n → ZMod 2) BooleanFunction.instFintypeZModCube = Finset.univ :=
    by ext x; simp
  rw [hcard, huniv]; norm_cast

private lemma isSRGWith_congr {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hG : G₁ = G₂) {v k ℓ μ : ℕ}
    (h : G₁.IsSRGWith v k ℓ μ) : G₂.IsSRGWith v k ℓ μ := by
  subst hG; convert h

/-- For an $(n, m)$-bent function $F = (f_1, \ldots, f_m)$ with $F(0) = 0$, the Cayley graph
$\mathrm{Cay}(\mathbb{Z}_2^n, \bigtriangleup_{i \in I} \Omega_{f_i})$ is strongly regular with
$\lambda = \mu$ for every index subset $I \subseteq \{1, \ldots, m\}$. -/
theorem vectorialBent_cayley_symmDiff_isSRG {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hf : IsVectorialBent F) (hf0 : F 0 = 0)
    (I : Finset (Fin m)) :
    ∃ k c : ℕ,
      (SimpleGraph.addCayley
        (indexedSymmDiff I
          (fun i ↦ (boolSupport (fun x ↦ F x i) : Set (Fin n → ZMod 2))))).IsSRGWith
        (2 ^ n) k c c := by
  by_cases hI : I.Nonempty
  · have hg0 : (∑ i ∈ I, F 0 i) = 0 := by simp [hf0]
    obtain ⟨k, c, hSRG⟩ := isSRG_boolCayleyGraph_of_isBent (hf.isBent_sum_components hI) hg0
    have hG : boolCayleyGraph (fun x ↦ ∑ i ∈ I, F x i) = SimpleGraph.addCayley
        (indexedSymmDiff I (fun i ↦ (boolSupport (fun x ↦ F x i) : Set (Fin n → ZMod 2)))) := by
      rw [boolCayleyGraph_def, indexedSymmDiff_component_support_eq]
    exact ⟨k, c, isSRGWith_congr hG hSRG⟩
  · have hG : (⊥ : SimpleGraph (Fin n → ZMod 2)) = SimpleGraph.addCayley
        (indexedSymmDiff I (fun i ↦ (boolSupport (fun x ↦ F x i) : Set (Fin n → ZMod 2)))) := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hI, indexedSymmDiff_empty,
        SimpleGraph.addCayley_empty]
    have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp [Fintype.card_fin]
    have hbot : (⊥ : SimpleGraph (Fin n → ZMod 2)).IsSRGWith (2 ^ n) 0 0 0 := by
      simpa [hcard] using (SimpleGraph.bot_strongly_regular (V := Fin n → ZMod 2) (ℓ := 0))
    exact ⟨0, 0, isSRGWith_congr hG hbot⟩

/-- Set-collection $n$-ary symmetric-difference form of `vectorialBent_cayley_symmDiff_isSRG`
(Proposition 5.4): for an $(n, m)$-bent function $F = (f_1, \ldots, f_m)$ with $F(0) = 0$, the
Cayley graph $\mathrm{Cay}(\mathbb{Z}_2^n, \bigtriangleup \{\Omega_{f_i} \mid i \in I\})$ is
strongly regular with $\lambda = \mu$ for every index subset $I \subseteq \{1, \ldots, m\}$. -/
theorem vectorialBent_cayley_narySymmDiff_isSRG {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hf : IsVectorialBent F) (hf0 : F 0 = 0)
    (I : Finset (Fin m))
    [DecidableRel (SimpleGraph.addCayley
      (narySymmDiff ((fun i ↦ (boolSupport (fun x ↦ F x i) : Set (Fin n → ZMod 2))) ''
        (I : Set (Fin m))))).Adj] :
    ∃ k c : ℕ,
      (SimpleGraph.addCayley
        (narySymmDiff ((fun i ↦ (boolSupport (fun x ↦ F x i) : Set (Fin n → ZMod 2))) ''
          (I : Set (Fin m))))).IsSRGWith (2 ^ n) k c c := by
  obtain ⟨k, c, hSRG⟩ := vectorialBent_cayley_symmDiff_isSRG hf hf0 I
  exact ⟨k, c,
    isSRGWith_congr (addCayley_indexedSymmDiff_eq_addCayley_narySymmDiff hf hf0 I) hSRG⟩

end CayleySymmDiffSRG

section WitnessesAndCounterexample

private lemma isBent_of_bilinear_deriv {n : ℕ} (g : (Fin n → ZMod 2) → ZMod 2)
    (B : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hB_ne : ∀ u, u ≠ 0 → B u ≠ 0)
    (hderiv : ∀ x u, g x + g (x + u) = dotProduct (B u) x + g u) :
    IsBent g := by
  rw [isBent_iff_isZModBent, BooleanFunction.isZModBent_iff_forall_ne_zero_zmodAutoCorr_eq_zero]
  intro u hu; rw [zmodAutoCorr_fin_eq]
  obtain ⟨i, hi⟩ : ∃ i : Fin n, B u i ≠ 0 := by
    by_contra hall; push Not at hall; exact hB_ne u hu (funext hall)
  have hsum_zero : (∑ x : Fin n → ZMod 2, BooleanFunction.zmod2Sign (dotProduct (B u) x)) = 0 := by
    let e : Fin n → ZMod 2 := Pi.single i 1
    have hinv : (∑ x : Fin n → ZMod 2, BooleanFunction.zmod2Sign (dotProduct (B u) (x + e))) =
        ∑ x : Fin n → ZMod 2, BooleanFunction.zmod2Sign (dotProduct (B u) x) :=
      Finset.sum_bij (fun x _ ↦ x + e) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ add_right_cancel h)
        (fun y _ ↦ ⟨y + e, Finset.mem_univ _, by rw [add_assoc, add_self_zmod2_vec, add_zero]⟩)
        (fun _ _ ↦ rfl)
    have hBi : B u i = 1 := zmod2_ne_zero_iff.mp hi
    have hneg : ∀ x : Fin n → ZMod 2, BooleanFunction.zmod2Sign (dotProduct (B u) (x + e)) =
        -BooleanFunction.zmod2Sign (dotProduct (B u) x) := fun x ↦ by
      have hde : dotProduct (B u) e = 1 := by simp [e, hBi]
      rw [dotProduct_add, hde, BooleanFunction.zmod2Sign_add, BooleanFunction.zmod2Sign_one]; ring
    simp_rw [hneg, Finset.sum_neg_distrib] at hinv; linarith
  have hfact : (∑ x : Fin n → ZMod 2, BooleanFunction.zmod2Sign (g x + g (x + u))) =
      (∑ x : Fin n → ZMod 2, BooleanFunction.zmod2Sign (dotProduct (B u) x)) *
        BooleanFunction.zmod2Sign (g u) := by
    simp_rw [hderiv _ u, BooleanFunction.zmod2Sign_add, ← Finset.sum_mul]
  rw [hfact, hsum_zero, zero_mul, mul_zero]

/-- Explicit $(4, 2)$-bent vectorial Boolean function given by $\mathbb{F}_4$-multiplication on
$\mathbb{Z}_2^2 \times \mathbb{Z}_2^2 \cong \mathbb{Z}_2^4$. -/
def vecBentFourTwo (x : Fin 4 → ZMod 2) : Fin 2 → ZMod 2 :=
  ![x 0 * x 2 + x 1 * x 3, x 0 * x 3 + x 1 * x 2 + x 1 * x 3]

/-- Unapplied definitional expansion of `vecBentFourTwo`. -/
lemma vecBentFourTwo_def : vecBentFourTwo = fun x : Fin 4 → ZMod 2 ↦
    ![x 0 * x 2 + x 1 * x 3, x 0 * x 3 + x 1 * x 2 + x 1 * x 3] := by rfl

/-- Pointwise evaluation of `vecBentFourTwo`. -/
@[simp, grind =]
lemma vecBentFourTwo_apply (x : Fin 4 → ZMod 2) :
    vecBentFourTwo x = ![x 0 * x 2 + x 1 * x 3, x 0 * x 3 + x 1 * x 2 + x 1 * x 3] := by rfl

/-- `vecBentFourTwo` maps $0$ to $0$. -/
theorem vecBentFourTwo_zero : vecBentFourTwo 0 = 0 := by ext i; fin_cases i <;> simp

/-- `vecBentFourTwo` is a vectorial $(4, 2)$-bent function. -/
theorem isVectorialBent_vecBentFourTwo : IsVectorialBent vecBentFourTwo := by
  rw [isVectorialBent_iff_forall_ne_zero_isBent (by decide : 1 ≤ 2)]
  intro v hv
  have hv_eq : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rcases zmod2_eq_zero_or_one (v 0) with hv0 | hv0 <;>
    rcases zmod2_eq_zero_or_one (v 1) with hv1 | hv1
  · exfalso; exact hv (by rw [hv_eq, hv0, hv1]; ext i; fin_cases i <;> simp)
  · rw [hv_eq, hv0, hv1]
    exact isBent_of_bilinear_deriv _ (fun u ↦ ![u 3, u 2 + u 3, u 1, u 0 + u 1])
      (by decide) (by decide)
  · rw [hv_eq, hv0, hv1]
    exact isBent_of_bilinear_deriv _ (fun u ↦ ![u 2, u 3, u 0, u 1]) (by decide) (by decide)
  · rw [hv_eq, hv0, hv1]
    exact isBent_of_bilinear_deriv _ (fun u ↦ ![u 2 + u 3, u 2, u 0 + u 1, u 0])
      (by decide) (by decide)

/-- Concrete instantiation of strong regularity on `vecBentFourTwo` for every index subset
$I \subseteq \mathrm{Fin}\,2$. -/
theorem vecBentFourTwo_cayley_symmDiff_isSRG (I : Finset (Fin 2)) :
    ∃ k c : ℕ,
      (SimpleGraph.addCayley (indexedSymmDiff I (fun i ↦
        (boolSupport (fun x ↦ vecBentFourTwo x i) : Set (Fin 4 → ZMod 2))))).IsSRGWith
        16 k c c := by
  simpa using
    vectorialBent_cayley_symmDiff_isSRG isVectorialBent_vecBentFourTwo vecBentFourTwo_zero I

/-- Constant-shifted $(4, 2)$-bent function $F'(x) = F(x) + (1, 0)$ with $F'(0) \neq 0$. -/
def vecBentFourTwoShifted (x : Fin 4 → ZMod 2) : Fin 2 → ZMod 2 :=
  vecBentFourTwo x + ![1, 0]

/-- Unapplied definitional expansion of `vecBentFourTwoShifted`. -/
lemma vecBentFourTwoShifted_def :
    vecBentFourTwoShifted = fun x : Fin 4 → ZMod 2 ↦ vecBentFourTwo x + ![1, 0] := by rfl

/-- Pointwise evaluation of `vecBentFourTwoShifted`. -/
@[simp, grind =]
lemma vecBentFourTwoShifted_apply (x : Fin 4 → ZMod 2) :
    vecBentFourTwoShifted x = vecBentFourTwo x + ![1, 0] := by rfl

/-- `vecBentFourTwoShifted` does not vanish at $0$. -/
theorem vecBentFourTwoShifted_zero_ne_zero : vecBentFourTwoShifted 0 ≠ 0 := by
  intro h; have h0 := congrFun h 0; simp at h0

/-- `vecBentFourTwoShifted` remains a vectorial $(4, 2)$-bent function. -/
theorem isVectorialBent_vecBentFourTwoShifted : IsVectorialBent vecBentFourTwoShifted := by
  rw [isVectorialBent_iff_forall_ne_zero_isBent (by decide : 1 ≤ 2)]
  intro v hv
  have hbent := isVectorialBent_vecBentFourTwo.isBent_dotProduct hv
  rw [isBent_iff_isZModBent, BooleanFunction.isZModBent_iff_forall_ne_zero_zmodAutoCorr_eq_zero]
    at hbent ⊢
  intro u hu
  have hdot : ∀ x : Fin 4 → ZMod 2, dotProduct (vecBentFourTwoShifted x) v =
      dotProduct (vecBentFourTwo x) v + dotProduct ![1, 0] v := fun x ↦ by
    rw [vecBentFourTwoShifted_apply, add_dotProduct]
  have hcancel : ∀ a b c : ZMod 2, a + c + (b + c) = a + b := by decide
  have hcorr : BooleanFunction.zmodAutoCorr (fun x ↦ dotProduct (vecBentFourTwoShifted x) v) u =
      BooleanFunction.zmodAutoCorr (fun x ↦ dotProduct (vecBentFourTwo x) v) u := by
    simp only [zmodAutoCorr_fin_eq, hdot, hcancel]
  exact hcorr ▸ hbent u hu

/-- Without $F(0) = 0$, the loopless Cayley graph at $I = \{0\}$ of `vecBentFourTwoShifted` is
not strongly regular with $\lambda = \mu$. -/
theorem not_isSRGWith_vecBentFourTwoShifted_singleton_zero :
    ¬ ∃ k c : ℕ,
      (SimpleGraph.addCayley (indexedSymmDiff ({0} : Finset (Fin 2)) (fun i ↦
        (boolSupport (fun x ↦ vecBentFourTwoShifted x i) :
          Set (Fin 4 → ZMod 2))))).IsSRGWith 16 k c c := by
  rintro ⟨k, c, hSRG⟩
  let f : (Fin 4 → ZMod 2) → ZMod 2 := fun x ↦ vecBentFourTwoShifted x 0
  let G := SimpleGraph.addCayley (boolSupport f : Set (Fin 4 → ZMod 2))
  have hG : SimpleGraph.addCayley (indexedSymmDiff ({0} : Finset (Fin 2)) (fun i ↦
      (boolSupport (fun x ↦ vecBentFourTwoShifted x i) : Set (Fin 4 → ZMod 2)))) = G := by
    rw [indexedSymmDiff_singleton]
  have hSRG' : G.IsSRGWith 16 k c c := isSRGWith_congr hG hSRG
  have hsup_card : (boolSupport f).card = 10 := by rw [boolSupport_def]; decide
  have h0_mem : (0 : Fin 4 → ZMod 2) ∈ boolSupport f := by simp [f]
  have hnei : G.neighborFinset 0 = (boolSupport f).erase 0 := by
    ext w; simp [G, SimpleGraph.mem_neighborFinset, SimpleGraph.addCayley_adj, neg_zmod2_vec,
      eq_comm]
  have hdeg : G.degree 0 = 9 := by
    rw [SimpleGraph.degree, hnei, Finset.card_erase_of_mem h0_mem, hsup_card]
  have hk : k = 9 := by have hreg0 := hSRG'.regular 0; omega
  have hparam := SimpleGraph.IsSRGWith.param_eq G hSRG' (by decide : 0 < 16)
  rw [hk] at hparam; omega

end WitnessesAndCounterexample

end Papers.arxiv_2212_11325
