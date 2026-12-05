module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sridhar Mahadevan, "A Layered Architecture
   for Universal Causality", arXiv:2212.08981 (v1), https://arxiv.org/abs/2212.08981. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Papers.arxiv_2212_08981.Defs

/-!
# Simplicial Objects, Nerve Surgery, and Horn Filling for Causal Categories

This module formalizes the simplicial-object and nerve-surgery machinery of Section 3 of
Sridhar Mahadevan, *A Layered Architecture for Universal Causality* (`arXiv:2212.08981v1`), on
canonical `Mathlib` carriers (`SimplexCategory`, `SimplicialObject`, `SSet`, `CategoryTheory.nerve`,
`SSet.Subcomplex`, `SSet.boundary`, and `SSet.horn`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_08981.coface_toOrderHom_val`, `codegeneracy_toOrderHom_val`,
  `simplexCategory_epi_mono_factorization`, `simplicialObject_const_full_and_faithful`: Piecewise
  evaluation formulas for coface operators $\delta_i : [n] \to [n + 1]$ and codegeneracy operators
  $\sigma_j : [n + 1] \to [n]$, surjective-injective factorization in `SimplexCategory`, full
  faithfulness of `SimplicialObject.const`, and cosimplicial and dual simplicial identities.
* `Papers.arxiv_2212_08981.literalPrintedCodegeneracy`,
  `literalPrintedCodegeneracy_comp_coface_ne_id`: Counterexample showing that the literal constant
  first branch $\sigma_j(k) = j$ for $0 \le k \le j$ printed in `uci.tex` violates the
  cosimplicial identity $\sigma_1 \circ \delta_1 = \mathrm{id}_{[1]}$.
* `Papers.arxiv_2212_08981.nerveZeroEquiv`, `nerveOneEquiv`, `nerve_δ_zero_eq_δ₀`,
  `nerve_δ_last_eq_δlast`, `nerve_δ_interior_map_comp`, `nerve_σ_map_self`: Categorical nerve
  identifications in degrees $0$ and $1$ and diagram-surgery formulas for initial, terminal, and
  interior face deletions and identity-inserting degeneracies.
* `Papers.arxiv_2212_08981.HasIdentityStep`, `mem_nerve_degenerate_iff_hasIdentityStep`:
  Equivalence between degenerate $(n + 1)$-simplices of `nerve C` and composable arrow chains
  containing an identity step morphism.
* `Papers.arxiv_2212_08981.stdSimplexObjEquiv`, `stdSimplexYonedaEquiv`,
  `IsFaceDegeneracyClosed`, `existsUnique_subcomplex_iff_isFaceDegeneracyClosed`: Yoneda simplex
  representation, characterization of simplicial subsets (`SSet.Subcomplex`) via face/degeneracy
  closure, and explicit characterizations of `Δ[n]`, `Δ[0]`, `∂Δ[n]`, and `Λ[n, i]`.
* `Papers.arxiv_2212_08981.nerve_innerHorn2_existsUnique_filler`, `outerHorn22`,
  `exists_filler_outerHorn22_iff`, `outerHorn20`, `exists_filler_outerHorn20_iff`,
  `IntervenedColliderPoset`, `CausalForkPoset`: Unique inner $2$-horn filling in `nerve C` for
  every category $C$, exact morphism-factorization criteria for outer $2$-horns $\Lambda^2_2$ and
  $\Lambda^2_0$, and concrete three-node solvable and unsolvable causal DAG instantiations.

## Source correspondence

* `uci.tex`, lines 425–535 and Figure 1 (simplex category $\Delta$,
  epi-mono factorization, Yoneda simplex representation, constant simplicial embedding,
  coface/codegeneracy piecewise formulas, and cosimplicial/simplicial identities).
* `uci.tex`, lines 536–585 (Examples 4–8 on nerve vertices, edges
  with $d_0 f = Y$, $d_1 f = X$, and $s_0 X = \mathrm{id}_X$, initial/terminal/interior face
  surgery, degeneracy identity insertion, and Definition 10 on degenerate nerve simplices).
* `uci.tex`, lines 587–627 (Definitions 11–14 on standard simplices,
  simplicial subsets, boundaries $\partial \Delta^n$, and horns $\Lambda^n_i$).
* `uci.tex`, lines 629–661 and Figure 2 (Subsection 3.2 on causal
  interventions and inner vs. outer $2$-horn filling in categorical nerves).
-/

public section

namespace Papers.arxiv_2212_08981

open CategoryTheory Opposite Limits Simplicial

universe v u

section SimplexCategoryAndIdentities

/-- Piecewise evaluation formulas for the coface operator $\delta_i : [n] \to [n + 1]$ in
`SimplexCategory`: $\delta_i(j) = j$ (`j.castSucc`) for $j < i$ and $\delta_i(j) = j + 1$
(`j.succ`) for $i \le j$. -/
theorem coface_toOrderHom_val {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (((SimplexCategory.δ i).toOrderHom j).val =
      if j.val < i.val then j.val else j.val + 1) ∧
    (j.val < i.val → (SimplexCategory.δ i).toOrderHom j = j.castSucc) ∧
    (i.val ≤ j.val → (SimplexCategory.δ i).toOrderHom j = j.succ) := by
  refine ⟨?_, fun hj ↦ Fin.succAbove_of_castSucc_lt i j hj,
    fun hj ↦ Fin.succAbove_of_le_castSucc i j hj⟩
  change (i.succAbove j).val = _
  by_cases h : j.castSucc < i
  · have hval : j.val < i.val := h
    rw [Fin.succAbove_of_castSucc_lt i j h, ite_eq_left_iff.mpr (fun hn ↦ absurd hval hn),
      Fin.val_castSucc]
  · have hle : i ≤ j.castSucc := le_of_not_gt h
    have hval : ¬ j.val < i.val := not_lt.mpr hle
    rw [Fin.succAbove_of_le_castSucc i j hle, ite_eq_right_iff.mpr (fun hy ↦ absurd hy hval),
      Fin.val_succ]

/-- The coface operator $\delta_i : [n] \to [n + 1]$ is injective and omits $i$ from its image. -/
theorem coface_injective_and_notMem_range {n : ℕ} (i : Fin (n + 2)) :
    Function.Injective (SimplexCategory.δ i).toOrderHom ∧
      i ∉ Set.range (SimplexCategory.δ i).toOrderHom := by
  refine ⟨(SimplexCategory.mono_iff_injective).mp inferInstance, ?_⟩
  rintro ⟨j, hj⟩
  have hval := (coface_toOrderHom_val i j).1.symm.trans (congrArg Fin.val hj)
  split_ifs at hval <;> omega

/-- Piecewise value formula for the codegeneracy operator $\sigma_j : [n + 1] \to [n]$ in
`SimplexCategory`: $\sigma_j(k) = k$ for $k \le j$ and $\sigma_j(k) = k - 1$ for $j < k$. -/
theorem codegeneracy_toOrderHom_val {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2)) :
    ((SimplexCategory.σ j).toOrderHom k).val =
      if k.val ≤ j.val then k.val else k.val - 1 := by
  change (j.predAbove k).val = _
  by_cases h : k ≤ j.castSucc
  · have hval : k.val ≤ j.val := h
    rw [Fin.predAbove_of_le_castSucc j k h, ite_eq_left_iff.mpr (fun hn ↦ absurd hval hn),
      Fin.coe_castPred]
  · have hgt : j.castSucc < k := lt_of_not_ge h
    have hval : ¬ k.val ≤ j.val := not_le.mpr hgt
    rw [Fin.predAbove_of_castSucc_lt j k hgt, ite_eq_right_iff.mpr (fun hy ↦ absurd hy hval),
      Fin.val_pred]

/-- For $k \le j$, the codegeneracy map $\sigma_j : [n + 1] \to [n]$ preserves the numerical value
of $k$. -/
theorem codegeneracy_toOrderHom_of_le {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2))
    (hk : k.val ≤ j.val) :
    (SimplexCategory.σ j).toOrderHom k = ⟨k.val, Nat.lt_of_le_of_lt hk j.isLt⟩ := by
  ext
  rw [codegeneracy_toOrderHom_val, ite_eq_left_iff.mpr (fun hn ↦ absurd hk hn)]

/-- For $j < k$, the codegeneracy map $\sigma_j : [n + 1] \to [n]$ decrements $k$ by $1$. -/
theorem codegeneracy_toOrderHom_of_gt {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2))
    (hk : j.val < k.val) :
    (SimplexCategory.σ j).toOrderHom k =
      ⟨k.val - 1, by have : k.val < n + 2 := k.isLt; change k.val - 1 < n + 1; omega⟩ := by
  ext
  have hnk : ¬ k.val ≤ j.val := not_le.mpr hk
  rw [codegeneracy_toOrderHom_val, ite_eq_right_iff.mpr (fun hy ↦ absurd hy hnk)]

/-- The codegeneracy operator $\sigma_j : [n + 1] \to [n]$ is surjective and repeats the value $j$
at the adjacent indices `j.castSucc` and `j.succ`. -/
theorem codegeneracy_surjective_and_repeats {n : ℕ} (j : Fin (n + 1)) :
    Function.Surjective (SimplexCategory.σ j).toOrderHom ∧
      (SimplexCategory.σ j).toOrderHom j.castSucc = j ∧
      (SimplexCategory.σ j).toOrderHom j.succ = j := by
  refine ⟨(SimplexCategory.epi_iff_surjective).mp inferInstance, ?_, ?_⟩
  · ext
    have hle : j.castSucc.val ≤ j.val := le_refl j.val
    rw [codegeneracy_toOrderHom_val, ite_eq_left_iff.mpr (fun hn ↦ absurd hle hn),
      Fin.val_castSucc]
  · ext
    have hgt : ¬ j.succ.val ≤ j.val := by simp [Fin.val_succ]
    rw [codegeneracy_toOrderHom_val, ite_eq_right_iff.mpr (fun hy ↦ absurd hy hgt), Fin.val_succ]
    omega

/-- Every morphism $f : [m] \to [n]$ in `SimplexCategory` factors as a surjective epimorphism
$e : [m] \to [k]$ followed by an injective monomorphism $i : [k] \to [n]$. -/
theorem simplexCategory_epi_mono_factorization {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    ∃ (k : ℕ) (e : ⦋m⦌ ⟶ ⦋k⦌) (i : ⦋k⦌ ⟶ ⦋n⦌),
      Epi e ∧ Mono i ∧ Function.Surjective e.toOrderHom ∧
        Function.Injective i.toOrderHom ∧ e ≫ i = f := by
  refine ⟨(Limits.image f).len, Limits.factorThruImage f, Limits.image.ι f,
    inferInstance, inferInstance, ?_, ?_, Limits.image.fac f⟩
  · exact (SimplexCategory.epi_iff_surjective).mp (inferInstanceAs (Epi (Limits.factorThruImage f)))
  · exact (SimplexCategory.mono_iff_injective).mp (inferInstanceAs (Mono (Limits.image.ι f)))

/-- Function-order coface commutation law $\delta_{j+1} \circ \delta_i = \delta_i \circ \delta_j$
for $i \le j$ in `SimplexCategory`. -/
theorem cosimplicial_δ_comp_δ {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j) :
    ⇑(SimplexCategory.δ j.succ).toOrderHom ∘ ⇑(SimplexCategory.δ i).toOrderHom =
      ⇑(SimplexCategory.δ i.castSucc).toOrderHom ∘ ⇑(SimplexCategory.δ j).toOrderHom := by
  funext x
  exact SimplexCategory.congr_toOrderHom_apply (SimplexCategory.δ_comp_δ hij) x

/-- Function-order codegeneracy commutation law
$\sigma_j \circ \sigma_i = \sigma_i \circ \sigma_{j+1}$ for $i \le j$ in `SimplexCategory`. -/
theorem cosimplicial_σ_comp_σ {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) :
    ⇑(SimplexCategory.σ j).toOrderHom ∘ ⇑(SimplexCategory.σ i.castSucc).toOrderHom =
      ⇑(SimplexCategory.σ i).toOrderHom ∘ ⇑(SimplexCategory.σ j.succ).toOrderHom := by
  funext x
  exact SimplexCategory.congr_toOrderHom_apply (SimplexCategory.σ_comp_σ hij) x

/-- Lower off-diagonal mixed cosimplicial identity
$\sigma_{j+1} \circ \delta_i = \delta_i \circ \sigma_j$ for $i \le j$. -/
theorem cosimplicial_σ_comp_δ_lt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (hij : i ≤ j.castSucc) :
    ⇑(SimplexCategory.σ j.succ).toOrderHom ∘ ⇑(SimplexCategory.δ i.castSucc).toOrderHom =
      ⇑(SimplexCategory.δ i).toOrderHom ∘ ⇑(SimplexCategory.σ j).toOrderHom := by
  funext x
  exact SimplexCategory.congr_toOrderHom_apply (SimplexCategory.δ_comp_σ_of_le hij) x

/-- Diagonal mixed cosimplicial identities $\sigma_j \circ \delta_j = \mathrm{id}_{[n]}$ and
$\sigma_j \circ \delta_{j+1} = \mathrm{id}_{[n]}$. -/
theorem cosimplicial_σ_comp_δ_eq {n : ℕ} (j : Fin (n + 1)) :
    (⇑(SimplexCategory.σ j).toOrderHom ∘ ⇑(SimplexCategory.δ j.castSucc).toOrderHom = id) ∧
      (⇑(SimplexCategory.σ j).toOrderHom ∘ ⇑(SimplexCategory.δ j.succ).toOrderHom = id) := by
  constructor <;> funext x
  · exact SimplexCategory.congr_toOrderHom_apply (SimplexCategory.δ_comp_σ_self (i := j)) x
  · exact SimplexCategory.congr_toOrderHom_apply (SimplexCategory.δ_comp_σ_succ (i := j)) x

/-- Upper off-diagonal mixed cosimplicial identity
$\sigma_j \circ \delta_{i+1} = \delta_i \circ \sigma_j$ for $j < i$. -/
theorem cosimplicial_σ_comp_δ_gt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (hji : j.castSucc < i) :
    ⇑(SimplexCategory.σ j.castSucc).toOrderHom ∘ ⇑(SimplexCategory.δ i.succ).toOrderHom =
      ⇑(SimplexCategory.δ i).toOrderHom ∘ ⇑(SimplexCategory.σ j).toOrderHom := by
  funext x
  exact SimplexCategory.congr_toOrderHom_apply (SimplexCategory.δ_comp_σ_of_gt hji) x

/-- Contravariant simplicial face and degeneracy identities on any simplicial object
$X : \Delta^{\mathrm{op}} \to C$, dual to the cosimplicial identities in $\Delta$. -/
theorem simplicialObject_face_degeneracy_identities {C : Type u} [Category.{v} C]
    (X : SimplicialObject C) (n : ℕ) :
    (∀ {i j : Fin (n + 2)}, i ≤ j → X.δ j.succ ≫ X.δ i = X.δ i.castSucc ≫ X.δ j) ∧
    (∀ {i j : Fin (n + 1)}, i ≤ j → X.σ j ≫ X.σ i.castSucc = X.σ i ≫ X.σ j.succ) ∧
    (∀ {i : Fin (n + 2)} {j : Fin (n + 1)}, i ≤ j.castSucc →
      X.σ j.succ ≫ X.δ i.castSucc = X.δ i ≫ X.σ j) ∧
    (∀ i : Fin (n + 1), X.σ i ≫ X.δ i.castSucc = 𝟙 (X _⦋n⦌) ∧
      X.σ i ≫ X.δ i.succ = 𝟙 (X _⦋n⦌)) ∧
    (∀ {i : Fin (n + 2)} {j : Fin (n + 1)}, j.castSucc < i →
      X.σ j.castSucc ≫ X.δ i.succ = X.δ i ≫ X.σ j) := by
  refine ⟨fun hij ↦ X.δ_comp_δ hij, fun hij ↦ X.σ_comp_σ hij,
    fun hij ↦ X.δ_comp_σ_of_le hij,
    fun i ↦ ⟨X.δ_comp_σ_self, X.δ_comp_σ_succ⟩,
    fun hji ↦ X.δ_comp_σ_of_gt hji⟩

/-- For any category $C$, the constant simplicial-object functor
`SimplicialObject.const C : C ⥤ SimplicialObject C` is full and faithful. -/
theorem simplicialObject_const_full_and_faithful (C : Type u) [Category.{v} C] :
    (SimplicialObject.const C).Full ∧ (SimplicialObject.const C).Faithful := by
  refine ⟨{ map_surjective := fun η ↦ ⟨η.app (op ⦋0⦌), ?_⟩ },
    { map_injective := fun h ↦ congrArg (fun η ↦ η.app (op ⦋0⦌)) h }⟩
  ext U
  simpa using η.naturality (SimplexCategory.const ⦋0⦌ U.unop 0).op

/-- Literal codegeneracy formula printed in `uci.tex` lines 510–517, which maps every $k \le j$ to
the constant $j$ rather than $k$. -/
def literalPrintedCodegeneracy {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2)) : Fin (n + 1) :=
  if h : k.val ≤ j.val then j else ⟨k.val - 1, by have := k.isLt; omega⟩

lemma literalPrintedCodegeneracy_def {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2)) :
    literalPrintedCodegeneracy j k =
      if h : k.val ≤ j.val then j else ⟨k.val - 1, by have := k.isLt; omega⟩ := by rfl

@[simp]
lemma literalPrintedCodegeneracy_of_le {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2))
    (hk : k.val ≤ j.val) :
    literalPrintedCodegeneracy j k = j := by
  rw [literalPrintedCodegeneracy_def, dite_eq_left_iff.mpr (fun hn ↦ absurd hk hn)]

@[simp]
lemma literalPrintedCodegeneracy_of_gt {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2))
    (hk : j.val < k.val) :
    literalPrintedCodegeneracy j k = ⟨k.val - 1, by have := k.isLt; omega⟩ := by
  ext
  have hnk : ¬ k.val ≤ j.val := not_le.mpr hk
  simp [literalPrintedCodegeneracy_def, hnk]

/-- For $n = 1$ and $j = 1$, `literalPrintedCodegeneracy` fails the cosimplicial identity
$\sigma_1 \circ \delta_1 = \mathrm{id}_{[1]}$, sending $0 \in [1]$ to $1 \ne 0$. -/
theorem literalPrintedCodegeneracy_comp_coface_ne_id :
    literalPrintedCodegeneracy (n := 1) 1 ((SimplexCategory.δ 1).toOrderHom 0) = 1 ∧
      literalPrintedCodegeneracy (n := 1) 1 ∘
        ⇑(SimplexCategory.δ (n := 1) 1).toOrderHom ≠ id := by
  have h0 : (SimplexCategory.δ (n := 1) 1).toOrderHom 0 = 0 := by decide
  have heval : literalPrintedCodegeneracy (n := 1) 1 ((SimplexCategory.δ 1).toOrderHom 0) = 1 := by
    rw [h0]; exact literalPrintedCodegeneracy_of_le 1 0 (by decide)
  refine ⟨heval, fun hcomp ↦ ?_⟩
  have hfun := congrFun hcomp (0 : Fin 2)
  simp only [Function.comp_apply, id_eq, heval] at hfun
  exact absurd hfun (by decide)

end SimplexCategoryAndIdentities

section NerveSurgeryAndDegeneracy

/-- Equivalence between $0$-simplices (vertices) of `nerve C` and objects of $C$. -/
def nerveZeroEquiv (C : Type u) [Category.{v} C] : (nerve C) _⦋0⦌ ≃ C :=
  CategoryTheory.nerveEquiv

@[simp]
lemma nerveZeroEquiv_apply {C : Type u} [Category.{v} C] (v : (nerve C) _⦋0⦌) :
    nerveZeroEquiv C v = v.obj 0 := by rfl

@[simp]
lemma nerveZeroEquiv_symm_apply {C : Type u} [Category.{v} C] (X : C) :
    (nerveZeroEquiv C).symm X = ComposableArrows.mk₀ X := by rfl

/-- Equivalence between $1$-simplices (edges) of `nerve C` and bundled morphisms `QuiverEdge C`. -/
def nerveOneEquiv (C : Type u) [Category.{v} C] : (nerve C) _⦋1⦌ ≃ QuiverEdge C where
  toFun σ := ⟨σ.obj 0, σ.obj 1, σ.map' 0 1⟩
  invFun e := ComposableArrows.mk₁ e.hom
  left_inv σ := ComposableArrows.ext₁ rfl rfl (by simp)
  right_inv e := by cases e; rfl

@[simp]
lemma nerveOneEquiv_src {C : Type u} [Category.{v} C] (σ : (nerve C) _⦋1⦌) :
    (nerveOneEquiv C σ).src = σ.obj 0 := by rfl

@[simp]
lemma nerveOneEquiv_tgt {C : Type u} [Category.{v} C] (σ : (nerve C) _⦋1⦌) :
    (nerveOneEquiv C σ).tgt = σ.obj 1 := by rfl

lemma nerveOneEquiv_apply {C : Type u} [Category.{v} C] (σ : (nerve C) _⦋1⦌) :
    nerveOneEquiv C σ = ⟨σ.obj 0, σ.obj 1, σ.map' 0 1⟩ := by rfl

@[simp]
lemma nerveOneEquiv_symm_apply {C : Type u} [Category.{v} C] (e : QuiverEdge C) :
    (nerveOneEquiv C).symm e = ComposableArrows.mk₁ e.hom := by rfl

/-- On any $1$-simplex $\sigma$ of `nerve C`, face $d_0$ recovers the target object $\sigma_1$ and
face $d_1$ recovers the source object $\sigma_0$. -/
theorem nerve_edge_faces {C : Type u} [Category.{v} C] (σ : (nerve C) _⦋1⦌) :
    nerveZeroEquiv C ((nerve C).δ 0 σ) = σ.obj 1 ∧
      nerveZeroEquiv C ((nerve C).δ 1 σ) = σ.obj 0 := by
  exact ⟨rfl, rfl⟩

/-- For a morphism $f : X \to Y$ in $C$, $d_0(f) = Y$, $d_1(f) = X$, and $s_0(X) = \mathrm{id}_X$.
-/
theorem nerve_δ_zero_one_and_σ_zero {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) :
    nerveZeroEquiv C ((nerve C).δ 0 (ComposableArrows.mk₁ f)) = Y ∧
      nerveZeroEquiv C ((nerve C).δ 1 (ComposableArrows.mk₁ f)) = X ∧
      (nerve C).σ 0 ((nerveZeroEquiv C).symm X) = ComposableArrows.mk₁ (𝟙 X) ∧
      nerveOneEquiv C ((nerve C).σ 0 ((nerveZeroEquiv C).symm X)) = idQuiverEdge X := by
  refine ⟨rfl, rfl, nerve.σ₀_mk₀_eq X, ?_⟩
  rw [nerveZeroEquiv_symm_apply, nerve.σ₀_mk₀_eq]; rfl

/-- Applying the initial face operator $d_0$ to an $(n + 1)$-simplex $\sigma$ of `nerve C` deletes
the initial object $C_0$ and shifts all objects and step morphisms by $+1$ (`σ.δ₀`). -/
theorem nerve_δ_zero_eq_δ₀ {C : Type u} [Category.{v} C] {n : ℕ}
    (σ : ComposableArrows C (n + 1)) :
    (nerve C).δ 0 σ = σ.δ₀ ∧
      (∀ k : Fin (n + 1), (((nerve C).δ 0 σ : ComposableArrows C n)).obj k = σ.obj k.succ) ∧
      (∀ (k : ℕ) (hk : k < n),
        (((nerve C).δ 0 σ : ComposableArrows C n)).map' k (k + 1) =
          σ.map' (k + 1) (k + 2)) := by
  refine ⟨rfl, fun _ ↦ rfl, fun k hk ↦ ?_⟩
  change σ.map _ = σ.map _; congr 1

private lemma finFunctor_map_eq {m : ℕ} {C : Type u} [Category.{v} C]
    (F : Fin (m + 1) ⥤ C) {a b a' b' : Fin (m + 1)} (f : a ⟶ b) (g : a' ⟶ b')
    (ha : a = a') (hb : b = b') :
    F.map f = eqToHom (congrArg F.obj ha) ≫ F.map g ≫ eqToHom (congrArg F.obj hb.symm) := by
  subst ha hb; simp [Subsingleton.elim f g]

/-- Applying the terminal face operator $d_{n+1}$ to an $(n + 1)$-simplex $\sigma$ of `nerve C`
deletes the terminal object $C_{n+1}$ and restricts to the prefix `σ.δlast`. -/
theorem nerve_δ_last_eq_δlast {C : Type u} [Category.{v} C] {n : ℕ}
    (σ : ComposableArrows C (n + 1)) :
    (nerve C).δ (Fin.last (n + 1)) σ = σ.δlast ∧
      (∀ k : Fin (n + 1),
        (((nerve C).δ (Fin.last (n + 1)) σ : ComposableArrows C n)).obj k =
          σ.obj k.castSucc) := by
  have hobj : ∀ k : Fin (n + 1),
      (((nerve C).δ (Fin.last (n + 1)) σ : ComposableArrows C n)).obj k = σ.obj k.castSucc :=
    fun k ↦ congrArg σ.obj (congrFun Fin.succAbove_last k)
  refine ⟨ComposableArrows.ext hobj (fun k hk ↦ ?_), hobj⟩
  have hk' : k < n := hk
  exact finFunctor_map_eq σ _ _
    (congrFun Fin.succAbove_last ⟨k, by omega⟩) (congrFun Fin.succAbove_last ⟨k + 1, by omega⟩)

/-- Applying an interior face operator $d_{j+1}$ ($j \in \{0, \dots, n - 1\}$) to an
$(n + 1)$-simplex $\sigma$ of `nerve C` deletes the interior object $\sigma_{j+1}$ and replaces the
two incident arrows by their composition $\sigma(j \to j + 1) \gg \sigma(j + 1 \to j + 2)$. -/
theorem nerve_δ_interior_map_comp {C : Type u} [Category.{v} C] {n : ℕ}
    (j : Fin n) (σ : ComposableArrows C (n + 1)) :
    ∃ (h₀ : (((nerve C).δ j.succ.castSucc σ : ComposableArrows C n)).obj j.castSucc =
        σ.obj j.castSucc.castSucc)
      (h₁ : (((nerve C).δ j.succ.castSucc σ : ComposableArrows C n)).obj j.succ =
        σ.obj j.succ.succ),
      (((nerve C).δ j.succ.castSucc σ : ComposableArrows C n)).map' j.val (j.val + 1)
        (Nat.le_succ j.val) j.isLt =
        eqToHom h₀ ≫
          (σ.map' j.val (j.val + 1) ≫ σ.map' (j.val + 1) (j.val + 2)) ≫ eqToHom h₁.symm := by
  have hidx₀ : j.succ.castSucc.succAbove j.castSucc = j.castSucc.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr Fin.castSucc_lt_succ)
  have hidx₁ : j.succ.castSucc.succAbove j.succ = j.succ.succ :=
    Fin.succAbove_of_le_castSucc _ _ (le_refl _)
  refine ⟨congrArg σ.obj hidx₀, congrArg σ.obj hidx₁, ?_⟩
  refine (finFunctor_map_eq σ _
    (homOfLE (by simp [Fin.le_iff_val_le_val]; omega) : j.castSucc.castSucc ⟶ j.succ.succ)
    hidx₀ hidx₁).trans ?_
  congr 1; congr 1
  exact σ.map_comp
    (homOfLE (by simp [Fin.le_iff_val_le_val]) : j.castSucc.castSucc ⟶ j.succ.castSucc)
    (homOfLE (by simp [Fin.le_iff_val_le_val]) : j.succ.castSucc ⟶ j.succ.succ)

/-- Applying the degeneracy operator $s_i$ to an $n$-simplex $\sigma$ of `nerve C` repeats the
object $\sigma_i$ at indices `i.castSucc` and `i.succ` and inserts the identity morphism between
them. -/
theorem nerve_σ_map_self {C : Type u} [Category.{v} C] {n : ℕ}
    (i : Fin (n + 1)) (σ : ComposableArrows C n) :
    ∃ (h₀ : (((nerve C).σ i σ : ComposableArrows C (n + 1))).obj i.castSucc = σ.obj i)
      (h₁ : (((nerve C).σ i σ : ComposableArrows C (n + 1))).obj i.succ = σ.obj i),
      (((nerve C).σ i σ : ComposableArrows C (n + 1))).map' i.val (i.val + 1)
        (Nat.le_succ i.val) i.isLt =
        eqToHom h₀ ≫ 𝟙 (σ.obj i) ≫ eqToHom h₁.symm := by
  have hidx₀ : i.predAbove i.castSucc = i := Fin.predAbove_castSucc_self i
  have hidx₁ : i.predAbove i.succ = i := Fin.predAbove_succ_self i
  refine ⟨congrArg σ.obj hidx₀, congrArg σ.obj hidx₁, ?_⟩
  exact (finFunctor_map_eq σ _ (𝟙 i) hidx₀ hidx₁).trans (by rw [σ.map_id]; rfl)

/-- An $(n + 1)$-simplex $\sigma$ of `nerve C` *has an identity step* if some elementary arrow
$\sigma(i \to i + 1)$ connects equal objects and equals their identity morphism (`eqToHom`). -/
def HasIdentityStep {C : Type u} [Category.{v} C] {n : ℕ}
    (σ : (nerve C) _⦋n + 1⦌) : Prop :=
  ∃ (i : Fin (n + 1)) (h : σ.obj i.castSucc = σ.obj i.succ),
    σ.map' i.val (i.val + 1) (Nat.le_succ i.val) i.isLt = eqToHom h

lemma hasIdentityStep_def {C : Type u} [Category.{v} C] {n : ℕ}
    (σ : (nerve C) _⦋n + 1⦌) :
    HasIdentityStep σ =
      ∃ (i : Fin (n + 1)) (h : σ.obj i.castSucc = σ.obj i.succ),
        σ.map' i.val (i.val + 1) (Nat.le_succ i.val) i.isLt = eqToHom h := by rfl

@[simp]
lemma hasIdentityStep_iff {C : Type u} [Category.{v} C] {n : ℕ}
    {σ : (nerve C) _⦋n + 1⦌} :
    HasIdentityStep σ ↔
      ∃ (i : Fin (n + 1)) (h : σ.obj i.castSucc = σ.obj i.succ),
        σ.map' i.val (i.val + 1) (Nat.le_succ i.val) i.isLt = eqToHom h := by rfl

private lemma succAbove_succ_predAbove {n : ℕ} (i : Fin (n + 1)) (k : Fin (n + 2))
    (hk : k ≠ i.succ) :
    i.succ.succAbove (i.predAbove k) = k := by
  ext
  change ((SimplexCategory.δ i.succ).toOrderHom ((SimplexCategory.σ i).toOrderHom k)).val = k.val
  rw [(coface_toOrderHom_val i.succ _).1, codegeneracy_toOrderHom_val, Fin.val_succ]
  have hne : k.val ≠ i.val + 1 := fun h ↦ hk (Fin.ext h)
  split_ifs <;> omega

private lemma eq_nerve_σ_δ_succ_of_id_step {C : Type u} [Category.{v} C] {n : ℕ}
    (i : Fin (n + 1)) (F : ComposableArrows C (n + 1))
    (h : F.obj i.castSucc = F.obj i.succ)
    (hmap : F.map' i.val (i.val + 1) = eqToHom h) :
    ((nerve C).σ i ((nerve C).δ i.succ F) : ComposableArrows C (n + 1)) = F := by
  have hidx_succ : i.succ.succAbove (i.predAbove i.succ) = i.castSucc := by
    rw [Fin.predAbove_succ_self, Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
  have hobj : ∀ k : Fin (n + 2),
      (((nerve C).σ i ((nerve C).δ i.succ F) : ComposableArrows C (n + 1))).obj k = F.obj k := by
    intro k; change F.obj (i.succ.succAbove (i.predAbove k)) = F.obj k
    by_cases hk : k = i.succ
    · subst hk; exact (congrArg F.obj hidx_succ).trans h
    · exact congrArg F.obj (succAbove_succ_predAbove i k hk)
  refine ComposableArrows.ext (F := (nerve C).σ i ((nerve C).δ i.succ F)) (G := F)
    hobj (fun m hm ↦ ?_)
  have hm' : m < n + 1 := hm
  let k₀ : Fin (n + 2) := ⟨m, by omega⟩
  let k₁ : Fin (n + 2) := ⟨m + 1, by omega⟩
  by_cases hm_eq : m = i.val
  · subst hm_eq
    have hp₀ : i.succ.succAbove (i.predAbove i.castSucc) = i.castSucc := by
      rw [Fin.predAbove_castSucc_self, Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
    refine (finFunctor_map_eq F _ (𝟙 i.castSucc) hp₀ hidx_succ).trans ?_
    rw [F.map_id, hmap]; simp only [Category.id_comp, eqToHom_trans]; rfl
  · by_cases hm_succ : m = i.val + 1
    · have hk₀ : k₀ = i.succ := Fin.ext hm_succ
      have hk₁_ne : k₁ ≠ i.succ := fun hc ↦ by
        have := congrArg Fin.val hc; simp [k₁, hm_succ] at this
      have hp₀ : i.succ.succAbove (i.predAbove k₀) = i.castSucc := by rw [hk₀, hidx_succ]
      have hp₁ := succAbove_succ_predAbove i k₁ hk₁_ne
      have hle₁ : i.succ ≤ k₁ := by rw [Fin.le_iff_val_le_val]; simp [k₁, hm_succ]
      refine (finFunctor_map_eq F _ (homOfLE (i.castSucc_le_succ.trans hle₁)) hp₀ hp₁).trans ?_
      have hcomp : F.map (homOfLE (i.castSucc_le_succ.trans hle₁)) =
          F.map' i.val (i.val + 1) ≫ F.map (homOfLE hle₁) := F.map_comp _ _
      have hrhs : F.map' m (m + 1) =
          eqToHom (congrArg F.obj hk₀) ≫ F.map (homOfLE hle₁) ≫ eqToHom rfl :=
        finFunctor_map_eq F _ (homOfLE hle₁) hk₀ rfl
      rw [hcomp, hmap, hrhs]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]; rfl
    · have hk₀_ne : k₀ ≠ i.succ := fun hc ↦ hm_succ (congrArg Fin.val hc)
      have hk₁_ne : k₁ ≠ i.succ := fun hc ↦ hm_eq (by
        have := congrArg Fin.val hc; simp [k₁] at this; omega)
      exact (finFunctor_map_eq F _ _ (succAbove_succ_predAbove i k₀ hk₀_ne)
        (succAbove_succ_predAbove i k₁ hk₁_ne)).trans rfl

/-- An $(n + 1)$-simplex of `nerve C` belongs to `(nerve C).degenerate (n + 1)` if and only if at
least one of its step arrows is an identity morphism (`HasIdentityStep`). -/
theorem mem_nerve_degenerate_iff_hasIdentityStep {C : Type u} [Category.{v} C] {n : ℕ}
    (σ : (nerve C) _⦋n + 1⦌) :
    σ ∈ (nerve C).degenerate (n + 1) ↔ HasIdentityStep σ := by
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, hasIdentityStep_iff]
  refine exists_congr (fun i ↦ ⟨?_, fun ⟨h, hmap⟩ ↦
    ⟨(nerve C).δ i.succ σ, eq_nerve_σ_δ_succ_of_id_step i σ h hmap⟩⟩)
  rintro ⟨τ, rfl⟩
  obtain ⟨h₀, h₁, hmap⟩ := nerve_σ_map_self i τ
  exact ⟨h₀.trans h₁.symm, hmap.trans (by simp [eqToHom_trans])⟩

end NerveSurgeryAndDegeneracy

section StandardSimplexSubcomplexesAndHorns

/-- The $m$-simplices of the standard $n$-simplex $\Delta[n]$ are in canonical bijection with
morphisms $[m] \to [n]$ in `SimplexCategory`. -/
def stdSimplexObjEquiv (n m : ℕ) : ((Δ[n] : SSet.{u}) _⦋m⦌) ≃ (⦋m⦌ ⟶ ⦋n⦌) :=
  SSet.stdSimplex.objEquiv

@[simp]
lemma stdSimplexObjEquiv_apply (n m : ℕ) (x : (Δ[n] : SSet.{u}) _⦋m⦌) :
    stdSimplexObjEquiv.{u} n m x = SSet.stdSimplex.objEquiv x := by rfl

@[simp]
lemma stdSimplexObjEquiv_symm_apply (n m : ℕ) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (stdSimplexObjEquiv.{u} n m).symm f = SSet.stdSimplex.objEquiv.symm f := by rfl

/-- By the Yoneda lemma, morphisms $\Delta[n] \to X$ in `SSet` are in canonical bijection with
$n$-simplices $X_n$. -/
def stdSimplexYonedaEquiv (X : SSet.{u}) (n : ℕ) : (Δ[n] ⟶ X) ≃ X _⦋n⦌ :=
  SSet.yonedaEquiv

@[simp]
lemma stdSimplexYonedaEquiv_apply (X : SSet.{u}) (n : ℕ) (f : Δ[n] ⟶ X) :
    stdSimplexYonedaEquiv X n f = SSet.yonedaEquiv f := by rfl

@[simp]
lemma stdSimplexYonedaEquiv_symm_apply (X : SSet.{u}) (n : ℕ) (x : X _⦋n⦌) :
    (stdSimplexYonedaEquiv X n).symm x = SSet.yonedaEquiv.symm x := by rfl

/-- The standard $0$-simplex $\Delta[0]$ sends every $[m] \in \Delta^{\mathrm{op}}$ to a
singleton type. -/
@[instance_reducible]
def stdSimplexZeroUnique (m : ℕ) : Unique ((Δ[0] : SSet.{u}) _⦋m⦌) :=
  SSet.stdSimplex.objEquiv.unique

/-- A levelwise family of subsets $T_n \subseteq S_n$ of a simplicial set $S$ is *face-and-
degeneracy closed* if every face map $d_i : S_{n+1} \to S_n$ maps $T_{n+1}$ into $T_n$ and every
degeneracy map $s_i : S_n \to S_{n+1}$ maps $T_n$ into $T_{n+1}$. -/
def IsFaceDegeneracyClosed {S : SSet.{u}} (T : ∀ n : ℕ, Set (S _⦋n⦌)) : Prop :=
  (∀ (n : ℕ) (i : Fin (n + 2)) {x : S _⦋n + 1⦌}, x ∈ T (n + 1) → S.δ i x ∈ T n) ∧
    (∀ (n : ℕ) (i : Fin (n + 1)) {x : S _⦋n⦌}, x ∈ T n → S.σ i x ∈ T (n + 1))

lemma isFaceDegeneracyClosed_def {S : SSet.{u}} (T : ∀ n : ℕ, Set (S _⦋n⦌)) :
    IsFaceDegeneracyClosed T =
      ((∀ (n : ℕ) (i : Fin (n + 2)) {x : S _⦋n + 1⦌}, x ∈ T (n + 1) → S.δ i x ∈ T n) ∧
        (∀ (n : ℕ) (i : Fin (n + 1)) {x : S _⦋n⦌}, x ∈ T n → S.σ i x ∈ T (n + 1))) := by rfl

@[simp]
lemma isFaceDegeneracyClosed_iff {S : SSet.{u}} {T : ∀ n : ℕ, Set (S _⦋n⦌)} :
    IsFaceDegeneracyClosed T ↔
      (∀ (n : ℕ) (i : Fin (n + 2)) {x : S _⦋n + 1⦌}, x ∈ T (n + 1) → S.δ i x ∈ T n) ∧
        (∀ (n : ℕ) (i : Fin (n + 1)) {x : S _⦋n⦌}, x ∈ T n → S.σ i x ∈ T (n + 1)) := by rfl

private lemma map_mem_of_isFaceDegeneracyClosed {S : SSet.{u}} {T : ∀ n : ℕ, Set (S _⦋n⦌)}
    (hT : IsFaceDegeneracyClosed T) :
    ∀ (k m n : ℕ), m + n = k → ∀ (θ : ⦋m⦌ ⟶ ⦋n⦌) {x : S _⦋n⦌},
      x ∈ T n → S.map θ.op x ∈ T m := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m n hmn θ x hx
    by_cases hinj : Function.Injective θ.toOrderHom
    · by_cases hsurj : Function.Surjective θ.toOrderHom
      · have hiso : IsIso θ := SimplexCategory.isIso_of_bijective ⟨hinj, hsurj⟩
        have hlen : m = n := SimplexCategory.eq_of_isIso θ
        subst hlen; rw [SimplexCategory.eq_id_of_isIso θ, op_id, S.map_id]; exact hx
      · obtain _ | n' := n
        · exfalso; apply hsurj; intro y; refine ⟨0, Fin.ext ?_⟩
          have h0 := (θ.toOrderHom 0).isLt; have hy := y.isLt
          simp only [SimplexCategory.len_mk] at h0 hy; omega
        · obtain ⟨i, θ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ hsurj
          rw [op_comp, S.map_comp, types_comp_apply]
          exact ih (m + n') (by omega) m n' rfl θ' (hT.1 n' i hx)
    · obtain _ | m' := m
      · exfalso; apply hinj; intro a b _; apply Fin.ext
        have ha := a.isLt; have hb := b.isLt
        simp only [SimplexCategory.len_mk] at ha hb; omega
      · obtain ⟨i, θ', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hinj
        rw [op_comp, S.map_comp, types_comp_apply]
        exact hT.2 m' i (ih (m' + n) (by omega) m' n rfl θ' hx)

/-- A levelwise subset family $T_n \subseteq S_n$ defines a unique simplicial subset
(`SSet.Subcomplex S`) with degree-$n$ simplices $T_n$ if and only if $T$ is closed under all face
and degeneracy operators. -/
theorem existsUnique_subcomplex_iff_isFaceDegeneracyClosed {S : SSet.{u}}
    (T : ∀ n : ℕ, Set (S _⦋n⦌)) :
    (∃! A : S.Subcomplex, ∀ n : ℕ, A.obj (op ⦋n⦌) = T n) ↔ IsFaceDegeneracyClosed T := by
  refine ⟨?_, fun hT ↦ ⟨{
      obj := fun U ↦ T U.unop.len
      map := fun {U V} f x hx ↦
        map_mem_of_isFaceDegeneracyClosed hT (V.unop.len + U.unop.len) V.unop.len U.unop.len rfl
          f.unop hx },
    fun _ ↦ rfl, fun B hB ↦ by ext U x; exact Set.ext_iff.mp (hB U.unop.len) x⟩⟩
  rintro ⟨A, hA, -⟩
  exact ⟨fun n i x hx ↦ by rw [← hA n]; exact A.map (SimplexCategory.δ i).op (by rwa [hA (n + 1)]),
    fun n i x hx ↦ by rw [← hA (n + 1)]; exact A.map (SimplexCategory.σ i).op (by rwa [hA n])⟩

/-- An $m$-simplex $\alpha : [m] \to [n]$ of $\Delta[n]$ lies in the boundary subcomplex
$\partial \Delta[n]$ if and only if $\alpha$ is not surjective. -/
theorem mem_boundary_iff_not_surjective (n m : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) :
    SSet.stdSimplex.objEquiv.{u}.symm α ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) ↔
      ¬ Function.Surjective α.toOrderHom := by
  rw [SSet.mem_boundary_iff_notMem_range]
  simp only [Function.Surjective, Set.mem_range, not_forall, not_exists]; rfl

/-- An $m$-simplex $\alpha : [m] \to [n]$ of $\Delta[n]$ lies in the horn subcomplex
$\Lambda[n, i]$ if and only if $[n] \not\subseteq \alpha([m]) \cup \{i\}$ (equivalently
$\mathrm{range}(\alpha) \cup \{i\} \ne \mathrm{univ}$). -/
theorem mem_horn_iff_univ_not_subset (n m : ℕ) (i : Fin (n + 1)) (α : ⦋m⦌ ⟶ ⦋n⦌) :
    (SSet.stdSimplex.objEquiv.{u}.symm α ∈
        (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) ↔
      ¬ (Set.univ ⊆ Set.range α.toOrderHom ∪ {i})) ∧
    (SSet.stdSimplex.objEquiv.{u}.symm α ∈
        (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) ↔
      Set.range α.toOrderHom ∪ {i} ≠ Set.univ) := by
  have hmem : SSet.stdSimplex.objEquiv.{u}.symm α ∈
      (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) ↔
      Set.range α.toOrderHom ∪ {i} ≠ Set.univ := by rw [SSet.mem_horn_iff]; rfl
  exact ⟨by rw [hmem, Set.univ_subset_iff], hmem⟩

/-- Every horn $\Lambda[n, i]$ is contained in the boundary $\partial \Delta[n]$, omits the
nondegenerate interior $\mathrm{id}_{[n]}$ and the $i$-th codimension-$1$ face $\delta_i$, and
contains every other codimension-$1$ face $\delta_j$ ($j \ne i$). -/
theorem horn_le_boundary_and_faces (n : ℕ) (i : Fin (n + 2)) :
    (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex) ≤ ∂Δ[n + 1] ∧
      SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋n + 1⦌) ∉
        (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋n + 1⦌) ∧
      SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ i) ∉
        (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋n⦌) ∧
      ∀ (j : Fin (n + 2)), j ≠ i →
        SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ j) ∈
          (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋n⦌) := by
  refine ⟨?_, SSet.objEquiv_symm_notMem_horn_of_isIso i (𝟙 ⦋n + 1⦌),
    by rw [SSet.objEquiv_symm_δ_notMem_horn_iff],
    fun j hj ↦ by rwa [SSet.objEquiv_symm_δ_mem_horn_iff]⟩
  rw [SSet.horn_eq_iSup, iSup_le_iff]; exact fun j ↦ SSet.face_singleton_compl_le_boundary j.1

end StandardSimplexSubcomplexesAndHorns

section CausalInterventionHornFilling

private lemma mk₁_inj {C : Type u} [Category.{v} C] {X Y : C} {f g : X ⟶ Y}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) : f = g := by
  simpa using Functor.congr_hom h (homOfLE (by decide : (0 : Fin 2) ≤ 1))

private lemma horn2_ext_yoneda {C : Type u} [Category.{v} C] (i : Fin 3)
    (σ₀ : (Λ[2, i] : SSet.{max u v}) ⟶ nerve C) (s : (nerve C) _⦋2⦌) :
    Λ[2, i].ι ≫ SSet.yonedaEquiv.symm s = σ₀ ↔
      ∀ (j : Fin 3) (hj : j ≠ i),
        (nerve C).δ j s = SSet.yonedaEquiv (SSet.horn.ι i j hj ≫ σ₀) := by
  refine ⟨fun h j hj ↦ ?_, fun h ↦ SSet.horn.hom_ext' (fun j hj ↦ SSet.yonedaEquiv.injective ?_)⟩
  · simpa only [← Category.assoc, SSet.horn.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply] using congrArg (fun φ ↦ SSet.yonedaEquiv (SSet.horn.ι i j hj ≫ φ)) h
  · simpa only [← Category.assoc, SSet.horn.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply] using h j hj

/-- For any category $C$, every inner $2$-horn $\sigma_0 : \Lambda[2, 1] \to \mathrm{nerve}(C)$
admits a unique $2$-simplex filler $\sigma : \Delta[2] \to \mathrm{nerve}(C)$ extending $\sigma_0$
by categorical composition of the two spine edges. -/
theorem nerve_innerHorn2_existsUnique_filler {C : Type u} [Category.{v} C]
    (σ₀ : (Λ[2, 1] : SSet.{max u v}) ⟶ nerve C) :
    ∃! σ : Δ[2] ⟶ nerve C, Λ[2, 1].ι ≫ σ = σ₀ := by
  let e₂ : ComposableArrows C 1 := SSet.yonedaEquiv (SSet.horn₂₁.ι₀₁ ≫ σ₀)
  let e₀ : ComposableArrows C 1 := SSet.yonedaEquiv (SSet.horn₂₁.ι₁₂ ≫ σ₀)
  have hglue : (nerve C).δ 0 e₂ = (nerve C).δ 1 e₀ := by
    simpa only [Category.assoc, SSet.stdSimplex.yonedaEquiv_δ_comp] using
      congrArg (fun φ ↦ SSet.yonedaEquiv (φ ≫ σ₀)) SSet.horn₂₁.isPushout.w
  have hmid : e₂.obj 1 = e₀.obj 0 := congrArg (fun v : ComposableArrows C 0 ↦ v.obj 0) hglue
  let s : (nerve C) _⦋2⦌ := ComposableArrows.mk₂ (e₂.map' 0 1) (eqToHom hmid ≫ e₀.map' 0 1)
  have hs : Λ[2, 1].ι ≫ SSet.yonedaEquiv.symm s = σ₀ := by
    rw [horn2_ext_yoneda]; intro j hj; fin_cases j
    · exact (nerve.δ₀_mk₂_eq (e₂.map' 0 1) (eqToHom hmid ≫ e₀.map' 0 1)).trans
        ((ComposableArrows.mk₁_eqToHom_comp hmid (e₀.map' 0 1)).trans (ComposableArrows.mk₁_hom e₀))
    · exact absurd rfl hj
    · exact (nerve.δ₂_mk₂_eq (e₂.map' 0 1) (eqToHom hmid ≫ e₀.map' 0 1)).trans
        (ComposableArrows.mk₁_hom e₂)
  refine ⟨SSet.yonedaEquiv.symm s, hs, fun σ' hσ' ↦ ?_⟩
  obtain ⟨s', rfl⟩ := SSet.yonedaEquiv.symm.surjective σ'
  congr 1; rw [horn2_ext_yoneda] at hσ' hs
  have hd₀ : ComposableArrows.mk₁ (s'.map' 1 2 (by decide) (by decide)) =
      ComposableArrows.mk₁ (s.map' 1 2 (by decide) (by decide)) :=
    (nerve.δ₂_zero s').symm.trans ((hσ' 0 (by decide)).trans
      ((hs 0 (by decide)).symm.trans (nerve.δ₂_zero s)))
  have hd₂ : ComposableArrows.mk₁ (s'.map' 0 1 (by decide) (by decide)) =
      ComposableArrows.mk₁ (s.map' 0 1 (by decide) (by decide)) :=
    (nerve.δ₂_two s').symm.trans ((hσ' 2 (by decide)).trans
      ((hs 2 (by decide)).symm.trans (nerve.δ₂_two s)))
  exact ComposableArrows.ext₂_of_arrow
    (by simpa using congrArg ComposableArrows.arrowEquiv hd₂)
    (by simpa using congrArg ComposableArrows.arrowEquiv hd₀)

private abbrev nerveSimplexHom {C : Type u} [Category.{v} C] {n : ℕ}
    (x : ComposableArrows C n) : (Δ[n] : SSet.{max u v}) ⟶ nerve C :=
  (SSet.yonedaEquiv (X := nerve C) (n := ⦋n⦌)).symm x

private lemma yonedaEquiv_nerveSimplexHom {C : Type u} [Category.{v} C] {n : ℕ}
    (x : ComposableArrows C n) :
    SSet.yonedaEquiv (nerveSimplexHom x) = x :=
  (SSet.yonedaEquiv (X := nerve C) (n := ⦋n⦌)).apply_symm_apply x

private lemma δ_nerveSimplexHom_eq {C : Type u} [Category.{v} C]
    (e₁ e₂ : ComposableArrows C 1) (i : Fin 2)
    (h : (((nerve C).δ i e₁ : ComposableArrows C 0)).obj 0 =
      (((nerve C).δ i e₂ : ComposableArrows C 0)).obj 0) :
    SSet.stdSimplex.δ i ≫ nerveSimplexHom e₁ = SSet.stdSimplex.δ i ≫ nerveSimplexHom e₂ :=
  (SSet.stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 0) e₁ i).trans
    ((congrArg (fun v : ComposableArrows C 0 ↦ nerveSimplexHom v)
        (ComposableArrows.ext₀ (F := (nerve C).δ i e₁) (G := (nerve C).δ i e₂) h)).trans
      (SSet.stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 0) e₂ i).symm)

/-- The outer $2$-horn $\Lambda[2, 2] \to \mathrm{nerve}(C)$ determined by two cospanning morphisms
$f_{02} : B \to C_{\mathrm{node}}$ (along `{0, 2}`) and $f_{12} : A \to C_{\mathrm{node}}$ (along
`{1, 2}`), matching `B ↦ 0`, `A ↦ 1`, `C ↦ 2` after intervening on `A` to remove `0 ⟶ 1`. -/
noncomputable def outerHorn22 {C : Type u} [Category.{v} C] {B A CNode : C}
    (f₀₂ : B ⟶ CNode) (f₁₂ : A ⟶ CNode) :
    (Λ[2, 2] : SSet.{max u v}) ⟶ nerve C :=
  SSet.horn₂₂.isPushout.desc
    (nerveSimplexHom (ComposableArrows.mk₁ f₀₂)) (nerveSimplexHom (ComposableArrows.mk₁ f₁₂))
    (δ_nerveSimplexHom_eq _ _ 0 rfl)

@[simp]
lemma ι₀₂_outerHorn22 {C : Type u} [Category.{v} C] {B A CNode : C}
    (f₀₂ : B ⟶ CNode) (f₁₂ : A ⟶ CNode) :
    SSet.horn₂₂.ι₀₂ ≫ outerHorn22 f₀₂ f₁₂ =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f₀₂) := by
  exact SSet.horn₂₂.isPushout.inl_desc _ _ _

@[simp]
lemma ι₁₂_outerHorn22 {C : Type u} [Category.{v} C] {B A CNode : C}
    (f₀₂ : B ⟶ CNode) (f₁₂ : A ⟶ CNode) :
    SSet.horn₂₂.ι₁₂ ≫ outerHorn22 f₀₂ f₁₂ =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f₁₂) := by
  exact SSet.horn₂₂.isPushout.inr_desc _ _ _

/-- An outer $2$-horn `outerHorn22 f₀₂ f₁₂ : Λ[2, 2] ⟶ nerve C` admits a $2$-simplex filler
$\sigma : \Delta[2] \to \mathrm{nerve}(C)$ if and only if $f_{02} : B \to C_{\mathrm{node}}$
factors through $f_{12} : A \to C_{\mathrm{node}}$ via some morphism $g : B \to A$. -/
theorem exists_filler_outerHorn22_iff {C : Type u} [Category.{v} C] {B A CNode : C}
    (f₀₂ : B ⟶ CNode) (f₁₂ : A ⟶ CNode) :
    (∃ σ : Δ[2] ⟶ nerve C, Λ[2, 2].ι ≫ σ = outerHorn22 f₀₂ f₁₂) ↔
      ∃ g : B ⟶ A, g ≫ f₁₂ = f₀₂ := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective σ; rw [horn2_ext_yoneda] at hσ
    have hd₀_raw : (nerve C).δ 0 s = ComposableArrows.mk₁ f₁₂ :=
      (hσ 0 (by decide)).trans ((congrArg SSet.yonedaEquiv (ι₁₂_outerHorn22 f₀₂ f₁₂)).trans
        (yonedaEquiv_nerveSimplexHom (ComposableArrows.mk₁ f₁₂)))
    have hd₁_raw : (nerve C).δ 1 s = ComposableArrows.mk₁ f₀₂ :=
      (hσ 1 (by decide)).trans ((congrArg SSet.yonedaEquiv (ι₀₂_outerHorn22 f₀₂ f₁₂)).trans
        (yonedaEquiv_nerveSimplexHom (ComposableArrows.mk₁ f₀₂)))
    obtain ⟨X₀, X₁, X₂, g₀, g₁, hs_eq⟩ := ComposableArrows.mk₂_surjective s
    have hd₀ : ComposableArrows.mk₁ g₁ = ComposableArrows.mk₁ f₁₂ :=
      (nerve.δ₀_mk₂_eq g₀ g₁).symm.trans ((congrArg ((nerve C).δ 0) hs_eq.symm).trans hd₀_raw)
    have hd₁ : ComposableArrows.mk₁ (g₀ ≫ g₁) = ComposableArrows.mk₁ f₀₂ :=
      (nerve.δ₁_mk₂_eq g₀ g₁).symm.trans ((congrArg ((nerve C).δ 1) hs_eq.symm).trans hd₁_raw)
    have hX₀ : X₀ = B := congrArg (fun e : ComposableArrows C 1 ↦ e.obj 0) hd₁
    have hX₁ : X₁ = A := congrArg (fun e : ComposableArrows C 1 ↦ e.obj 0) hd₀
    have hX₂ : X₂ = CNode := congrArg (fun e : ComposableArrows C 1 ↦ e.obj 1) hd₀
    subst hX₀ hX₁ hX₂
    exact ⟨g₀, by rw [← mk₁_inj hd₀]; exact mk₁_inj hd₁⟩
  · rintro ⟨g, hg⟩
    refine ⟨SSet.yonedaEquiv.symm (ComposableArrows.mk₂ g f₁₂),
      (horn2_ext_yoneda _ _ _).mpr (fun j hj ↦ ?_)⟩
    fin_cases j
    · exact (nerve.δ₀_mk₂_eq g f₁₂).trans
        ((yonedaEquiv_nerveSimplexHom (ComposableArrows.mk₁ f₁₂)).symm.trans
          (congrArg SSet.yonedaEquiv (ι₁₂_outerHorn22 f₀₂ f₁₂)).symm)
    · exact (nerve.δ₁_mk₂_eq g f₁₂).trans ((congrArg ComposableArrows.mk₁ hg).trans
        ((yonedaEquiv_nerveSimplexHom (ComposableArrows.mk₁ f₀₂)).symm.trans
          (congrArg SSet.yonedaEquiv (ι₀₂_outerHorn22 f₀₂ f₁₂)).symm))
    · exact absurd rfl hj

/-- The outer $2$-horn $\Lambda[2, 0] \to \mathrm{nerve}(C)$ determined by two spanning morphisms
$f_{01} : B \to A$ (along `{0, 1}`) and $f_{02} : B \to C_{\mathrm{node}}$ (along `{0, 2}`). -/
noncomputable def outerHorn20 {C : Type u} [Category.{v} C] {B A CNode : C}
    (f₀₁ : B ⟶ A) (f₀₂ : B ⟶ CNode) :
    (Λ[2, 0] : SSet.{max u v}) ⟶ nerve C :=
  SSet.horn₂₀.isPushout.desc
    (nerveSimplexHom (ComposableArrows.mk₁ f₀₁)) (nerveSimplexHom (ComposableArrows.mk₁ f₀₂))
    (δ_nerveSimplexHom_eq _ _ 1 rfl)

@[simp]
lemma ι₀₁_outerHorn20 {C : Type u} [Category.{v} C] {B A CNode : C}
    (f₀₁ : B ⟶ A) (f₀₂ : B ⟶ CNode) :
    SSet.horn₂₀.ι₀₁ ≫ outerHorn20 f₀₁ f₀₂ =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f₀₁) := by
  exact SSet.horn₂₀.isPushout.inl_desc _ _ _

@[simp]
lemma ι₀₂_outerHorn20 {C : Type u} [Category.{v} C] {B A CNode : C}
    (f₀₁ : B ⟶ A) (f₀₂ : B ⟶ CNode) :
    SSet.horn₂₀.ι₀₂ ≫ outerHorn20 f₀₁ f₀₂ =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f₀₂) := by
  exact SSet.horn₂₀.isPushout.inr_desc _ _ _

/-- An outer $2$-horn `outerHorn20 f₀₁ f₀₂ : Λ[2, 0] ⟶ nerve C` admits a $2$-simplex filler
$\sigma : \Delta[2] \to \mathrm{nerve}(C)$ if and only if $f_{02} : B \to C_{\mathrm{node}}$
factors through $f_{01} : B \to A$ via some morphism $g : A \to C_{\mathrm{node}}$. -/
theorem exists_filler_outerHorn20_iff {C : Type u} [Category.{v} C] {B A CNode : C}
    (f₀₁ : B ⟶ A) (f₀₂ : B ⟶ CNode) :
    (∃ σ : Δ[2] ⟶ nerve C, Λ[2, 0].ι ≫ σ = outerHorn20 f₀₁ f₀₂) ↔
      ∃ g : A ⟶ CNode, f₀₁ ≫ g = f₀₂ := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective σ; rw [horn2_ext_yoneda] at hσ
    have hd₁_raw : (nerve C).δ 1 s = ComposableArrows.mk₁ f₀₂ :=
      (hσ 1 (by decide)).trans ((congrArg SSet.yonedaEquiv (ι₀₂_outerHorn20 f₀₁ f₀₂)).trans
        (yonedaEquiv_nerveSimplexHom (ComposableArrows.mk₁ f₀₂)))
    have hd₂_raw : (nerve C).δ 2 s = ComposableArrows.mk₁ f₀₁ :=
      (hσ 2 (by decide)).trans ((congrArg SSet.yonedaEquiv (ι₀₁_outerHorn20 f₀₁ f₀₂)).trans
        (yonedaEquiv_nerveSimplexHom (ComposableArrows.mk₁ f₀₁)))
    obtain ⟨X₀, X₁, X₂, g₀, g₁, hs_eq⟩ := ComposableArrows.mk₂_surjective s
    have hd₁ : ComposableArrows.mk₁ (g₀ ≫ g₁) = ComposableArrows.mk₁ f₀₂ :=
      (nerve.δ₁_mk₂_eq g₀ g₁).symm.trans ((congrArg ((nerve C).δ 1) hs_eq.symm).trans hd₁_raw)
    have hd₂ : ComposableArrows.mk₁ g₀ = ComposableArrows.mk₁ f₀₁ :=
      (nerve.δ₂_mk₂_eq g₀ g₁).symm.trans ((congrArg ((nerve C).δ 2) hs_eq.symm).trans hd₂_raw)
    have hX₀ : X₀ = B := congrArg (fun e : ComposableArrows C 1 ↦ e.obj 0) hd₂
    have hX₁ : X₁ = A := congrArg (fun e : ComposableArrows C 1 ↦ e.obj 1) hd₂
    have hX₂ : X₂ = CNode := congrArg (fun e : ComposableArrows C 1 ↦ e.obj 1) hd₁
    subst hX₀ hX₁ hX₂
    exact ⟨g₁, by rw [← mk₁_inj hd₂]; exact mk₁_inj hd₁⟩
  · rintro ⟨g, hg⟩
    refine ⟨SSet.yonedaEquiv.symm (ComposableArrows.mk₂ f₀₁ g),
      (horn2_ext_yoneda _ _ _).mpr (fun j hj ↦ ?_)⟩
    fin_cases j
    · exact absurd rfl hj
    · exact (nerve.δ₁_mk₂_eq f₀₁ g).trans ((congrArg ComposableArrows.mk₁ hg).trans
        ((yonedaEquiv_nerveSimplexHom (ComposableArrows.mk₁ f₀₂)).symm.trans
          (congrArg SSet.yonedaEquiv (ι₀₂_outerHorn20 f₀₁ f₀₂)).symm))
    · exact (nerve.δ₂_mk₂_eq f₀₁ g).trans
        ((yonedaEquiv_nerveSimplexHom (ComposableArrows.mk₁ f₀₁)).symm.trans
          (congrArg SSet.yonedaEquiv (ι₀₁_outerHorn20 f₀₁ f₀₂)).symm)

/-- Three-node post-intervention collider poset $B \to C \leftarrow A$ obtained after intervening
on node $A$ to remove the backdoor arrow $B \to A$. -/
inductive IntervenedColliderPoset : Type
  /-- Confounder vertex $B$ (mapped to $0$). -/
  | nodeB
  /-- Intervened treatment vertex $A$ (mapped to $1$). -/
  | nodeA
  /-- Outcome vertex $C$ (mapped to $2$). -/
  | nodeC
  deriving DecidableEq

/-- Partial-order (and hence small-category) structure on `IntervenedColliderPoset` generated by
`nodeB ≤ nodeC` and `nodeA ≤ nodeC`, with `nodeB` and `nodeA` incomparable. -/
instance instPartialOrderIntervenedColliderPoset : PartialOrder IntervenedColliderPoset where
  le x y := x = y ∨ (x = .nodeB ∧ y = .nodeC) ∨ (x = .nodeA ∧ y = .nodeC)
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> rcases z with _ | _ | _ <;> simp_all
  le_antisymm x y hxy hyx := by
    rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> simp_all

/-- Three-node fork poset $A \leftarrow B \to C$ with arrows out of $B$ and no mediating arrow
$A \to C$. -/
inductive CausalForkPoset : Type
  /-- Common-cause vertex $B$ (mapped to $0$). -/
  | nodeB
  /-- Left child vertex $A$ (mapped to $1$). -/
  | nodeA
  /-- Right child vertex $C$ (mapped to $2$). -/
  | nodeC
  deriving DecidableEq

/-- Partial-order (and hence small-category) structure on `CausalForkPoset` generated by
`nodeB ≤ nodeA` and `nodeB ≤ nodeC`, with `nodeA` and `nodeC` incomparable. -/
instance instPartialOrderCausalForkPoset : PartialOrder CausalForkPoset where
  le x y := x = y ∨ (x = .nodeB ∧ y = .nodeA) ∨ (x = .nodeB ∧ y = .nodeC)
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> rcases z with _ | _ | _ <;> simp_all
  le_antisymm x y hxy hyx := by
    rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> simp_all

/-- In the transitive three-object causal chain `Fin 3` ($0 \to 1 \to 2$), both outer $2$-horns
`Λ[2, 2]` and `Λ[2, 0]` admit $2$-simplex fillers, whereas `Λ[2, 2]` has no filler in
`nerve IntervenedColliderPoset` and `Λ[2, 0]` has no filler in `nerve CausalForkPoset`. -/
theorem outerHorn2_solvable_and_unsolvable_examples :
    (∃ σ : Δ[2] ⟶ nerve (Fin 3),
      Λ[2, 2].ι ≫ σ =
        outerHorn22 (homOfLE (by decide : (0 : Fin 3) ≤ 2))
          (homOfLE (by decide : (1 : Fin 3) ≤ 2))) ∧
    (∃ σ : Δ[2] ⟶ nerve (Fin 3),
      Λ[2, 0].ι ≫ σ =
        outerHorn20 (homOfLE (by decide : (0 : Fin 3) ≤ 1))
          (homOfLE (by decide : (0 : Fin 3) ≤ 2))) ∧
    (¬ ∃ σ : Δ[2] ⟶ nerve IntervenedColliderPoset,
      Λ[2, 2].ι ≫ σ =
        outerHorn22
          (homOfLE (Or.inr (Or.inl ⟨rfl, rfl⟩)) :
            IntervenedColliderPoset.nodeB ⟶ IntervenedColliderPoset.nodeC)
          (homOfLE (Or.inr (Or.inr ⟨rfl, rfl⟩)) :
            IntervenedColliderPoset.nodeA ⟶ IntervenedColliderPoset.nodeC)) ∧
    (¬ ∃ σ : Δ[2] ⟶ nerve CausalForkPoset,
      Λ[2, 0].ι ≫ σ =
        outerHorn20
          (homOfLE (Or.inr (Or.inl ⟨rfl, rfl⟩)) :
            CausalForkPoset.nodeB ⟶ CausalForkPoset.nodeA)
          (homOfLE (Or.inr (Or.inr ⟨rfl, rfl⟩)) :
            CausalForkPoset.nodeB ⟶ CausalForkPoset.nodeC)) := by
  refine ⟨(exists_filler_outerHorn22_iff _ _).mpr ⟨homOfLE (by decide : (0 : Fin 3) ≤ 1), rfl⟩,
    (exists_filler_outerHorn20_iff _ _).mpr ⟨homOfLE (by decide : (1 : Fin 3) ≤ 2), rfl⟩,
    ?_, ?_⟩
  · rw [exists_filler_outerHorn22_iff]; rintro ⟨g, -⟩
    have hle : IntervenedColliderPoset.nodeB ≤ IntervenedColliderPoset.nodeA := leOfHom g
    change IntervenedColliderPoset.nodeB = .nodeA ∨ _ at hle; simp at hle
  · rw [exists_filler_outerHorn20_iff]; rintro ⟨g, -⟩
    have hle : CausalForkPoset.nodeA ≤ CausalForkPoset.nodeC := leOfHom g
    change CausalForkPoset.nodeA = .nodeC ∨ _ at hle; simp at hle

end CausalInterventionHornFilling

end Papers.arxiv_2212_08981
