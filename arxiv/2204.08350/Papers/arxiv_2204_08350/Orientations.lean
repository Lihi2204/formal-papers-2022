module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddie Nijholt, Lee DeVille, "Dynamical
   systems defined on simplicial complexes: symmetries, conjugacies, and invariant subspaces",
   arXiv:2204.08350, https://arxiv.org/abs/2204.08350, DOI: https://doi.org/10.1063/5.0093842.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08350.Equivalences
public import Papers.arxiv_2204_08350.Realization
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Fin

/-!
# Vertex Relabellings and Simplicial Orientation Conjugacies

Formalization of vertex relabellings, simplex orientation signs, diagonal sign operators,
coordinate parity characterizations of maps commuting with diagonal sign matrices, boundary and
coupling conjugacies under vertex relabelling, independence of degree-zero vertex couplings from
relabelling-induced edge orientations, and concrete calculations on the diamond simplicial complex
(`arXiv:2204.08350v1`, Section 5), proved under standard Lean axioms.

## Main declarations

- **Simplex sorting permutations and orientation signs**:
  `simplexSortPerm`, `simplexSortPerm_apply`, `simplexSortPerm_unique`, `simplexSign`,
  `simplexSign_eq_neg_one_pow_inversions`.
- **Diagonal sign operators and coordinate parity**:
  `diagSignOp`, `IsComponentwiseOddMap.commute_diagSignOp`, `coordSignFlip`,
  `commute_diagSignOp_iff_odd_self_even_other`, `relabelSignMap`, `relabelSignEquiv`,
  `relabelSignPrevMap`, `adjoint_relabelSignMap`, `relabelSignMap_zero`.
- **Relabelled boundary maps and coupling conjugacies**:
  `relabelledBoundaryUp`, `relabelledBoundaryDown`, `relabelledUpCoupling`,
  `relabelledDownCoupling`, `relabelledSimplicialCoupling`, `simplexSign_erase_identity`,
  `boundaryUp_comp_relabelSignMap`, `relabelSignMap_comp_boundaryUp`,
  `relabelSignMap_comp_upCoupling`, `relabelSignMap_comp_downCoupling`,
  `areLinearlyConjugate_upCoupling_relabelledUpCoupling`,
  `areLinearlyConjugate_downCoupling_relabelledDownCoupling`,
  `relabelledUpCoupling_zero_eq_upCoupling`, `relabelled_vertexLaplacian_eq`,
  `upCoupling_comp_relabelSignMap_of_commute`, `downCoupling_comp_relabelSignMap_of_commute`.
- **Diamond and single-triangle relabelling examples**:
  `diamondRelabelPerm`, `upCoupling_diamond_edges_coords`,
  `relabelledUpCoupling_diamond_edges_coords`, `relabelledUpCoupling_diamond_invariant_e4_eq_e5`,
  `upCoupling_diamond_not_invariant_e4_eq_e5`, `downCoupling_diamond_triangles_comparison`,
  `diamond_relabel_conjugacy_check`, `fin8TriangleComplex`, `fin8RelabelPerm`,
  `boundaryUp_fin8Triangle_relabelling`.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_08350

open AbstractSimplicialComplex
open scoped InnerProductSpace

universe u

/-! ### 1. Simplex orientation signs, diagonal sign operators, and coordinate parity -/

section OrientationSigns
variable {ι : Type*} [LinearOrder ι]

private def finsetMapEquiv (A : Finset ι) (σ : Equiv.Perm ι) :
    ↥A ≃ ↥(A.map σ.toEmbedding) where
  toFun a := ⟨σ a.1, Finset.mem_map_of_mem _ a.2⟩
  invFun b := ⟨σ.symm b.1, by
    rcases Finset.mem_map.mp b.2 with ⟨a, ha, h⟩
    simpa [← h] using ha⟩
  left_inv a := Subtype.ext (σ.symm_apply_apply a.1)
  right_inv b := Subtype.ext (σ.apply_symm_apply b.1)

/-- Unique sorting permutation `τ` on `Fin A.card` such that `k ↦ σ (eA (τ k))` is strictly
increasing, where `eA = A.orderEmbOfFin rfl`. -/
def simplexSortPerm (A : Finset ι) (σ : Equiv.Perm ι) : Equiv.Perm (Fin A.card) :=
  ((A.orderIsoOfFin rfl).toEquiv.trans
    ((finsetMapEquiv A σ).trans
      ((A.map σ.toEmbedding).orderIsoOfFin (Finset.card_map _)).symm.toEquiv)).symm

/-- Fundamental sorting equation `σ (eA (simplexSortPerm A σ k)) = eσA k`. -/
@[simp, grind =] theorem simplexSortPerm_apply (A : Finset ι) (σ : Equiv.Perm ι)
    (k : Fin A.card) :
    σ ((A.orderEmbOfFin rfl) (simplexSortPerm A σ k)) =
      ((A.map σ.toEmbedding).orderEmbOfFin (Finset.card_map _)) k := by
  have h1 : (A.orderEmbOfFin rfl) (simplexSortPerm A σ k) =
      ((A.orderIsoOfFin rfl) (simplexSortPerm A σ k)).1 := rfl
  have h2 : ((A.orderIsoOfFin rfl) (simplexSortPerm A σ k)).1 =
      σ.symm (((A.map σ.toEmbedding).orderEmbOfFin (Finset.card_map _)) k) :=
    congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply _)
  rw [h1, h2, σ.apply_symm_apply]

/-- Uniqueness of `simplexSortPerm A σ`. -/
theorem simplexSortPerm_unique (A : Finset ι) (σ : Equiv.Perm ι) (τ : Equiv.Perm (Fin A.card))
    (hτ : ∀ k : Fin A.card,
      σ ((A.orderEmbOfFin rfl) (τ k)) =
        ((A.map σ.toEmbedding).orderEmbOfFin (Finset.card_map _)) k) :
    τ = simplexSortPerm A σ := by
  ext k
  have hk := (hτ k).trans (simplexSortPerm_apply A σ k).symm
  exact congrArg Fin.val ((A.orderEmbOfFin rfl).injective (σ.injective hk))

/-- If `σ` is strictly increasing on `A`, then `simplexSortPerm A σ = 1`. -/
theorem simplexSortPerm_of_strictMonoOn {A : Finset ι} {σ : Equiv.Perm ι}
    (hmono : StrictMonoOn σ (A : Set ι)) : simplexSortPerm A σ = 1 := by
  symm
  refine simplexSortPerm_unique A σ 1 fun k ↦ ?_
  have hsm : StrictMono (fun i : Fin A.card ↦ σ ((A.orderEmbOfFin rfl) i)) := fun a b hab ↦
    hmono (Finset.orderEmbOfFin_mem A rfl a) (Finset.orderEmbOfFin_mem A rfl b)
      ((A.orderEmbOfFin rfl).strictMono hab)
  have hmem : ∀ i : Fin A.card, σ ((A.orderEmbOfFin rfl) i) ∈ A.map σ.toEmbedding := fun i ↦
    Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem A rfl i)
  exact congrFun (Finset.orderEmbOfFin_unique (Finset.card_map _) hmem hsm) k

/-- The identity permutation induces the trivial sorting permutation. -/
@[simp, grind =] theorem simplexSortPerm_one (A : Finset ι) : simplexSortPerm A 1 = 1 :=
  simplexSortPerm_of_strictMonoOn fun _ _ _ _ h ↦ h

/-- Any finite set of cardinality at most `1` has trivial sorting permutation. -/
theorem simplexSortPerm_of_card_le_one {A : Finset ι} (hA : A.card ≤ 1) (σ : Equiv.Perm ι) :
    simplexSortPerm A σ = 1 := by
  have : Subsingleton (Fin A.card) := ⟨fun a b ↦ Fin.ext (by omega)⟩
  exact Subsingleton.elim _ _

/-- Orientation sign `\mathrm{sgn}(A, σ) ∈ {1, -1}` of a finite vertex set `A` under `σ`. -/
def simplexSign (A : Finset ι) (σ : Equiv.Perm ι) : ℤ :=
  (Equiv.Perm.sign (simplexSortPerm A σ) : ℤ)

/-- Definitional unfolding of `simplexSign`. -/
theorem simplexSign_def (A : Finset ι) (σ : Equiv.Perm ι) :
    simplexSign A σ = (Equiv.Perm.sign (simplexSortPerm A σ) : ℤ) := by rfl

/-- Every orientation sign equals `1` or `-1`. -/
theorem simplexSign_eq_one_or_neg_one (A : Finset ι) (σ : Equiv.Perm ι) :
    simplexSign A σ = 1 ∨ simplexSign A σ = -1 := by
  rw [simplexSign_def]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (simplexSortPerm A σ)) with h | h <;> simp [h]

/-- Squaring `simplexSign` yields `1`. -/
@[simp, grind =] theorem simplexSign_mul_self (A : Finset ι) (σ : Equiv.Perm ι) :
    simplexSign A σ * simplexSign A σ = 1 := by
  rcases simplexSign_eq_one_or_neg_one A σ with h | h <;> simp [h]

/-- Orientation signs are nonzero. -/
theorem simplexSign_ne_zero (A : Finset ι) (σ : Equiv.Perm ι) : simplexSign A σ ≠ 0 := by
  rcases simplexSign_eq_one_or_neg_one A σ with h | h <;> simp [h]

/-- Orientation sign of the identity permutation is `1`. -/
@[simp, grind =] theorem simplexSign_one (A : Finset ι) : simplexSign A 1 = 1 := by
  simp [simplexSign_def]

/-- Orientation sign on sets of cardinality at most `1` is `1`. -/
theorem simplexSign_of_card_le_one {A : Finset ι} (hA : A.card ≤ 1) (σ : Equiv.Perm ι) :
    simplexSign A σ = 1 := by
  simp [simplexSign_def, simplexSortPerm_of_card_le_one hA σ]

/-- Orientation sign on a singleton `{i}` is `1`. -/
@[simp, grind =] theorem simplexSign_singleton (i : ι) (σ : Equiv.Perm ι) :
    simplexSign {i} σ = 1 :=
  simplexSign_of_card_le_one (by simp) σ

/-- Orientation sign of a strictly increasing permutation on `A` is `1`. -/
theorem simplexSign_of_strictMonoOn {A : Finset ι} {σ : Equiv.Perm ι}
    (hmono : StrictMonoOn σ (A : Set ι)) : simplexSign A σ = 1 := by
  simp [simplexSign_def, simplexSortPerm_of_strictMonoOn hmono]

private theorem units_sign_fin_eq_signAux {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign τ = Equiv.Perm.signAux τ := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one => simp [Equiv.Perm.signAux_one]
  | swap_mul f x y hxy ih =>
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, ih,
      Equiv.Perm.signAux_mul, Equiv.Perm.signAux_swap hxy]

/-- Inversion-count formula
`\mathrm{sgn}(A, σ) = (-1)^{\#\{(i, j) ∈ A × A : i < j ∧ σ j < σ i\}}`. -/
theorem simplexSign_eq_neg_one_pow_inversions (A : Finset ι) (σ : Equiv.Perm ι) :
    simplexSign A σ =
      (-1 : ℤ) ^ ((A ×ˢ A).filter (fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1)).card := by
  let τ := simplexSortPerm A σ
  let eA := A.orderEmbOfFin rfl
  let eσA := (A.map σ.toEmbedding).orderEmbOfFin (Finset.card_map _)
  have hsign : simplexSign A σ =
      ∏ x ∈ Equiv.Perm.finPairsLT A.card, if τ x.1 ≤ τ x.2 then (-1 : ℤ) else 1 := by
    rw [simplexSign_def, units_sign_fin_eq_signAux, Equiv.Perm.signAux, Units.coe_prod]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    split_ifs <;> rfl
  have hprod : (∏ x ∈ Equiv.Perm.finPairsLT A.card, if τ x.1 ≤ τ x.2 then (-1 : ℤ) else 1) =
      (-1 : ℤ) ^ ((Equiv.Perm.finPairsLT A.card).filter (fun x ↦ τ x.1 ≤ τ x.2)).card := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [hsign, hprod]
  congr 1
  refine Finset.card_bij (fun x _ ↦ (eA (τ x.1), eA (τ x.2))) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Equiv.Perm.mem_finPairsLT] at hx
    rw [Finset.mem_filter, Finset.mem_product]
    have hlt : τ x.1 < τ x.2 := lt_of_le_of_ne hx.2 (τ.injective.ne hx.1.ne')
    refine ⟨⟨Finset.orderEmbOfFin_mem A rfl _, Finset.orderEmbOfFin_mem A rfl _⟩,
      eA.strictMono hlt, ?_⟩
    rw [simplexSortPerm_apply A σ x.1, simplexSortPerm_apply A σ x.2]
    exact eσA.strictMono hx.1
  · intro x₁ _ x₂ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Sigma.ext (τ.injective (eA.injective heq.1))
      (heq_of_eq (τ.injective (eA.injective heq.2)))
  · rintro ⟨p1, p2⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, hlt, hσlt⟩ := hp
    have hp1' : p1 ∈ Set.range eA := by rw [Finset.range_orderEmbOfFin A rfl]; exact hp1
    have hp2' : p2 ∈ Set.range eA := by rw [Finset.range_orderEmbOfFin A rfl]; exact hp2
    obtain ⟨u, rfl⟩ := hp1'
    obtain ⟨v, rfl⟩ := hp2'
    have huv : u < v := eA.strictMono.lt_iff_lt.mp hlt
    refine ⟨⟨τ.symm u, τ.symm v⟩, ?_, by simp [τ]⟩
    rw [Finset.mem_filter, Equiv.Perm.mem_finPairsLT]
    refine ⟨?_, by simp [τ, huv.le]⟩
    have hσu : eσA (τ.symm u) = σ (eA u) := by
      simpa [eA, eσA, τ] using (simplexSortPerm_apply A σ (τ.symm u)).symm
    have hσv : eσA (τ.symm v) = σ (eA v) := by
      simpa [eA, eσA, τ] using (simplexSortPerm_apply A σ (τ.symm v)).symm
    exact eσA.strictMono.lt_iff_lt.mp (by rw [hσu, hσv]; exact hσlt)

end OrientationSigns

section DiagSignAndParity

/-- Diagonal `{±1}` sign operator on `ℓ²(α; ℝ)` determined by `ε : α → ℤˣ`. -/
def diagSignOp {α : Type*} (ε : α → ℤˣ) :
    lp (fun _ : α ↦ ℝ) 2 →L[ℝ] lp (fun _ : α ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ (ε i : ℝ) * x i, x.2.mono' fun i ↦ by
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun i ↦ mul_add (ε i : ℝ) (x i) (y i))
      map_smul' := fun r x ↦ Subtype.ext (funext fun i ↦ mul_left_comm (ε i : ℝ) r (x i)) }
    1 fun x ↦ by
      rw [one_mul]
      exact lp.norm_mono (by norm_num) fun i ↦ by
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

/-- Definitional unfolding of `diagSignOp`. -/
theorem diagSignOp_def {α : Type*} (ε : α → ℤˣ) (x : lp (fun _ : α ↦ ℝ) 2) :
    diagSignOp ε x = ⟨fun i ↦ (ε i : ℝ) * x i, x.2.mono' fun i ↦ by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]⟩ := by rfl

/-- Coordinate evaluation of `diagSignOp`. -/
@[simp, grind =] theorem diagSignOp_apply {α : Type*} (ε : α → ℤˣ)
    (x : lp (fun _ : α ↦ ℝ) 2) (i : α) : diagSignOp ε x i = (ε i : ℝ) * x i := by rfl

/-- Every `{±1}`-diagonal sign operator is an involution. -/
@[simp, grind =] theorem diagSignOp_comp_self {α : Type*} (ε : α → ℤˣ) :
    diagSignOp ε ∘L diagSignOp ε = 1 := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, diagSignOp_apply, one_apply_eq_self]
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

/-- Pointwise involution property of `diagSignOp`. -/
@[simp, grind =] theorem diagSignOp_apply_self {α : Type*} (ε : α → ℤˣ)
    (x : lp (fun _ : α ↦ ℝ) 2) : diagSignOp ε (diagSignOp ε x) = x :=
  DFunLike.congr_fun (diagSignOp_comp_self ε) x

/-- Every componentwise odd map commutes with every `{±1}`-diagonal sign operator. -/
theorem IsComponentwiseOddMap.commute_diagSignOp {α : Type*}
    {f : lp (fun _ : α ↦ ℝ) 2 → lp (fun _ : α ↦ ℝ) 2} (hf : IsComponentwiseOddMap f)
    (ε : α → ℤˣ) : Function.Commute f (diagSignOp ε) := by
  rcases (isComponentwiseOddMap_def f).mp hf with ⟨hcomp, hodd⟩
  rw [isComponentwiseMap_def] at hcomp
  intro x; ext i
  rw [diagSignOp_apply]
  rcases Int.units_eq_one_or (ε i) with h | h
  · have hcoord : diagSignOp ε x i = x i := by simp [h]
    rw [hcomp (diagSignOp ε x) x i hcoord, h]; simp
  · have hcoord : diagSignOp ε x i = (-x) i := by simp [h]
    rw [hcomp (diagSignOp ε x) (-x) i hcoord, hodd x i, h]; simp

/-- Single-coordinate sign-flip operator on `ℓ²(α; ℝ)` negating coordinate `j` and preserving all
other coordinates. -/
def coordSignFlip {α : Type*} (j : α) :
    lp (fun _ : α ↦ ℝ) 2 →L[ℝ] lp (fun _ : α ↦ ℝ) 2 :=
  diagSignOp fun k ↦ @ite _ (k = j) (Classical.propDecidable (k = j)) (-1) 1

/-- Definitional unfolding of `coordSignFlip`. -/
theorem coordSignFlip_def {α : Type*} (j : α) :
    coordSignFlip j =
      diagSignOp fun k ↦ @ite _ (k = j) (Classical.propDecidable (k = j)) (-1) 1 := by rfl

/-- Evaluating `coordSignFlip j x` at `j` negates `x j`. -/
@[simp, grind =] theorem coordSignFlip_apply_self {α : Type*} (j : α)
    (x : lp (fun _ : α ↦ ℝ) 2) : coordSignFlip j x j = -x j := by
  simp [coordSignFlip_def]

/-- Evaluating `coordSignFlip j x` at `k ≠ j` leaves `x k` unchanged. -/
theorem coordSignFlip_apply_of_ne {α : Type*} {j k : α} (h : k ≠ j)
    (x : lp (fun _ : α ↦ ℝ) 2) : coordSignFlip j x k = x k := by
  simp [coordSignFlip_def, h]

/-- Coordinate parity characterization on finite index sets: `f` commutes with all `{±1}`-diagonal
sign operators iff for every `i : α`, `(f x) i` is odd in `x i` and even in every other coordinate
`x j` (`j ≠ i`). -/
theorem commute_diagSignOp_iff_odd_self_even_other {α : Type*} [Finite α]
    (f : lp (fun _ : α ↦ ℝ) 2 → lp (fun _ : α ↦ ℝ) 2) :
    (∀ ε : α → ℤˣ, Function.Commute f (diagSignOp ε)) ↔
      (∀ (i : α) (x : lp (fun _ : α ↦ ℝ) 2), f (coordSignFlip i x) i = -f x i) ∧
      (∀ (i j : α), j ≠ i → ∀ x : lp (fun _ : α ↦ ℝ) 2, f (coordSignFlip j x) i = f x i) := by
  classical
  refine ⟨fun hcomm ↦ ⟨fun i x ↦ ?_, fun i j hji x ↦ ?_⟩, fun ⟨hodd, heven⟩ ε x ↦ ?_⟩
  · have h := congrArg (fun v : lp (fun _ : α ↦ ℝ) 2 ↦ v i)
      (hcomm (fun k ↦ @ite _ (k = i) (Classical.propDecidable (k = i)) (-1) 1) x)
    simpa [coordSignFlip_def] using h
  · have h := congrArg (fun v : lp (fun _ : α ↦ ℝ) 2 ↦ v i)
      (hcomm (fun k ↦ @ite _ (k = j) (Classical.propDecidable (k = j)) (-1) 1) x)
    simpa [coordSignFlip_def, hji.symm] using h
  · let _ := Fintype.ofFinite α
    let flipSet : Finset α → α → ℤˣ := fun S k ↦ if k ∈ S then -1 else 1
    have hflip : ∀ S : Finset α, ∀ y : lp (fun _ : α ↦ ℝ) 2,
        f (diagSignOp (flipSet S) y) = diagSignOp (flipSet S) (f y) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro y
        have hid : ∀ z : lp (fun _ : α ↦ ℝ) 2, diagSignOp (flipSet ∅) z = z := fun z ↦ by
          ext k; simp [flipSet]
        rw [hid, hid]
      | @insert j S hjS ih =>
        intro y
        have hstep : diagSignOp (flipSet (insert j S)) y =
            coordSignFlip j (diagSignOp (flipSet S) y) := by
          ext k
          by_cases hkj : k = j
          · subst hkj; simp [flipSet, hjS]
          · rw [coordSignFlip_apply_of_ne hkj]
            simp [flipSet, hkj]
        ext i
        rw [hstep, diagSignOp_apply]
        by_cases hji : j = i
        · subst hji
          rw [hodd j (diagSignOp (flipSet S) y), ih y, diagSignOp_apply]
          simp [flipSet, hjS]
        · rw [heven i j hji (diagSignOp (flipSet S) y), ih y, diagSignOp_apply]
          simp [flipSet, Ne.symm hji]
    have hε : ε = flipSet (Finset.univ.filter fun k ↦ ε k = -1) := by
      ext k
      rcases Int.units_eq_one_or (ε k) with h | h <;> simp [flipSet, h]
    rw [hε]
    exact hflip _ x

end DiagSignAndParity

section RelabelSignOperators
variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

/-- Diagonal sign operator `T_σ^d : ℋ_d(K) →L[ℝ] ℋ_d(K)` associated with vertex relabelling `σ`. -/
def relabelSignMap (σ : Equiv.Perm ι) (d : ℕ) : K.HilbertChain d →L[ℝ] K.HilbertChain d :=
  diagSignOp (fun s : K.RealizationCell d ↦ Equiv.Perm.sign (simplexSortPerm s.1.1 σ))

/-- Definitional unfolding of `relabelSignMap`. -/
theorem relabelSignMap_def (σ : Equiv.Perm ι) (d : ℕ) :
    relabelSignMap K σ d =
      diagSignOp (fun s : K.RealizationCell d ↦ Equiv.Perm.sign (simplexSortPerm s.1.1 σ)) := by
  rfl

/-- Coordinate evaluation of `relabelSignMap`. -/
@[simp, grind =] theorem relabelSignMap_apply (σ : Equiv.Perm ι) (d : ℕ)
    (x : K.HilbertChain d) (s : K.RealizationCell d) :
    relabelSignMap K σ d x s = (simplexSign s.1.1 σ : ℝ) * x s := by rfl

/-- Action of `relabelSignMap` on a Hilbert basis element. -/
@[simp, grind =] theorem relabelSignMap_hilbertBasis (σ : Equiv.Perm ι) (d : ℕ)
    (s : K.RealizationCell d) :
    relabelSignMap K σ d (K.hilbertBasis d s) =
      (simplexSign s.1.1 σ : ℝ) • K.hilbertBasis d s := by
  ext c
  rw [relabelSignMap_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : c = s
  · subst h; simp
  · simp [K.hilbertBasis_apply_of_ne d h]

/-- `relabelSignMap` for the identity permutation is `1`. -/
@[simp, grind =] theorem relabelSignMap_one (d : ℕ) : relabelSignMap K 1 d = 1 := by
  ext x s; simp

/-- `relabelSignMap` in degree `0` is `1`. -/
@[simp, grind =] theorem relabelSignMap_zero (σ : Equiv.Perm ι) : relabelSignMap K σ 0 = 1 := by
  ext x s
  have hcard : s.1.1.card ≤ 1 := by rw [s.2]
  simp [simplexSign_of_card_le_one hcard σ]

/-- `T_σ^d` is an involution: `T_σ^d ∘L T_σ^d = 1`. -/
@[simp, grind =] theorem relabelSignMap_comp_self (σ : Equiv.Perm ι) (d : ℕ) :
    relabelSignMap K σ d ∘L relabelSignMap K σ d = 1 :=
  diagSignOp_comp_self _

/-- Pointwise involution property `T_σ^d (T_σ^d x) = x`. -/
@[simp, grind =] theorem relabelSignMap_apply_self (σ : Equiv.Perm ι) (d : ℕ)
    (x : K.HilbertChain d) : relabelSignMap K σ d (relabelSignMap K σ d x) = x :=
  DFunLike.congr_fun (relabelSignMap_comp_self K σ d) x

/-- Continuous linear equivalence `ℋ_d(K) ≃L[ℝ] ℋ_d(K)` induced by `relabelSignMap K σ d`. -/
def relabelSignEquiv (σ : Equiv.Perm ι) (d : ℕ) : K.HilbertChain d ≃L[ℝ] K.HilbertChain d :=
  ContinuousLinearEquiv.equivOfInverse (relabelSignMap K σ d) (relabelSignMap K σ d)
    (relabelSignMap_apply_self K σ d) (relabelSignMap_apply_self K σ d)

/-- Definitional unfolding of `relabelSignEquiv`. -/
theorem relabelSignEquiv_def (σ : Equiv.Perm ι) (d : ℕ) :
    relabelSignEquiv K σ d =
      ContinuousLinearEquiv.equivOfInverse (relabelSignMap K σ d) (relabelSignMap K σ d)
        (relabelSignMap_apply_self K σ d) (relabelSignMap_apply_self K σ d) := by rfl

/-- Forward application of `relabelSignEquiv` agrees with `relabelSignMap`. -/
@[simp, grind =] theorem relabelSignEquiv_apply (σ : Equiv.Perm ι) (d : ℕ)
    (x : K.HilbertChain d) : relabelSignEquiv K σ d x = relabelSignMap K σ d x := by rfl

/-- Inverse application of `relabelSignEquiv` agrees with `relabelSignMap`. -/
@[simp, grind =] theorem relabelSignEquiv_symm_apply (σ : Equiv.Perm ι) (d : ℕ)
    (x : K.HilbertChain d) : (relabelSignEquiv K σ d).symm x = relabelSignMap K σ d x := by rfl

/-- `T_σ^d` is self-adjoint: `(T_σ^d)^* = T_σ^d`. -/
@[simp, grind =] theorem adjoint_relabelSignMap (σ : Equiv.Perm ι) (d : ℕ) :
    ContinuousLinearMap.adjoint (relabelSignMap K σ d) = relabelSignMap K σ d := by
  ext x c
  rw [← K.inner_hilbertBasis_left d c, ContinuousLinearMap.adjoint_inner_right,
    relabelSignMap_hilbertBasis, inner_smul_left, RCLike.conj_to_real,
    K.inner_hilbertBasis_left, relabelSignMap_apply]

/-- `IsSelfAdjoint (relabelSignMap K σ d)`. -/
theorem isSelfAdjoint_relabelSignMap (σ : Equiv.Perm ι) (d : ℕ) :
    IsSelfAdjoint (relabelSignMap K σ d) :=
  adjoint_relabelSignMap K σ d

/-- Outgoing diagonal sign operator on `K.PrevHilbertChain d`. -/
def relabelSignPrevMap (σ : Equiv.Perm ι) :
    (d : ℕ) → K.PrevHilbertChain d →L[ℝ] K.PrevHilbertChain d
  | 0 => 0
  | m + 1 => relabelSignMap K σ m

/-- Definitional unfolding of `relabelSignPrevMap`. -/
theorem relabelSignPrevMap_def (σ : Equiv.Perm ι) (d : ℕ) :
    relabelSignPrevMap K σ d = match d with | 0 => 0 | m + 1 => relabelSignMap K σ m := by rfl

/-- Outgoing diagonal sign operator vanishes in degree `0`. -/
@[simp, grind =] theorem relabelSignPrevMap_zero (σ : Equiv.Perm ι) :
    relabelSignPrevMap K σ 0 = 0 := by rfl

/-- Outgoing diagonal sign operator in degree `m + 1` agrees with `relabelSignMap K σ m`. -/
@[simp, grind =] theorem relabelSignPrevMap_succ (σ : Equiv.Perm ι) (m : ℕ) :
    relabelSignPrevMap K σ (m + 1) = relabelSignMap K σ m := by rfl

/-- Adjoint of `relabelSignPrevMap` equals itself. -/
@[simp, grind =] theorem adjoint_relabelSignPrevMap (σ : Equiv.Perm ι) (d : ℕ) :
    ContinuousLinearMap.adjoint (relabelSignPrevMap K σ d) = relabelSignPrevMap K σ d := by
  cases d with
  | zero => simp
  | succ m => exact adjoint_relabelSignMap K σ m

/-- `IsSelfAdjoint (relabelSignPrevMap K σ d)`. -/
theorem isSelfAdjoint_relabelSignPrevMap (σ : Equiv.Perm ι) (d : ℕ) :
    IsSelfAdjoint (relabelSignPrevMap K σ d) :=
  adjoint_relabelSignPrevMap K σ d

end RelabelSignOperators

/-! ### 2. Relabelled boundary maps, erasure-sign identity, and conjugacy -/

section CellHelpers

/-- Two `d`-cells of an abstract simplicial complex are equal iff their underlying vertex sets are
equal. -/
theorem realizationCell_eq_iff_val {κ : Type*} {L : AbstractSimplicialComplex κ} {d : ℕ}
    (c₁ c₂ : L.RealizationCell d) : c₁ = c₂ ↔ c₁.1.1 = c₂.1.1 :=
  ⟨fun h ↦ h ▸ rfl, RealizationCell.ext⟩

/-- The increasing vertex enumeration `c.vertexEmbedding` agrees pointwise with
`c.1.1.orderEmbOfFin c.2`. -/
theorem realizationCell_vertexEmbedding_eq_orderEmbOfFin {κ : Type*} [LinearOrder κ]
    {L : AbstractSimplicialComplex κ} {n : ℕ} (c : L.RealizationCell n) (j : Fin (n + 1)) :
    c.vertexEmbedding j = (c.1.1.orderEmbOfFin c.2) j :=
  congrFun (Finset.orderEmbOfFin_unique c.2 c.vertexEmbedding_mem c.strictMono_vertexEmbedding) j

end CellHelpers

section RelabelledBoundaryAndConjugacy
variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

private instance instSubsingletonPrevHilbertChainZero : Subsingleton (K.PrevHilbertChain 0) :=
  ⟨fun x y ↦ by ext c; exact PEmpty.elim c⟩

/-- Expansion of any finite-dimensional `d`-chain in the Hilbert basis. -/
theorem hilbertChain_eq_sum_hilbertBasis (d : ℕ) [Fintype (K.RealizationCell d)]
    (x : K.HilbertChain d) :
    x = ∑ c : K.RealizationCell d, x c • K.hilbertBasis d c := by
  ext c₀
  rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single c₀]
  · simp
  · intro c _ hc; simp [K.hilbertBasis_apply_of_ne d hc.symm]
  · simp

variable [Finite (TauCeti.SetLike.Face K)]

/-- Extensionality of continuous linear maps out of `K.HilbertChain d` on the Hilbert basis. -/
theorem ext_hilbertBasis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ)
    {T₁ T₂ : K.HilbertChain d →L[ℝ] E}
    (h : ∀ c : K.RealizationCell d, T₁ (K.hilbertBasis d c) = T₂ (K.hilbertBasis d c)) :
    T₁ = T₂ := by
  let := Fintype.ofFinite (K.RealizationCell d)
  ext x
  rw [hilbertChain_eq_sum_hilbertBasis K d x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [map_smul, map_smul, h c]

private theorem hilbertBasis_congr_linearOrder {κ : Type u} (inst₁ inst₂ : LinearOrder κ)
    (L : AbstractSimplicialComplex κ) (n : ℕ) (c : L.RealizationCell n) :
    @hilbertBasis κ inst₁ L n c = @hilbertBasis κ inst₂ L n c := by
  ext d
  by_cases h : d = c
  · subst h; rw [@hilbertBasis_apply_self κ inst₁ L n d, @hilbertBasis_apply_self κ inst₂ L n d]
  · rw [@hilbertBasis_apply_of_ne κ inst₁ L n c d h, @hilbertBasis_apply_of_ne κ inst₂ L n c d h]

/-- Upper boundary operator `\tilde{B}_{d + 1}` induced by the vertex relabelling `σ`. -/
def relabelledBoundaryUp (σ : Equiv.Perm ι) (d : ℕ) :
    K.HilbertChain (d + 1) →L[ℝ] K.HilbertChain d :=
  @boundaryUp ι (LinearOrder.lift' σ σ.injective) K _ d

/-- Definitional unfolding of `relabelledBoundaryUp`. -/
theorem relabelledBoundaryUp_def (σ : Equiv.Perm ι) (d : ℕ) :
    relabelledBoundaryUp K σ d = @boundaryUp ι (LinearOrder.lift' σ σ.injective) K _ d := by rfl

/-- Action of `relabelledBoundaryUp` on a Hilbert basis element. -/
@[simp, grind =] theorem relabelledBoundaryUp_hilbertBasis (σ : Equiv.Perm ι) (d : ℕ)
    (t : K.RealizationCell (d + 1)) :
    relabelledBoundaryUp K σ d (K.hilbertBasis (d + 1) t) =
      ∑ j : Fin (d + 2), (-1 : ℝ) ^ (j : ℕ) •
        K.hilbertBasis d (@RealizationCell.face ι (LinearOrder.lift' σ σ.injective) K d t j) := by
  rw [relabelledBoundaryUp_def,
    hilbertBasis_congr_linearOrder inferInstance (LinearOrder.lift' σ σ.injective) K (d + 1) t,
    @boundaryUp_hilbertBasis ι (LinearOrder.lift' σ σ.injective) K _ d t]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [hilbertBasis_congr_linearOrder (LinearOrder.lift' σ σ.injective) inferInstance K d _]

/-- Outgoing boundary operator `\tilde{B}_d` induced by the vertex relabelling `σ`. -/
def relabelledBoundaryDown (σ : Equiv.Perm ι) (d : ℕ) :
    K.HilbertChain d →L[ℝ] K.PrevHilbertChain d :=
  @boundaryDown ι (LinearOrder.lift' σ σ.injective) K _ d

/-- Definitional unfolding of `relabelledBoundaryDown`. -/
theorem relabelledBoundaryDown_def (σ : Equiv.Perm ι) (d : ℕ) :
    relabelledBoundaryDown K σ d = @boundaryDown ι (LinearOrder.lift' σ σ.injective) K _ d := by
  rfl

/-- Relabelled outgoing boundary vanishes in degree `0`. -/
@[simp, grind =] theorem relabelledBoundaryDown_zero (σ : Equiv.Perm ι) :
    relabelledBoundaryDown K σ 0 = 0 :=
  @boundaryDown_zero ι (LinearOrder.lift' σ σ.injective) K _

/-- Relabelled outgoing boundary in degree `d + 1` equals `relabelledBoundaryUp`. -/
@[simp, grind =] theorem relabelledBoundaryDown_succ (σ : Equiv.Perm ι) (d : ℕ) :
    relabelledBoundaryDown K σ (d + 1) = relabelledBoundaryUp K σ d :=
  @boundaryDown_succ ι (LinearOrder.lift' σ σ.injective) K _ d

/-- Relabelled up-coupling `\tilde{B}_{d + 1} ∘ F_d^↑ ∘ \tilde{B}_{d + 1}^*`. -/
def relabelledUpCoupling (σ : Equiv.Perm ι) (d : ℕ)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) (x : K.HilbertChain d) :
    K.HilbertChain d :=
  relabelledBoundaryUp K σ d (fUp (ContinuousLinearMap.adjoint (relabelledBoundaryUp K σ d) x))

/-- Definitional unfolding of `relabelledUpCoupling`. -/
theorem relabelledUpCoupling_def (σ : Equiv.Perm ι) (d : ℕ)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) :
    relabelledUpCoupling K σ d fUp = fun x ↦ relabelledBoundaryUp K σ d
      (fUp (ContinuousLinearMap.adjoint (relabelledBoundaryUp K σ d) x)) := by rfl

/-- Evaluation of `relabelledUpCoupling`. -/
@[simp, grind =] theorem relabelledUpCoupling_apply (σ : Equiv.Perm ι) (d : ℕ)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) (x : K.HilbertChain d) :
    relabelledUpCoupling K σ d fUp x = relabelledBoundaryUp K σ d
      (fUp (ContinuousLinearMap.adjoint (relabelledBoundaryUp K σ d) x)) := by rfl

/-- Coincidence of `relabelledUpCoupling` with `upCoupling` under `LinearOrder.lift' σ`. -/
theorem relabelledUpCoupling_eq_upCoupling_lift (σ : Equiv.Perm ι) (d : ℕ)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) :
    relabelledUpCoupling K σ d fUp =
      @upCoupling ι (LinearOrder.lift' σ σ.injective) K _ d fUp :=
  funext fun x ↦ (@upCoupling_apply ι (LinearOrder.lift' σ σ.injective) K _ d fUp x).symm

/-- Relabelled down-coupling `\tilde{B}_d^* ∘ F_d^↓ ∘ \tilde{B}_d`. -/
def relabelledDownCoupling (σ : Equiv.Perm ι) (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d) (x : K.HilbertChain d) :
    K.HilbertChain d :=
  ContinuousLinearMap.adjoint (relabelledBoundaryDown K σ d)
    (fDown (relabelledBoundaryDown K σ d x))

/-- Definitional unfolding of `relabelledDownCoupling`. -/
theorem relabelledDownCoupling_def (σ : Equiv.Perm ι) (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d) :
    relabelledDownCoupling K σ d fDown = fun x ↦
      ContinuousLinearMap.adjoint (relabelledBoundaryDown K σ d)
        (fDown (relabelledBoundaryDown K σ d x)) := by rfl

/-- Evaluation of `relabelledDownCoupling`. -/
@[simp, grind =] theorem relabelledDownCoupling_apply (σ : Equiv.Perm ι) (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d) (x : K.HilbertChain d) :
    relabelledDownCoupling K σ d fDown x =
      ContinuousLinearMap.adjoint (relabelledBoundaryDown K σ d)
        (fDown (relabelledBoundaryDown K σ d x)) := by rfl

/-- Coincidence of `relabelledDownCoupling` with `downCoupling` under `LinearOrder.lift' σ`. -/
theorem relabelledDownCoupling_eq_downCoupling_lift (σ : Equiv.Perm ι) (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d) :
    relabelledDownCoupling K σ d fDown =
      @downCoupling ι (LinearOrder.lift' σ σ.injective) K _ d fDown :=
  funext fun x ↦ (@downCoupling_apply ι (LinearOrder.lift' σ σ.injective) K _ d fDown x).symm

/-- Evaluation of `downCoupling` in positive degree `d + 1` in terms of `boundaryUp K d`. -/
theorem downCoupling_succ_apply (d : ℕ) (fDown : K.HilbertChain d → K.HilbertChain d)
    (x : K.HilbertChain (d + 1)) :
    downCoupling K (d + 1) fDown x =
      ContinuousLinearMap.adjoint (boundaryUp K d) (fDown (boundaryUp K d x)) := by
  let fDown' : K.PrevHilbertChain (d + 1) → K.PrevHilbertChain (d + 1) := fDown
  change downCoupling K (d + 1) fDown' x = _; rw [downCoupling_apply, boundaryDown_succ]; rfl

/-- Evaluation of `relabelledDownCoupling` in positive degree `d + 1` in terms of
`relabelledBoundaryUp K σ d`. -/
theorem relabelledDownCoupling_succ_apply (σ : Equiv.Perm ι) (d : ℕ)
    (fDown : K.HilbertChain d → K.HilbertChain d) (x : K.HilbertChain (d + 1)) :
    relabelledDownCoupling K σ (d + 1) fDown x =
      ContinuousLinearMap.adjoint (relabelledBoundaryUp K σ d)
        (fDown (relabelledBoundaryUp K σ d x)) := by
  let fDown' : K.PrevHilbertChain (d + 1) → K.PrevHilbertChain (d + 1) := fDown
  change relabelledDownCoupling K σ (d + 1) fDown' x = _
  rw [relabelledDownCoupling_apply, relabelledBoundaryDown_succ]; rfl

/-- Combined relabelled simplicial coupling `\tilde{G}_d^↓ + \tilde{G}_d^↑`. -/
def relabelledSimplicialCoupling (σ : Equiv.Perm ι) (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) (x : K.HilbertChain d) :
    K.HilbertChain d :=
  relabelledDownCoupling K σ d fDown x + relabelledUpCoupling K σ d fUp x

/-- Definitional unfolding of `relabelledSimplicialCoupling`. -/
theorem relabelledSimplicialCoupling_def (σ : Equiv.Perm ι) (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) :
    relabelledSimplicialCoupling K σ d fDown fUp =
      fun x ↦ relabelledDownCoupling K σ d fDown x + relabelledUpCoupling K σ d fUp x := by rfl

/-- Evaluation of `relabelledSimplicialCoupling`. -/
@[simp, grind =] theorem relabelledSimplicialCoupling_apply (σ : Equiv.Perm ι) (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) (x : K.HilbertChain d) :
    relabelledSimplicialCoupling K σ d fDown fUp x =
      relabelledDownCoupling K σ d fDown x + relabelledUpCoupling K σ d fUp x := by rfl

private theorem orderEmbOfFin_erase_apply {κ : Type*} [LinearOrder κ] {m : ℕ}
    {S : Finset κ} (hS : S.card = m + 1) (k : Fin (m + 1)) :
    let B := S.erase ((S.orderEmbOfFin hS) k)
    have hB : B.card = m := by
      rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem S hS k), hS]; simp
    ∀ j : Fin m, (B.orderEmbOfFin hB) j = (S.orderEmbOfFin hS) (k.succAbove j) := by
  intro B hB
  have hmem : ∀ j : Fin m, (S.orderEmbOfFin hS) (k.succAbove j) ∈ B := fun j ↦
    Finset.mem_erase.mpr ⟨(S.orderEmbOfFin hS).injective.ne (Fin.succAbove_ne k j),
      Finset.orderEmbOfFin_mem S hS _⟩
  exact fun j ↦ (congrFun (Finset.orderEmbOfFin_unique hB hmem
    ((S.orderEmbOfFin hS).strictMono.comp k.strictMono_succAbove)) j).symm

private theorem orderEmbOfFin_congr_set {κ : Type*} [LinearOrder κ] {S₁ S₂ : Finset κ}
    (hS : S₁ = S₂) {m : ℕ} (h₁ : S₁.card = m) (h₂ : S₂.card = m) (j : Fin m) :
    (S₁.orderEmbOfFin h₁) j = (S₂.orderEmbOfFin h₂) j := by subst hS; rfl

private theorem simplexSign_erase_identity_aux {κ : Type*} [LinearOrder κ] {A : Finset κ}
    (σ : Equiv.Perm κ) {m : ℕ} (hm : A.card = m + 1) (k : Fin (m + 1)) :
    simplexSign A σ * (-1 : ℤ) ^ (k : ℕ) * simplexSign (A.erase ((A.orderEmbOfFin hm) k)) σ =
      (-1 : ℤ) ^ (((simplexSortPerm A σ).symm (k.cast hm.symm) : Fin A.card) : ℕ) := by
  let eA := A.orderEmbOfFin hm
  let eσA := (A.map σ.toEmbedding).orderEmbOfFin (by rw [Finset.card_map, hm])
  let B := A.erase (eA k)
  have hB : B.card = m := by
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem A hm k), hm]; simp
  let eB := B.orderEmbOfFin hB
  let eσB := (B.map σ.toEmbedding).orderEmbOfFin (by rw [Finset.card_map, hB])
  let τ : Equiv.Perm (Fin (m + 1)) := (finCongr hm).permCongr (simplexSortPerm A σ)
  let τ' : Equiv.Perm (Fin m) := (finCongr hB).permCongr (simplexSortPerm B σ)
  have hτ_apply : ∀ i : Fin (m + 1), σ (eA (τ i)) = eσA i := fun i ↦ by
    have h1 : eA (τ i) = (A.orderEmbOfFin rfl) (simplexSortPerm A σ (finCongr hm.symm i)) := by
      dsimp only [eA, τ]; exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp)
    rw [h1, simplexSortPerm_apply]
    dsimp only [eσA]; exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp)
  let l : Fin (m + 1) := τ.symm k
  have hσ_ek : σ (eA k) = eσA l := by simpa [l] using hτ_apply l
  have hBmap : B.map σ.toEmbedding = (A.map σ.toEmbedding).erase (eσA l) := by
    rw [← hσ_ek]; ext x; simp only [B, Finset.mem_map, Finset.mem_erase, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨a, ⟨h1, h2⟩, h3⟩ ↦ ⟨h3 ▸ σ.injective.ne h1, a, h2, h3⟩,
      fun ⟨h1, a, h2, h3⟩ ↦ ⟨a, ⟨fun h ↦ h1 (h3 ▸ congrArg σ h), h2⟩, h3⟩⟩
  have heB_succ : ∀ j : Fin m, eB j = eA (k.succAbove j) := orderEmbOfFin_erase_apply hm k
  have heσB_succ : ∀ j : Fin m, eσB j = eσA (l.succAbove j) := fun j ↦
    (orderEmbOfFin_congr_set hBmap _ (by
      rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ _ l), Finset.card_map, hm]; simp)
      j).trans (orderEmbOfFin_erase_apply (by rw [Finset.card_map, hm]) l j)
  have hτ_succ : ∀ j : Fin m, τ (l.succAbove j) = k.succAbove (τ' j) := fun j ↦ by
    apply eA.injective; apply σ.injective; rw [hτ_apply (l.succAbove j), ← heσB_succ j]
    have h1 : eB (τ' j) = (B.orderEmbOfFin rfl) (simplexSortPerm B σ (finCongr hB.symm j)) := by
      dsimp only [eB, τ']; exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp)
    rw [← heB_succ (τ' j), h1, simplexSortPerm_apply]
    dsimp only [eσB]; exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp)
  let succEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
  have hdecomp : τ = k.cycleRange.symm * (τ'.viaFintypeEmbedding succEmb) * l.cycleRange := by
    ext x; rcases eq_or_ne x l with rfl | hxl
    · have h0 : (0 : Fin (m + 1)) ∉ Set.range succEmb := fun ⟨j, hj⟩ ↦ Fin.succ_ne_zero j hj
      simp only [Equiv.Perm.mul_apply, Fin.cycleRange_self,
        Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ' succEmb h0, Fin.cycleRange_symm_zero]
      exact congrArg Fin.val (τ.apply_symm_apply k)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxl
      have himg := Equiv.Perm.viaFintypeEmbedding_apply_image τ' succEmb j
      simp only [Equiv.Perm.mul_apply, Fin.cycleRange_succAbove]
      change (τ (l.succAbove j) : ℕ) =
        (k.cycleRange.symm ((τ'.viaFintypeEmbedding succEmb) (succEmb j)) : ℕ)
      rw [himg]; change (τ (l.succAbove j) : ℕ) = (k.cycleRange.symm (τ' j).succ : ℕ)
      rw [Fin.cycleRange_symm_succ, hτ_succ j]
  have hsign_eq : simplexSign A σ = (-1 : ℤ) ^ (k : ℕ) * simplexSign B σ * (-1 : ℤ) ^ (l : ℕ) := by
    have hs1 : simplexSign A σ = (Equiv.Perm.sign τ : ℤ) := by simp [simplexSign_def, τ]
    have hs2 : simplexSign B σ = (Equiv.Perm.sign τ' : ℤ) := by simp [simplexSign_def, τ']
    rw [hs1, hs2, hdecomp, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul,
      Equiv.Perm.viaFintypeEmbedding_sign, Equiv.Perm.sign_symm, Units.val_mul, Units.val_mul,
      Fin.sign_cycleRange, Fin.sign_cycleRange, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  have hl_val : (((simplexSortPerm A σ).symm (k.cast hm.symm) : Fin A.card) : ℕ) = (l : ℕ) := by
    simp [l, τ, Equiv.permCongr_def]
  rw [hl_val]; change simplexSign A σ * (-1 : ℤ) ^ (k : ℕ) * simplexSign B σ = (-1 : ℤ) ^ (l : ℕ)
  rw [hsign_eq]
  have hk2 : (-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (k : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsB2 : simplexSign B σ * simplexSign B σ = 1 := simplexSign_mul_self B σ
  calc (-1 : ℤ) ^ (k : ℕ) * simplexSign B σ * (-1 : ℤ) ^ (l : ℕ) * (-1 : ℤ) ^ (k : ℕ) *
        simplexSign B σ
      = ((-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (k : ℕ)) *
        (simplexSign B σ * simplexSign B σ) * (-1 : ℤ) ^ (l : ℕ) := by ring
    _ = (-1 : ℤ) ^ (l : ℕ) := by rw [hk2, hsB2]; ring

/-- Key erasure-sign identity relating `\mathrm{sgn}(A, σ)` and
`\mathrm{sgn}(A \setminus \{i_k\}, σ)`. -/
theorem simplexSign_erase_identity {κ : Type*} [LinearOrder κ] (A : Finset κ) (σ : Equiv.Perm κ)
    (k : Fin A.card) :
    simplexSign A σ * (-1 : ℤ) ^ (k : ℕ) * simplexSign (A.erase ((A.orderEmbOfFin rfl) k)) σ =
      (-1 : ℤ) ^ (((simplexSortPerm A σ).symm k : Fin A.card) : ℕ) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos k).ne'
  have hk : (A.orderEmbOfFin hm) (k.cast hm) = (A.orderEmbOfFin rfl) k :=
    Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  simpa [hk] using simplexSign_erase_identity_aux σ hm (k.cast hm)

omit [Finite (TauCeti.SetLike.Face K)] in
private theorem relabelled_face_eq (σ : Equiv.Perm ι) (d : ℕ) (t : K.RealizationCell (d + 1))
    (j : Fin (d + 2)) :
    (@RealizationCell.face ι (LinearOrder.lift' σ σ.injective) K d t j) =
      t.face (((simplexSortPerm t.1.1 σ) (j.cast t.2.symm)).cast t.2) := by
  let k : Fin (d + 2) := ((simplexSortPerm t.1.1 σ) (j.cast t.2.symm)).cast t.2
  apply RealizationCell.ext
  rw [@RealizationCell.face_val ι (LinearOrder.lift' σ σ.injective) K d t j,
    RealizationCell.face_val]
  have hv : @RealizationCell.vertexEmbedding ι (LinearOrder.lift' σ σ.injective) K (d + 1) t j =
      t.vertexEmbedding k := by
    rw [@realizationCell_vertexEmbedding_eq_orderEmbOfFin ι
      (LinearOrder.lift' σ σ.injective) K (d + 1) t j,
      realizationCell_vertexEmbedding_eq_orderEmbOfFin]
    let eA := t.1.1.orderEmbOfFin rfl; let τ := simplexSortPerm t.1.1 σ
    have hsm : @StrictMono (Fin (d + 2)) ι inferInstance
        (LinearOrder.lift' σ σ.injective).toPreorder
        (fun u : Fin (d + 2) ↦ eA (τ (u.cast t.2.symm))) := fun a b hab ↦ by
      change σ (eA (τ (a.cast t.2.symm))) < σ (eA (τ (b.cast t.2.symm)))
      rw [simplexSortPerm_apply, simplexSortPerm_apply]
      exact ((t.1.1.map σ.toEmbedding).orderEmbOfFin (Finset.card_map _)).strictMono
        (by simpa using hab)
    have hmem : ∀ u : Fin (d + 2), eA (τ (u.cast t.2.symm)) ∈ t.1.1 := fun _ ↦
      Finset.orderEmbOfFin_mem t.1.1 rfl _
    rw [(congrFun (@Finset.orderEmbOfFin_unique ι (LinearOrder.lift' σ σ.injective)
      t.1.1 (d + 2) t.2 (fun u ↦ eA (τ (u.cast t.2.symm))) hmem hsm) j).symm]
    exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp [k, τ])
  ext x
  rw [@Finset.mem_erase ι (LinearOrder.lift' σ σ.injective).toDecidableEq, Finset.mem_erase, hv]

/-- Boundary-relabelling intertwining `B_{d + 1} ∘ T_σ^{d + 1} = T_σ^d ∘ \tilde{B}_{d + 1}`. -/
theorem boundaryUp_comp_relabelSignMap (σ : Equiv.Perm ι) (d : ℕ) :
    boundaryUp K d ∘L relabelSignMap K σ (d + 1) =
      relabelSignMap K σ d ∘L relabelledBoundaryUp K σ d := by
  refine ext_hilbertBasis K (d + 1) fun t ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    relabelSignMap_hilbertBasis, map_smul, boundaryUp_hilbertBasis,
    relabelledBoundaryUp_hilbertBasis, map_sum, Finset.smul_sum]
  let τ := simplexSortPerm t.1.1 σ
  let e : Fin (d + 2) ≃ Fin (d + 2) := (finCongr t.2.symm).trans (τ.symm.trans (finCongr t.2))
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, relabelSignMap_hilbertBasis]
  have hek : ((τ ((e k).cast t.2.symm)).cast t.2) = k := by ext; simp [e, τ]
  have hface : (@RealizationCell.face ι (LinearOrder.lift' σ σ.injective) K d t (e k)) =
      t.face k := by rw [relabelled_face_eq K σ d t (e k), hek]
  rw [hface, smul_smul, smul_smul]; congr 1
  have hid := simplexSign_erase_identity t.1.1 σ (k.cast t.2.symm)
  have hval : (((τ.symm (k.cast t.2.symm)) : Fin t.1.1.card) : ℕ) = (e k : ℕ) := by simp [e, τ]
  have herase : t.1.1.erase ((t.1.1.orderEmbOfFin rfl) (k.cast t.2.symm)) = (t.face k).1.1 := by
    rw [RealizationCell.face_val, realizationCell_vertexEmbedding_eq_orderEmbOfFin]; congr 1
  rw [hval, herase] at hid
  have hidR : (simplexSign t.1.1 σ : ℝ) * (-1 : ℝ) ^ (k : ℕ) *
      (simplexSign (t.face k).1.1 σ : ℝ) = (-1 : ℝ) ^ (e k : ℕ) := by exact_mod_cast hid
  calc (simplexSign t.1.1 σ : ℝ) * (-1 : ℝ) ^ (k : ℕ)
      = ((simplexSign t.1.1 σ : ℝ) * (-1 : ℝ) ^ (k : ℕ)) *
          ((simplexSign (t.face k).1.1 σ : ℝ) * (simplexSign (t.face k).1.1 σ : ℝ)) := by
        have hsq : (simplexSign (t.face k).1.1 σ : ℝ) *
            (simplexSign (t.face k).1.1 σ : ℝ) = 1 := by
          exact_mod_cast simplexSign_mul_self (t.face k).1.1 σ
        rw [hsq, mul_one]
    _ = ((simplexSign t.1.1 σ : ℝ) * (-1 : ℝ) ^ (k : ℕ) *
          (simplexSign (t.face k).1.1 σ : ℝ)) * (simplexSign (t.face k).1.1 σ : ℝ) := by ring
    _ = (-1 : ℝ) ^ (e k : ℕ) * (simplexSign (t.face k).1.1 σ : ℝ) := by rw [hidR]

/-- Symmetric form `T_σ^d ∘ B_{d + 1} = \tilde{B}_{d + 1} ∘ T_σ^{d + 1}`. -/
theorem relabelSignMap_comp_boundaryUp (σ : Equiv.Perm ι) (d : ℕ) :
    relabelSignMap K σ d ∘L boundaryUp K d =
      relabelledBoundaryUp K σ d ∘L relabelSignMap K σ (d + 1) := by
  ext x
  have h1 := DFunLike.congr_fun (boundaryUp_comp_relabelSignMap K σ d)
    (relabelSignMap K σ (d + 1) x)
  simp only [ContinuousLinearMap.comp_apply, relabelSignMap_apply_self] at h1
  rw [ContinuousLinearMap.comp_apply, h1, relabelSignMap_apply_self,
    ContinuousLinearMap.comp_apply]

/-- Adjoint intertwining `T_σ^{d + 1} ∘ B_{d + 1}^* = \tilde{B}_{d + 1}^* ∘ T_σ^d`. -/
theorem relabelSignMap_comp_adjoint_boundaryUp (σ : Equiv.Perm ι) (d : ℕ) :
    relabelSignMap K σ (d + 1) ∘L ContinuousLinearMap.adjoint (boundaryUp K d) =
      ContinuousLinearMap.adjoint (relabelledBoundaryUp K σ d) ∘L relabelSignMap K σ d := by
  have h := congrArg ContinuousLinearMap.adjoint (boundaryUp_comp_relabelSignMap K σ d)
  rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_relabelSignMap, adjoint_relabelSignMap] at h

/-- Outgoing boundary intertwining `B_d ∘ T_σ^d = T_σ^{\mathrm{prev}, d} ∘ \tilde{B}_d`. -/
theorem boundaryDown_comp_relabelSignMap (σ : Equiv.Perm ι) (d : ℕ) :
    boundaryDown K d ∘L relabelSignMap K σ d =
      relabelSignPrevMap K σ d ∘L relabelledBoundaryDown K σ d := by
  cases d with
  | zero => simp
  | succ m =>
    rw [boundaryDown_succ, relabelSignPrevMap_succ, relabelledBoundaryDown_succ]
    exact boundaryUp_comp_relabelSignMap K σ m

/-- Symmetric outgoing boundary intertwining
`T_σ^{\mathrm{prev}, d} ∘ B_d = \tilde{B}_d ∘ T_σ^d`. -/
theorem relabelSignPrevMap_comp_boundaryDown (σ : Equiv.Perm ι) (d : ℕ) :
    relabelSignPrevMap K σ d ∘L boundaryDown K d =
      relabelledBoundaryDown K σ d ∘L relabelSignMap K σ d := by
  cases d with
  | zero => simp
  | succ m =>
    rw [relabelSignPrevMap_succ, boundaryDown_succ, relabelledBoundaryDown_succ]
    exact relabelSignMap_comp_boundaryUp K σ m

/-- Adjoint outgoing boundary intertwining
`T_σ^d ∘ B_d^* = \tilde{B}_d^* ∘ T_σ^{\mathrm{prev}, d}`. -/
theorem relabelSignMap_comp_adjoint_boundaryDown (σ : Equiv.Perm ι) (d : ℕ) :
    relabelSignMap K σ d ∘L ContinuousLinearMap.adjoint (boundaryDown K d) =
      ContinuousLinearMap.adjoint (relabelledBoundaryDown K σ d) ∘L
        relabelSignPrevMap K σ d := by
  have h := congrArg ContinuousLinearMap.adjoint (boundaryDown_comp_relabelSignMap K σ d)
  rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_relabelSignMap, adjoint_relabelSignPrevMap] at h

/-- Up-coupling relabelling conjugacy when `fUp` commutes with `{±1}`-diagonal sign operators. -/
theorem upCoupling_comp_relabelSignMap_of_commute (σ : Equiv.Perm ι) (d : ℕ)
    {fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)}
    (hf : ∀ ε : K.RealizationCell (d + 1) → ℤˣ, Function.Commute fUp (diagSignOp ε)) :
    relabelSignMap K σ d ∘ upCoupling K d fUp =
      relabelledUpCoupling K σ d fUp ∘ relabelSignMap K σ d := by
  refine funext fun x ↦ ?_
  have h1 := DFunLike.congr_fun (relabelSignMap_comp_boundaryUp K σ d)
    (fUp (ContinuousLinearMap.adjoint (boundaryUp K d) x))
  have h2 : relabelSignMap K σ (d + 1) (fUp (ContinuousLinearMap.adjoint (boundaryUp K d) x)) =
      fUp (relabelSignMap K σ (d + 1) (ContinuousLinearMap.adjoint (boundaryUp K d) x)) := by
    rw [relabelSignMap_def]
    exact (hf (fun s ↦ Equiv.Perm.sign (simplexSortPerm s.1.1 σ)) _).symm
  have h3 := DFunLike.congr_fun (relabelSignMap_comp_adjoint_boundaryUp K σ d) x
  simp only [ContinuousLinearMap.comp_apply] at h1 h3
  rw [Function.comp_apply, upCoupling_apply, h1, h2, h3, Function.comp_apply,
    relabelledUpCoupling_apply]

/-- Down-coupling relabelling conjugacy when `fDown` commutes with `{±1}`-diagonal sign
operators. -/
theorem downCoupling_comp_relabelSignMap_of_commute (σ : Equiv.Perm ι) (d : ℕ)
    {fDown : K.PrevHilbertChain d → K.PrevHilbertChain d}
    (hf : ∀ ε : K.OrderedPrevCell d → ℤˣ, Function.Commute fDown (diagSignOp ε)) :
    relabelSignMap K σ d ∘ downCoupling K d fDown =
      relabelledDownCoupling K σ d fDown ∘ relabelSignMap K σ d := by
  refine funext fun x ↦ ?_
  have h1 := DFunLike.congr_fun (relabelSignMap_comp_adjoint_boundaryDown K σ d)
    (fDown (boundaryDown K d x))
  have h2 : relabelSignPrevMap K σ d (fDown (boundaryDown K d x)) =
      fDown (relabelSignPrevMap K σ d (boundaryDown K d x)) := by
    cases d with
    | zero => exact Subsingleton.elim _ _
    | succ m =>
      rw [relabelSignPrevMap_succ, relabelSignMap_def]
      exact (hf (fun s ↦ Equiv.Perm.sign (simplexSortPerm s.1.1 σ))
        (boundaryDown K (m + 1) x)).symm
  have h3 := DFunLike.congr_fun (relabelSignPrevMap_comp_boundaryDown K σ d) x
  simp only [ContinuousLinearMap.comp_apply] at h1 h3
  rw [Function.comp_apply, downCoupling_apply, h1, h2, h3, Function.comp_apply,
    relabelledDownCoupling_apply]

/-- Up-coupling relabelling conjugacy when each coordinate `(fUp y) e` is odd in `y e` and even in
all other coordinates `y f` (`f ≠ e`). -/
theorem upCoupling_comp_relabelSignMap_of_odd_self_even_other (σ : Equiv.Perm ι) (d : ℕ)
    {fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)}
    (hodd : ∀ (e : K.RealizationCell (d + 1)) (y : K.HilbertChain (d + 1)),
      fUp (coordSignFlip e y) e = -fUp y e)
    (heven : ∀ (e f : K.RealizationCell (d + 1)), f ≠ e → ∀ y : K.HilbertChain (d + 1),
      fUp (coordSignFlip f y) e = fUp y e) :
    relabelSignMap K σ d ∘ upCoupling K d fUp =
      relabelledUpCoupling K σ d fUp ∘ relabelSignMap K σ d :=
  upCoupling_comp_relabelSignMap_of_commute K σ d
    ((commute_diagSignOp_iff_odd_self_even_other fUp).mpr ⟨hodd, heven⟩)

/-- Down-coupling relabelling conjugacy in positive degree `d + 1` when each coordinate
`(fDown y) e` is odd in `y e` and even in all other coordinates `y f` (`f ≠ e`). -/
theorem downCoupling_comp_relabelSignMap_of_odd_self_even_other (σ : Equiv.Perm ι) (d : ℕ)
    {fDown : K.HilbertChain d → K.HilbertChain d}
    (hodd : ∀ (e : K.RealizationCell d) (y : K.HilbertChain d),
      fDown (coordSignFlip e y) e = -fDown y e)
    (heven : ∀ (e f : K.RealizationCell d), f ≠ e → ∀ y : K.HilbertChain d,
      fDown (coordSignFlip f y) e = fDown y e) :
    relabelSignMap K σ (d + 1) ∘ downCoupling K (d + 1) fDown =
      relabelledDownCoupling K σ (d + 1) fDown ∘ relabelSignMap K σ (d + 1) :=
  downCoupling_comp_relabelSignMap_of_commute K σ (d + 1)
    ((commute_diagSignOp_iff_odd_self_even_other fDown).mpr ⟨hodd, heven⟩)

/-- Relabelling conjugacy for upper coupling under componentwise odd `fUp`. -/
theorem relabelSignMap_comp_upCoupling (σ : Equiv.Perm ι) (d : ℕ)
    {fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)} (hf : IsComponentwiseOddMap fUp) :
    relabelSignMap K σ d ∘ upCoupling K d fUp =
      relabelledUpCoupling K σ d fUp ∘ relabelSignMap K σ d :=
  upCoupling_comp_relabelSignMap_of_commute K σ d hf.commute_diagSignOp

/-- Relabelling conjugacy for lower coupling under componentwise odd `fDown`. -/
theorem relabelSignMap_comp_downCoupling (σ : Equiv.Perm ι) (d : ℕ)
    {fDown : K.PrevHilbertChain d → K.PrevHilbertChain d} (hf : IsComponentwiseOddMap fDown) :
    relabelSignMap K σ d ∘ downCoupling K d fDown =
      relabelledDownCoupling K σ d fDown ∘ relabelSignMap K σ d :=
  downCoupling_comp_relabelSignMap_of_commute K σ d hf.commute_diagSignOp

/-- Positive-degree specialization
`T_σ^{d + 1} ∘ G_{d + 1}^↓ = \tilde{G}_{d + 1}^↓ ∘ T_σ^{d + 1}`. -/
theorem relabelSignMap_comp_downCoupling_succ (σ : Equiv.Perm ι) (d : ℕ)
    {fDown : K.HilbertChain d → K.HilbertChain d} (hf : IsComponentwiseOddMap fDown) :
    relabelSignMap K σ (d + 1) ∘ downCoupling K (d + 1) fDown =
      relabelledDownCoupling K σ (d + 1) fDown ∘ relabelSignMap K σ (d + 1) :=
  relabelSignMap_comp_downCoupling K σ (d + 1) hf

/-- Relabelling conjugacy for the combined simplicial coupling `G_d^↓ + G_d^↑`. -/
theorem relabelSignMap_comp_simplicialCoupling (σ : Equiv.Perm ι) (d : ℕ)
    {fDown : K.PrevHilbertChain d → K.PrevHilbertChain d} (hfDown : IsComponentwiseOddMap fDown)
    {fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)} (hfUp : IsComponentwiseOddMap fUp) :
    relabelSignMap K σ d ∘ simplicialCoupling K d fDown fUp =
      relabelledSimplicialCoupling K σ d fDown fUp ∘ relabelSignMap K σ d := by
  refine funext fun x ↦ ?_
  have hd := congrFun (relabelSignMap_comp_downCoupling K σ d hfDown) x
  have hu := congrFun (relabelSignMap_comp_upCoupling K σ d hfUp) x
  simp only [Function.comp_apply] at hd hu ⊢
  rw [simplicialCoupling_apply, map_add, hd, hu, relabelledSimplicialCoupling_apply]

/-- Linear conjugacy between `upCoupling K d fUp` and `relabelledUpCoupling K σ d fUp` for
componentwise odd `fUp`. -/
theorem areLinearlyConjugate_upCoupling_relabelledUpCoupling (σ : Equiv.Perm ι) (d : ℕ)
    {fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)} (hf : IsComponentwiseOddMap fUp) :
    AreLinearlyConjugate (upCoupling K d fUp) (relabelledUpCoupling K σ d fUp) :=
  (areLinearlyConjugate_def _ _).mpr ⟨(relabelSignEquiv K σ d).toLinearEquiv, fun x ↦
    congrFun (relabelSignMap_comp_upCoupling K σ d hf) x⟩

/-- Linear conjugacy between `downCoupling K d fDown` and `relabelledDownCoupling K σ d fDown` for
componentwise odd `fDown`. -/
theorem areLinearlyConjugate_downCoupling_relabelledDownCoupling (σ : Equiv.Perm ι) (d : ℕ)
    {fDown : K.PrevHilbertChain d → K.PrevHilbertChain d} (hf : IsComponentwiseOddMap fDown) :
    AreLinearlyConjugate (downCoupling K d fDown) (relabelledDownCoupling K σ d fDown) :=
  (areLinearlyConjugate_def _ _).mpr ⟨(relabelSignEquiv K σ d).toLinearEquiv, fun x ↦
    congrFun (relabelSignMap_comp_downCoupling K σ d hf) x⟩

/-- Linear conjugacy between `simplicialCoupling K d fDown fUp` and
`relabelledSimplicialCoupling K σ d fDown fUp` for componentwise odd couplings. -/
theorem areLinearlyConjugate_simplicialCoupling_relabelledSimplicialCoupling
    (σ : Equiv.Perm ι) (d : ℕ)
    {fDown : K.PrevHilbertChain d → K.PrevHilbertChain d} (hfDown : IsComponentwiseOddMap fDown)
    {fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)} (hfUp : IsComponentwiseOddMap fUp) :
    AreLinearlyConjugate (simplicialCoupling K d fDown fUp)
      (relabelledSimplicialCoupling K σ d fDown fUp) :=
  (areLinearlyConjugate_def _ _).mpr ⟨(relabelSignEquiv K σ d).toLinearEquiv, fun x ↦
    congrFun (relabelSignMap_comp_simplicialCoupling K σ d hfDown hfUp) x⟩

/-- In degree `0`, `relabelledUpCoupling` coincides identically with `upCoupling` whenever `fUp`
commutes with `{±1}`-diagonal sign operators. -/
theorem relabelledUpCoupling_zero_eq_upCoupling_of_commute (σ : Equiv.Perm ι)
    {fUp : K.HilbertChain 1 → K.HilbertChain 1}
    (hf : ∀ ε : K.RealizationCell 1 → ℤˣ, Function.Commute fUp (diagSignOp ε)) :
    relabelledUpCoupling K σ 0 fUp = upCoupling K 0 fUp := by
  funext x
  have h := congrFun (upCoupling_comp_relabelSignMap_of_commute K σ 0 hf) x
  simpa [relabelSignMap_zero] using h.symm

/-- In degree `0`, vertex up-coupling is completely independent of edge orientations induced by
vertex relabelling for every componentwise odd `fUp`. -/
theorem relabelledUpCoupling_zero_eq_upCoupling (σ : Equiv.Perm ι)
    {fUp : K.HilbertChain 1 → K.HilbertChain 1} (hf : IsComponentwiseOddMap fUp) :
    relabelledUpCoupling K σ 0 fUp = upCoupling K 0 fUp :=
  relabelledUpCoupling_zero_eq_upCoupling_of_commute K σ hf.commute_diagSignOp

/-- The classical vertex Laplacian `B_1 ∘L B_1^*` in degree `0` is invariant under every vertex
relabelling `σ`. -/
theorem relabelled_vertexLaplacian_eq (σ : Equiv.Perm ι) :
    relabelledBoundaryUp K σ 0 ∘L ContinuousLinearMap.adjoint (relabelledBoundaryUp K σ 0) =
      boundaryUp K 0 ∘L ContinuousLinearMap.adjoint (boundaryUp K 0) := by
  have hid : IsComponentwiseOddMap (id : K.HilbertChain 1 → K.HilbertChain 1) :=
    (isComponentwiseOddMap_def _).mpr
      ⟨(isComponentwiseMap_def _).mpr fun _ _ _ h ↦ h, fun _ _ ↦ rfl⟩
  ext x v
  have h := congrArg (fun g ↦ g x v) (relabelledUpCoupling_zero_eq_upCoupling K σ hid)
  simpa [relabelledUpCoupling_apply, upCoupling_apply] using h

end RelabelledBoundaryAndConjugacy

/-! ### 3. Diamond and single-triangle relabelling examples -/

section DiamondRelabellingExamples

/-- Relabelling permutation `(1, 3, 4, 2)` in 1-based vertex labels (`0 ↦ 0, 1 ↦ 2, 2 ↦ 3, 3 ↦ 1`)
on `diamondComplex`. -/
def diamondRelabelPerm : Equiv.Perm (Fin 4) where
  toFun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1
  invFun | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Orientation sign of `diamondT1` under `diamondRelabelPerm` is `1`. -/
theorem simplexSign_diamondT1_relabel : simplexSign diamondT1.1.1 diamondRelabelPerm = 1 := by
  rw [simplexSign_eq_neg_one_pow_inversions, diamondT1_val]; decide

/-- Orientation sign of `diamondT2` under `diamondRelabelPerm` is `-1`. -/
theorem simplexSign_diamondT2_relabel : simplexSign diamondT2.1.1 diamondRelabelPerm = -1 := by
  rw [simplexSign_eq_neg_one_pow_inversions, diamondT2_val]; decide

/-- Orientation sign of `diamondE1` under `diamondRelabelPerm` is `1`. -/
theorem simplexSign_diamondE1_relabel : simplexSign diamondE1.1.1 diamondRelabelPerm = 1 := by
  rw [simplexSign_eq_neg_one_pow_inversions, diamondE1_val]; decide

/-- Orientation sign of `diamondE2` under `diamondRelabelPerm` is `1`. -/
theorem simplexSign_diamondE2_relabel : simplexSign diamondE2.1.1 diamondRelabelPerm = 1 := by
  rw [simplexSign_eq_neg_one_pow_inversions, diamondE2_val]; decide

/-- Orientation sign of `diamondE3` under `diamondRelabelPerm` is `1`. -/
theorem simplexSign_diamondE3_relabel : simplexSign diamondE3.1.1 diamondRelabelPerm = 1 := by
  rw [simplexSign_eq_neg_one_pow_inversions, diamondE3_val]; decide

/-- Orientation sign of `diamondE4` under `diamondRelabelPerm` is `1`. -/
theorem simplexSign_diamondE4_relabel : simplexSign diamondE4.1.1 diamondRelabelPerm = 1 := by
  rw [simplexSign_eq_neg_one_pow_inversions, diamondE4_val]; decide

/-- Orientation sign of `diamondE5` under `diamondRelabelPerm` is `-1`. -/
theorem simplexSign_diamondE5_relabel : simplexSign diamondE5.1.1 diamondRelabelPerm = -1 := by
  rw [simplexSign_eq_neg_one_pow_inversions, diamondE5_val]; decide

/-- Every `0`-cell of `diamondComplex` is one of `diamondVertex 0 .. diamondVertex 3`. -/
theorem diamond_cell0_eq_cases (v : diamondComplex.RealizationCell 0) :
    v = diamondVertex 0 ∨ v = diamondVertex 1 ∨ v = diamondVertex 2 ∨ v = diamondVertex 3 := by
  have hv := v.eq_vertex; generalize hk : v.vertexEmbedding 0 = k at hv
  rw [← diamondVertex_def] at hv; fin_cases k <;> simp [hv]

/-- Every `1`-cell of `diamondComplex` is one of `diamondE1 .. diamondE5`. -/
theorem diamond_cell1_eq_cases (e : diamondComplex.RealizationCell 1) :
    e = diamondE1 ∨ e = diamondE2 ∨ e = diamondE3 ∨ e = diamondE4 ∨ e = diamondE5 := by
  rcases e with ⟨⟨σ, hmem⟩, hcard⟩
  have hcases : σ = {0, 1} ∨ σ = {1, 2} ∨ σ = {0, 2} ∨ σ = {0, 3} ∨ σ = {2, 3} := by
    rcases (mem_diamondComplex_iff.mp hmem).2 with h1 | h2
    · have hm := Finset.mem_powersetCard.mpr ⟨h1, hcard⟩
      rw [show ({0, 1, 2} : Finset (Fin 4)).powersetCard 2 = {{0, 1}, {1, 2}, {0, 2}} by
        decide] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; tauto
    · have hm := Finset.mem_powersetCard.mpr ⟨h2, hcard⟩
      rw [show ({0, 2, 3} : Finset (Fin 4)).powersetCard 2 = {{0, 2}, {0, 3}, {2, 3}} by
        decide] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; tauto
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (RealizationCell.ext diamondE1_val.symm)
  · exact Or.inr (Or.inl (RealizationCell.ext diamondE2_val.symm))
  · exact Or.inr (Or.inr (Or.inl (RealizationCell.ext diamondE3_val.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (RealizationCell.ext diamondE4_val.symm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (RealizationCell.ext diamondE5_val.symm))))

/-- Every `2`-cell of `diamondComplex` is either `diamondT1` or `diamondT2`. -/
theorem diamond_cell2_eq_cases (t : diamondComplex.RealizationCell 2) :
    t = diamondT1 ∨ t = diamondT2 := by
  rcases t with ⟨⟨σ, hmem⟩, hcard⟩
  rcases (mem_diamondComplex_iff.mp hmem).2 with h1 | h2
  · have hm := Finset.mem_powersetCard.mpr ⟨h1, hcard⟩
    rw [show ({0, 1, 2} : Finset (Fin 4)).powersetCard 3 = {{0, 1, 2}} by decide,
      Finset.mem_singleton] at hm
    exact Or.inl (RealizationCell.ext (hm.trans diamondT1_val.symm))
  · have hm := Finset.mem_powersetCard.mpr ⟨h2, hcard⟩
    rw [show ({0, 2, 3} : Finset (Fin 4)).powersetCard 3 = {{0, 2, 3}} by decide,
      Finset.mem_singleton] at hm
    exact Or.inr (RealizationCell.ext (hm.trans diamondT2_val.symm))

private theorem diamond_cell2_ne : diamondT1 ≠ diamondT2 := by
  rw [ne_eq, realizationCell_eq_iff_val, diamondT1_val, diamondT2_val]; decide

private theorem diamond_chain2_expand (z : diamondComplex.HilbertChain 2) :
    z = z diamondT1 • diamondComplex.hilbertBasis 2 diamondT1 +
      z diamondT2 • diamondComplex.hilbertBasis 2 diamondT2 := by
  ext t
  change z t = z diamondT1 * diamondComplex.hilbertBasis 2 diamondT1 t +
    z diamondT2 * diamondComplex.hilbertBasis 2 diamondT2 t
  rcases diamond_cell2_eq_cases t with rfl | rfl <;>
    simp [diamond_cell2_ne, diamond_cell2_ne.symm]

/-- Coordinate evaluation of a `0`-cell Hilbert basis element on `diamondComplex`. -/
theorem diamondVertexBasis_apply (v₁ v₂ : diamondComplex.RealizationCell 0) :
    diamondComplex.hilbertBasis 0 v₁ v₂ = if v₂.1.1 = v₁.1.1 then 1 else 0 := by
  split_ifs with h
  · rw [RealizationCell.ext h]; exact diamondComplex.hilbertBasis_apply_self 0 _
  · exact diamondComplex.hilbertBasis_apply_of_ne 0 fun heq ↦ h (congrArg (fun c ↦ c.1.1) heq)

/-- Coordinate evaluation of a `1`-cell Hilbert basis element on `diamondComplex`. -/
theorem diamondEdgeBasis_apply (e₁ e₂ : diamondComplex.RealizationCell 1) :
    diamondComplex.hilbertBasis 1 e₁ e₂ = if e₂.1.1 = e₁.1.1 then 1 else 0 := by
  split_ifs with h
  · rw [RealizationCell.ext h]; exact diamondComplex.hilbertBasis_apply_self 1 _
  · exact diamondComplex.hilbertBasis_apply_of_ne 1 fun heq ↦ h (congrArg (fun c ↦ c.1.1) heq)

/-- Coordinate evaluations at `diamondE1 .. diamondE5` of a linear combination of edge basis
elements on `diamondComplex`. -/
theorem diamondEdgeLinearComb_coords (a₁ a₂ a₃ a₄ a₅ : ℝ) :
    let v : diamondComplex.HilbertChain 1 :=
      a₁ • diamondComplex.hilbertBasis 1 diamondE1 + a₂ • diamondComplex.hilbertBasis 1 diamondE2 +
      a₃ • diamondComplex.hilbertBasis 1 diamondE3 + a₄ • diamondComplex.hilbertBasis 1 diamondE4 +
      a₅ • diamondComplex.hilbertBasis 1 diamondE5
    v diamondE1 = a₁ ∧ v diamondE2 = a₂ ∧ v diamondE3 = a₃ ∧
      v diamondE4 = a₄ ∧ v diamondE5 = a₅ := by
  intro v
  have eval_at : ∀ e : diamondComplex.RealizationCell 1,
      v e = a₁ * (if e.1.1 = {0, 1} then 1 else 0) + a₂ * (if e.1.1 = {1, 2} then 1 else 0) +
        a₃ * (if e.1.1 = {0, 2} then 1 else 0) + a₄ * (if e.1.1 = {0, 3} then 1 else 0) +
        a₅ * (if e.1.1 = {2, 3} then 1 else 0) := fun e ↦ by
    simp only [v, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      diamondEdgeBasis_apply, diamondE1_val, diamondE2_val, diamondE3_val, diamondE4_val,
      diamondE5_val]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eval_at, diamondE1_val]; norm_num [show ({0, 1} : Finset (Fin 4)) ≠ {1, 2} by decide,
      show ({0, 1} : Finset (Fin 4)) ≠ {0, 2} by decide,
      show ({0, 1} : Finset (Fin 4)) ≠ {0, 3} by decide,
      show ({0, 1} : Finset (Fin 4)) ≠ {2, 3} by decide]
  · rw [eval_at, diamondE2_val]; norm_num [show ({1, 2} : Finset (Fin 4)) ≠ {0, 1} by decide,
      show ({1, 2} : Finset (Fin 4)) ≠ {0, 2} by decide,
      show ({1, 2} : Finset (Fin 4)) ≠ {0, 3} by decide,
      show ({1, 2} : Finset (Fin 4)) ≠ {2, 3} by decide]
  · rw [eval_at, diamondE3_val]; norm_num [show ({0, 2} : Finset (Fin 4)) ≠ {0, 1} by decide,
      show ({0, 2} : Finset (Fin 4)) ≠ {1, 2} by decide,
      show ({0, 2} : Finset (Fin 4)) ≠ {0, 3} by decide,
      show ({0, 2} : Finset (Fin 4)) ≠ {2, 3} by decide]
  · rw [eval_at, diamondE4_val]; norm_num [show ({0, 3} : Finset (Fin 4)) ≠ {0, 1} by decide,
      show ({0, 3} : Finset (Fin 4)) ≠ {1, 2} by decide,
      show ({0, 3} : Finset (Fin 4)) ≠ {0, 2} by decide,
      show ({0, 3} : Finset (Fin 4)) ≠ {2, 3} by decide]
  · rw [eval_at, diamondE5_val]; norm_num [show ({2, 3} : Finset (Fin 4)) ≠ {0, 1} by decide,
      show ({2, 3} : Finset (Fin 4)) ≠ {1, 2} by decide,
      show ({2, 3} : Finset (Fin 4)) ≠ {0, 2} by decide,
      show ({2, 3} : Finset (Fin 4)) ≠ {0, 3} by decide]

/-- Evaluation of `(boundaryUp diamondComplex 1)^*` on `diamondT1` and `diamondT2`. -/
theorem diamond_adjoint_boundaryUp_one_eval (x : diamondComplex.HilbertChain 1) :
    ContinuousLinearMap.adjoint (boundaryUp diamondComplex 1) x diamondT1 =
      x diamondE1 + x diamondE2 - x diamondE3 ∧
    ContinuousLinearMap.adjoint (boundaryUp diamondComplex 1) x diamondT2 =
      x diamondE3 - x diamondE4 + x diamondE5 := by
  constructor
  · rw [← diamondComplex.inner_hilbertBasis_left 2 diamondT1,
      ContinuousLinearMap.adjoint_inner_right, boundaryUp_diamondT1, inner_sub_left,
      inner_add_left, inner_hilbertBasis_left, inner_hilbertBasis_left, inner_hilbertBasis_left]
  · rw [← diamondComplex.inner_hilbertBasis_left 2 diamondT2,
      ContinuousLinearMap.adjoint_inner_right, boundaryUp_diamondT2, inner_add_left,
      inner_sub_left, inner_hilbertBasis_left, inner_hilbertBasis_left, inner_hilbertBasis_left]

private theorem diamond_boundaryUp1_linearComb (z : diamondComplex.HilbertChain 2) :
    boundaryUp diamondComplex 1 z =
      z diamondT1 • diamondComplex.hilbertBasis 1 diamondE1 +
      z diamondT1 • diamondComplex.hilbertBasis 1 diamondE2 +
      (-z diamondT1 + z diamondT2) • diamondComplex.hilbertBasis 1 diamondE3 +
      (-z diamondT2) • diamondComplex.hilbertBasis 1 diamondE4 +
      z diamondT2 • diamondComplex.hilbertBasis 1 diamondE5 := by
  conv_lhs => rw [diamond_chain2_expand z]
  rw [map_add, map_smul, map_smul, boundaryUp_diamondT1, boundaryUp_diamondT2]; module

/-- Explicit coordinate formulas for `upCoupling diamondComplex 1` under the initial vertex
labelling. -/
theorem upCoupling_diamond_edges_coords
    (fUp : diamondComplex.HilbertChain 2 → diamondComplex.HilbertChain 2)
    (x : diamondComplex.HilbertChain 1) :
    let y := ContinuousLinearMap.adjoint (boundaryUp diamondComplex 1) x
    upCoupling diamondComplex 1 fUp x diamondE1 = fUp y diamondT1 ∧
    upCoupling diamondComplex 1 fUp x diamondE2 = fUp y diamondT1 ∧
    upCoupling diamondComplex 1 fUp x diamondE3 = -fUp y diamondT1 + fUp y diamondT2 ∧
    upCoupling diamondComplex 1 fUp x diamondE4 = -fUp y diamondT2 ∧
    upCoupling diamondComplex 1 fUp x diamondE5 = fUp y diamondT2 := by
  intro y; rw [upCoupling_apply, diamond_boundaryUp1_linearComb (fUp y)]
  exact diamondEdgeLinearComb_coords _ _ _ _ _

/-- Relabelled boundary of `diamondT1` under `diamondRelabelPerm`. -/
theorem relabelledBoundaryUp_diamondT1 :
    relabelledBoundaryUp diamondComplex diamondRelabelPerm 1
      (diamondComplex.hilbertBasis 2 diamondT1) =
      diamondComplex.hilbertBasis 1 diamondE1 + diamondComplex.hilbertBasis 1 diamondE2 -
        diamondComplex.hilbertBasis 1 diamondE3 := by
  have h1 := DFunLike.congr_fun
    (relabelSignMap_comp_boundaryUp diamondComplex diamondRelabelPerm 1)
    (diamondComplex.hilbertBasis 2 diamondT1)
  simp only [ContinuousLinearMap.comp_apply, relabelSignMap_hilbertBasis,
    simplexSign_diamondT1_relabel, Int.cast_one, one_smul] at h1
  rw [← h1, boundaryUp_diamondT1, map_sub, map_add, relabelSignMap_hilbertBasis,
    relabelSignMap_hilbertBasis, relabelSignMap_hilbertBasis, simplexSign_diamondE1_relabel,
    simplexSign_diamondE2_relabel, simplexSign_diamondE3_relabel]; simp

/-- Relabelled boundary of `diamondT2` under `diamondRelabelPerm`. -/
theorem relabelledBoundaryUp_diamondT2 :
    relabelledBoundaryUp diamondComplex diamondRelabelPerm 1
      (diamondComplex.hilbertBasis 2 diamondT2) =
      -diamondComplex.hilbertBasis 1 diamondE3 + diamondComplex.hilbertBasis 1 diamondE4 +
        diamondComplex.hilbertBasis 1 diamondE5 := by
  have h1 := DFunLike.congr_fun
    (relabelSignMap_comp_boundaryUp diamondComplex diamondRelabelPerm 1)
    (diamondComplex.hilbertBasis 2 diamondT2)
  simp only [ContinuousLinearMap.comp_apply, relabelSignMap_hilbertBasis,
    simplexSign_diamondT2_relabel, Int.cast_neg, Int.cast_one] at h1
  have hneg := h1.symm
  rw [map_smul, boundaryUp_diamondT2, map_add, map_sub, relabelSignMap_hilbertBasis,
    relabelSignMap_hilbertBasis, relabelSignMap_hilbertBasis] at hneg
  simp only [simplexSign_diamondE3_relabel, simplexSign_diamondE4_relabel,
    simplexSign_diamondE5_relabel, Int.cast_one, Int.cast_neg, one_smul, neg_smul] at hneg
  rw [neg_eq_iff_eq_neg] at hneg; rw [hneg]; abel

/-- Evaluation of `(relabelledBoundaryUp diamondComplex diamondRelabelPerm 1)^*` on `diamondT1` and
`diamondT2`. -/
theorem diamond_adjoint_relabelledBoundaryUp_one_eval (x : diamondComplex.HilbertChain 1) :
    ContinuousLinearMap.adjoint
      (relabelledBoundaryUp diamondComplex diamondRelabelPerm 1) x diamondT1 =
      x diamondE1 + x diamondE2 - x diamondE3 ∧
    ContinuousLinearMap.adjoint
      (relabelledBoundaryUp diamondComplex diamondRelabelPerm 1) x diamondT2 =
      -x diamondE3 + x diamondE4 + x diamondE5 := by
  refine ⟨?_, ?_⟩
  · rw [← diamondComplex.inner_hilbertBasis_left 2 diamondT1,
      ContinuousLinearMap.adjoint_inner_right, relabelledBoundaryUp_diamondT1, inner_sub_left,
      inner_add_left, inner_hilbertBasis_left, inner_hilbertBasis_left, inner_hilbertBasis_left]
  · rw [← diamondComplex.inner_hilbertBasis_left 2 diamondT2,
      ContinuousLinearMap.adjoint_inner_right, relabelledBoundaryUp_diamondT2, inner_add_left,
      inner_add_left, inner_neg_left, inner_hilbertBasis_left, inner_hilbertBasis_left,
      inner_hilbertBasis_left]

private theorem diamond_relabelledBoundaryUp1_linearComb (z : diamondComplex.HilbertChain 2) :
    relabelledBoundaryUp diamondComplex diamondRelabelPerm 1 z =
      z diamondT1 • diamondComplex.hilbertBasis 1 diamondE1 +
      z diamondT1 • diamondComplex.hilbertBasis 1 diamondE2 +
      (-z diamondT1 - z diamondT2) • diamondComplex.hilbertBasis 1 diamondE3 +
      z diamondT2 • diamondComplex.hilbertBasis 1 diamondE4 +
      z diamondT2 • diamondComplex.hilbertBasis 1 diamondE5 := by
  conv_lhs => rw [diamond_chain2_expand z]
  rw [map_add, map_smul, map_smul, relabelledBoundaryUp_diamondT1, relabelledBoundaryUp_diamondT2]
  module

/-- Explicit coordinate formulas for `relabelledUpCoupling` on `diamondComplex` under
`diamondRelabelPerm`. -/
theorem relabelledUpCoupling_diamond_edges_coords
    (fUp : diamondComplex.HilbertChain 2 → diamondComplex.HilbertChain 2)
    (x : diamondComplex.HilbertChain 1) :
    let y := ContinuousLinearMap.adjoint
      (relabelledBoundaryUp diamondComplex diamondRelabelPerm 1) x
    relabelledUpCoupling diamondComplex diamondRelabelPerm 1 fUp x diamondE1 = fUp y diamondT1 ∧
    relabelledUpCoupling diamondComplex diamondRelabelPerm 1 fUp x diamondE2 = fUp y diamondT1 ∧
    relabelledUpCoupling diamondComplex diamondRelabelPerm 1 fUp x diamondE3 =
      -fUp y diamondT1 - fUp y diamondT2 ∧
    relabelledUpCoupling diamondComplex diamondRelabelPerm 1 fUp x diamondE4 = fUp y diamondT2 ∧
    relabelledUpCoupling diamondComplex diamondRelabelPerm 1 fUp x diamondE5 = fUp y diamondT2 := by
  intro y; rw [relabelledUpCoupling_apply, diamond_relabelledBoundaryUp1_linearComb (fUp y)]
  exact diamondEdgeLinearComb_coords _ _ _ _ _

/-- Under the relabelled ordering on `diamondComplex`, `{x | x diamondE4 = x diamondE5}` is
invariant for every upper coupling map `fUp`. -/
theorem relabelledUpCoupling_diamond_invariant_e4_eq_e5
    (fUp : diamondComplex.HilbertChain 2 → diamondComplex.HilbertChain 2)
    (x : diamondComplex.HilbertChain 1) :
    relabelledUpCoupling diamondComplex diamondRelabelPerm 1 fUp x diamondE4 =
      relabelledUpCoupling diamondComplex diamondRelabelPerm 1 fUp x diamondE5 :=
  (relabelledUpCoupling_diamond_edges_coords fUp x).2.2.2.1.trans
    (relabelledUpCoupling_diamond_edges_coords fUp x).2.2.2.2.symm

/-- Under the original ordering on `diamondComplex`, `{x | x diamondE4 = x diamondE5}` is not
invariant for `upCoupling diamondComplex 1 id`. -/
theorem upCoupling_diamond_not_invariant_e4_eq_e5 :
    ∃ x : diamondComplex.HilbertChain 1, x diamondE4 = x diamondE5 ∧
      upCoupling diamondComplex 1 id x diamondE4 ≠ upCoupling diamondComplex 1 id x diamondE5 := by
  let x := diamondComplex.hilbertBasis 1 diamondE3
  have hx4 : x diamondE4 = 0 := by
    rw [show x = _ from rfl, diamondEdgeBasis_apply, diamondE4_val, diamondE3_val]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
  have hx5 : x diamondE5 = 0 := by
    rw [show x = _ from rfl, diamondEdgeBasis_apply, diamondE5_val, diamondE3_val]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
  have hx3 : x diamondE3 = 1 := diamondComplex.hilbertBasis_apply_self 1 diamondE3
  refine ⟨x, hx4.trans hx5.symm, ?_⟩
  have hc4 := (upCoupling_diamond_edges_coords id x).2.2.2.1
  have hc5 := (upCoupling_diamond_edges_coords id x).2.2.2.2
  dsimp only [id_eq] at hc4 hc5
  rw [hc4, hc5, (diamond_adjoint_boundaryUp_one_eval x).2, hx3, hx4, hx5]; norm_num

/-- Explicit triangle-dynamics comparison on `diamondComplex` between the original and relabelled
orderings for a uniform odd coupling `φ`. -/
theorem downCoupling_diamond_triangles_comparison (φ : ℝ → ℝ) (hφ : Function.Odd φ)
    (x : diamondComplex.HilbertChain 2) :
    let fDown : diamondComplex.HilbertChain 1 → diamondComplex.HilbertChain 1 :=
      fun y ↦ ⟨fun e ↦ φ (y e), Memℓp.all _⟩
    downCoupling diamondComplex 2 fDown x diamondT1 =
      2 * φ (x diamondT1) + φ (x diamondT1 - x diamondT2) ∧
    downCoupling diamondComplex 2 fDown x diamondT2 =
      2 * φ (x diamondT2) + φ (x diamondT2 - x diamondT1) ∧
    relabelledDownCoupling diamondComplex diamondRelabelPerm 2 fDown x diamondT1 =
      2 * φ (x diamondT1) + φ (x diamondT1 + x diamondT2) ∧
    relabelledDownCoupling diamondComplex diamondRelabelPerm 2 fDown x diamondT2 =
      2 * φ (x diamondT2) + φ (x diamondT2 + x diamondT1) := by
  intro fDown
  have hodd_sub : φ (-x diamondT1 + x diamondT2) = -φ (x diamondT1 - x diamondT2) := by
    simpa [show -(x diamondT1 - x diamondT2) = -x diamondT1 + x diamondT2 by ring] using
      hφ (x diamondT1 - x diamondT2)
  have hodd_neg_add : φ (-x diamondT1 - x diamondT2) = -φ (x diamondT1 + x diamondT2) := by
    simpa [show -(x diamondT1 + x diamondT2) = -x diamondT1 - x diamondT2 by ring] using
      hφ (x diamondT1 + x diamondT2)
  have hcB : boundaryUp diamondComplex 1 x diamondE1 = x diamondT1 ∧
      boundaryUp diamondComplex 1 x diamondE2 = x diamondT1 ∧
      boundaryUp diamondComplex 1 x diamondE3 = -x diamondT1 + x diamondT2 ∧
      boundaryUp diamondComplex 1 x diamondE4 = -x diamondT2 ∧
      boundaryUp diamondComplex 1 x diamondE5 = x diamondT2 := by
    rw [diamond_boundaryUp1_linearComb x]; exact diamondEdgeLinearComb_coords _ _ _ _ _
  have hcBrel : relabelledBoundaryUp diamondComplex diamondRelabelPerm 1 x diamondE1 =
        x diamondT1 ∧
      relabelledBoundaryUp diamondComplex diamondRelabelPerm 1 x diamondE2 = x diamondT1 ∧
      relabelledBoundaryUp diamondComplex diamondRelabelPerm 1 x diamondE3 =
        -x diamondT1 - x diamondT2 ∧
      relabelledBoundaryUp diamondComplex diamondRelabelPerm 1 x diamondE4 = x diamondT2 ∧
      relabelledBoundaryUp diamondComplex diamondRelabelPerm 1 x diamondE5 = x diamondT2 := by
    rw [diamond_relabelledBoundaryUp1_linearComb x]; exact diamondEdgeLinearComb_coords _ _ _ _ _
  let B1 := boundaryUp diamondComplex 1 x
  let Brel := relabelledBoundaryUp diamondComplex diamondRelabelPerm 1 x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [downCoupling_succ_apply, (diamond_adjoint_boundaryUp_one_eval (fDown B1)).1]
    change φ (B1 diamondE1) + φ (B1 diamondE2) - φ (B1 diamondE3) = _
    rw [hcB.1, hcB.2.1, hcB.2.2.1, hodd_sub]; ring
  · rw [downCoupling_succ_apply, (diamond_adjoint_boundaryUp_one_eval (fDown B1)).2]
    change φ (B1 diamondE3) - φ (B1 diamondE4) + φ (B1 diamondE5) = _
    rw [hcB.2.2.1, hcB.2.2.2.1, hcB.2.2.2.2,
      show -x diamondT1 + x diamondT2 = x diamondT2 - x diamondT1 by ring, hφ (x diamondT2)]; ring
  · rw [relabelledDownCoupling_succ_apply,
      (diamond_adjoint_relabelledBoundaryUp_one_eval (fDown Brel)).1]
    change φ (Brel diamondE1) + φ (Brel diamondE2) - φ (Brel diamondE3) = _
    rw [hcBrel.1, hcBrel.2.1, hcBrel.2.2.1, hodd_neg_add]; ring
  · rw [relabelledDownCoupling_succ_apply,
      (diamond_adjoint_relabelledBoundaryUp_one_eval (fDown Brel)).2]
    change -φ (Brel diamondE3) + φ (Brel diamondE4) + φ (Brel diamondE5) = _
    rw [hcBrel.2.2.1, hcBrel.2.2.2.1, hcBrel.2.2.2.2, hodd_neg_add, add_comm (x diamondT1)]; ring

/-- Explicit verification of relabelling conjugacy on `diamondComplex` for `d = 1` and `d = 2`. -/
theorem diamond_relabel_conjugacy_check
    {fUp : diamondComplex.HilbertChain 2 → diamondComplex.HilbertChain 2}
    (hfUp : IsComponentwiseOddMap fUp)
    {fDown : diamondComplex.HilbertChain 1 → diamondComplex.HilbertChain 1}
    (hfDown : IsComponentwiseOddMap fDown) :
    relabelSignMap diamondComplex diamondRelabelPerm 1 ∘ upCoupling diamondComplex 1 fUp =
      relabelledUpCoupling diamondComplex diamondRelabelPerm 1 fUp ∘
        relabelSignMap diamondComplex diamondRelabelPerm 1 ∧
    relabelSignMap diamondComplex diamondRelabelPerm 2 ∘ downCoupling diamondComplex 2 fDown =
      relabelledDownCoupling diamondComplex diamondRelabelPerm 2 fDown ∘
        relabelSignMap diamondComplex diamondRelabelPerm 2 :=
  ⟨relabelSignMap_comp_upCoupling diamondComplex diamondRelabelPerm 1 hfUp,
   relabelSignMap_comp_downCoupling_succ diamondComplex diamondRelabelPerm 1 hfDown⟩

end DiamondRelabellingExamples

section SingleTriangleRelabellingExample

/-- Eight-vertex complex generated by `{0, 1, 2}` and all `8` vertices in `Fin 8` (modelling
`[1, 2, 3]` inside an `8`-vertex complex). -/
def fin8TriangleComplex : AbstractSimplicialComplex (Fin 8) where
  faces := {s : Finset (Fin 8) | s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s.card = 1)}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hsub⟩
    refine ⟨hs, fun t hts ht ↦ ⟨ht, hsub.elim (fun h ↦ Or.inl (hts.trans h)) fun h ↦ Or.inr ?_⟩⟩
    have := ht.card_pos; have := Finset.card_le_card hts; omega
  singleton_mem v := ⟨Finset.singleton_nonempty v, Or.inr (Finset.card_singleton v)⟩

/-- `fin8TriangleComplex` has finitely many faces. -/
instance instFiniteFaceFin8TriangleComplex :
    Finite (TauCeti.SetLike.Face fin8TriangleComplex) :=
  Finite.of_injective Subtype.val Subtype.coe_injective

/-- Triangle `t = {0, 1, 2}` (`[1, 2, 3]` in 1-based labels) in `fin8TriangleComplex`. -/
def fin8T : fin8TriangleComplex.RealizationCell 2 :=
  ⟨⟨{0, 1, 2}, Finset.insert_nonempty _ _, Or.inl (by decide)⟩, by decide⟩

/-- Edge `e₁ = {1, 2}` (`[2, 3]` in 1-based labels) in `fin8TriangleComplex`. -/
def fin8E1 : fin8TriangleComplex.RealizationCell 1 :=
  ⟨⟨{1, 2}, Finset.insert_nonempty _ _, Or.inl (by decide)⟩, by decide⟩

/-- Edge `e₂ = {0, 2}` (`[1, 3]` in 1-based labels) in `fin8TriangleComplex`. -/
def fin8E2 : fin8TriangleComplex.RealizationCell 1 :=
  ⟨⟨{0, 2}, Finset.insert_nonempty _ _, Or.inl (by decide)⟩, by decide⟩

/-- Edge `e₃ = {0, 1}` (`[1, 2]` in 1-based labels) in `fin8TriangleComplex`. -/
def fin8E3 : fin8TriangleComplex.RealizationCell 1 :=
  ⟨⟨{0, 1}, Finset.insert_nonempty _ _, Or.inl (by decide)⟩, by decide⟩

/-- Relabelling `0 ↦ 6, 1 ↦ 3, 2 ↦ 7` (`1 ↦ 7, 2 ↦ 4, 3 ↦ 8`), sending `[1, 2, 3]` to
`[4, 7, 8]`. -/
def fin8RelabelPerm : Equiv.Perm (Fin 8) := Equiv.swap 0 6 * Equiv.swap 1 3 * Equiv.swap 2 7

/-- Under `fin8RelabelPerm`, `∂₂[1, 2, 3] = e₁ - e₂ + e₃` becomes
`\tilde{∂}₂[4, 7, 8] = -e₁ + e₂ + e₃`, so the two boundary operators disagree on `t`. -/
theorem boundaryUp_fin8Triangle_relabelling :
    boundaryUp fin8TriangleComplex 1 (fin8TriangleComplex.hilbertBasis 2 fin8T) =
      fin8TriangleComplex.hilbertBasis 1 fin8E1 - fin8TriangleComplex.hilbertBasis 1 fin8E2 +
        fin8TriangleComplex.hilbertBasis 1 fin8E3 ∧
    relabelledBoundaryUp fin8TriangleComplex fin8RelabelPerm 1
      (fin8TriangleComplex.hilbertBasis 2 fin8T) =
      -fin8TriangleComplex.hilbertBasis 1 fin8E1 + fin8TriangleComplex.hilbertBasis 1 fin8E2 +
        fin8TriangleComplex.hilbertBasis 1 fin8E3 ∧
    boundaryUp fin8TriangleComplex 1 (fin8TriangleComplex.hilbertBasis 2 fin8T) ≠
      relabelledBoundaryUp fin8TriangleComplex fin8RelabelPerm 1
        (fin8TriangleComplex.hilbertBasis 2 fin8T) := by
  have hemb : ∀ j : Fin 3, (fin8T.1.1.orderEmbOfFin fin8T.2) j = ![0, 1, 2] j := fun j ↦
    (congrFun (Finset.orderEmbOfFin_unique (f := ![0, 1, 2]) fin8T.2
      (fun i ↦ by fin_cases i <;> decide)
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> revert hab <;> decide)) j).symm
  have hf : fin8T.face 0 = fin8E1 ∧ fin8T.face 1 = fin8E2 ∧ fin8T.face 2 = fin8E3 := by
    refine ⟨?_, ?_, ?_⟩ <;> apply RealizationCell.ext <;>
      (rw [RealizationCell.face_val, realizationCell_vertexEmbedding_eq_orderEmbOfFin, hemb];
        decide)
  have hb : boundaryUp fin8TriangleComplex 1 (fin8TriangleComplex.hilbertBasis 2 fin8T) =
      fin8TriangleComplex.hilbertBasis 1 fin8E1 - fin8TriangleComplex.hilbertBasis 1 fin8E2 +
        fin8TriangleComplex.hilbertBasis 1 fin8E3 := by
    rw [boundaryUp_hilbertBasis, Fin.sum_univ_three, hf.1, hf.2.1, hf.2.2]; simp [sub_eq_add_neg]
  have hs : simplexSign fin8T.1.1 fin8RelabelPerm = -1 ∧
      simplexSign fin8E1.1.1 fin8RelabelPerm = 1 ∧ simplexSign fin8E2.1.1 fin8RelabelPerm = 1 ∧
      simplexSign fin8E3.1.1 fin8RelabelPerm = -1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [simplexSign_eq_neg_one_pow_inversions]; decide)
  have hrel : relabelledBoundaryUp fin8TriangleComplex fin8RelabelPerm 1
      (fin8TriangleComplex.hilbertBasis 2 fin8T) =
      -fin8TriangleComplex.hilbertBasis 1 fin8E1 + fin8TriangleComplex.hilbertBasis 1 fin8E2 +
        fin8TriangleComplex.hilbertBasis 1 fin8E3 := by
    have h1 := DFunLike.congr_fun
      (relabelSignMap_comp_boundaryUp fin8TriangleComplex fin8RelabelPerm 1)
      (fin8TriangleComplex.hilbertBasis 2 fin8T)
    simp only [ContinuousLinearMap.comp_apply, relabelSignMap_hilbertBasis, hs.1, Int.cast_neg,
      Int.cast_one, hb, map_add, map_sub, hs.2.1, hs.2.2.1, hs.2.2.2, one_smul, neg_smul,
      map_neg] at h1
    rw [neg_eq_iff_eq_neg.mp h1.symm]; abel
  refine ⟨hb, hrel, fun heq ↦ ?_⟩
  have heval := congrArg (fun v : fin8TriangleComplex.HilbertChain 1 ↦ v fin8E1) heq
  rw [hb, hrel] at heval
  have hne12 : fin8E1 ≠ fin8E2 := fun h ↦ absurd (congrArg (fun c ↦ c.1.1) h) (by decide)
  have hne13 : fin8E1 ≠ fin8E3 := fun h ↦ absurd (congrArg (fun c ↦ c.1.1) h) (by decide)
  simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_neg, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    fin8TriangleComplex.hilbertBasis_apply_self,
    fin8TriangleComplex.hilbertBasis_apply_of_ne 1 hne12,
    fin8TriangleComplex.hilbertBasis_apply_of_ne 1 hne13] at heval
  norm_num at heval

end SingleTriangleRelabellingExample

end Papers.arxiv_2204_08350
