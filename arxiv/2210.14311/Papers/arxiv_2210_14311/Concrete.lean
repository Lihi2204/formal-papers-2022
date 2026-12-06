module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Bowen, "Composite Ramsey theorems via
   trees", arXiv:2210.14311, https://arxiv.org/abs/2210.14311, DOI:
   https://doi.org/10.19086/da.165253. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14311.GeneralGeoLinear

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Concrete Two-Color Composite Ramsey Theorems for `arxiv-2210.14311`

This module formalizes Section 3 of Matt Bowen's *Composite Ramsey theorems via trees*:

- `claim_geo_simple` and `geom2`: the depth-2 Schur color-focusing tree and the 2-color theorem
  for `{a, ab, ac, abc, a + b, a + c, a + bc, a + b + c}` over `ℕ+`.
- `mor`: the shifted multiplication-and-division Ramsey proposition over `PolySpace 1`, deduced
  from `geo_proof` on the singleton geometric Ramsey family.
- `claim_tree_iterated_2` and `iterated_2`: the iterated 2-color focusing tree and the 2-color
  theorem for `{a + b + c, a + bc, a(b + c), abc}` over `ℕ+`.

## Main declarations

- `Papers.«arxiv-2210.14311».claim_geo_simple`, `Papers.«arxiv-2210.14311».geom2`:
  Section 3 geometric two-color composite Ramsey claim and theorem.
- `Papers.«arxiv-2210.14311».divNatPoly1`, `Papers.«arxiv-2210.14311».mor`:
  scalar division by `k : ℕ+` in `PolySpace 1` and the rational-shift Moreira proposition.
- `Papers.«arxiv-2210.14311».claim_tree_iterated_2`, `Papers.«arxiv-2210.14311».iterated_2`:
  Section 3 iterated two-color composite Ramsey claim and theorem.

## Source correspondence

- `main_formatted.tex` (Section 3):
  - Proposition 3.1 (`geom2`) & Claim 3.2 (`geo simple claim`): `geom2`, `claim_geo_simple`.
  - Proposition 3.3 (`iterated 2`) & Claim 3.5 (`tree iterated 2`):
    `iterated_2`, `claim_tree_iterated_2`.
  - Theorem 3.4 (`mor`): `mor`.

## Formalization notes

- `claim_geo_simple` and `geom2` include pairwise sum shifts in `P₀`, `P₁`, and `P₀(d₀) * P₁(d₁)`
  to establish the 8-tuple `{a, ab, ac, abc, a + b, a + c, a + bc, a + b + c}`, strictly
  generalizing the 7-tuple in Proposition 3.1. `claim_tree_iterated_2` explicitly includes
  evaluation consistency on the constituent polynomials `b₀`, `c₀`, `b₁`, `c₁`, and
  `c₁ / ev₀(p₀)` needed by `iterated_2`.
-/

namespace Papers.arxiv_2210_14311

public section

noncomputable section

/-! ### 1. Schur polynomial family and Claim 3.2 / Theorem 3.1 (`geom2`) -/

private lemma exists_pnat_ps_color (c : ℕ+ → Fin 2) :
    ∃ col : Fin 2, Set.IsAddPiecewiseSyndeticSet
      {a : PolySpace 0 | c (polySpaceZeroEquiv.symm a) = col} := by
  classical
  have hcov : (Set.univ : Set (PolySpace 0)) ⊆
      ⋃ col ∈ (Finset.univ : Finset (Fin 2)),
        {a : PolySpace 0 | c (polySpaceZeroEquiv.symm a) = col} :=
    fun a _ ↦ Set.mem_iUnion₂.mpr ⟨c (polySpaceZeroEquiv.symm a), Finset.mem_univ _, rfl⟩
  obtain ⟨col, _, hcol⟩ :=
    lemma_tech PaperLib.Set.isAddCentralSet_univ.isAddPiecewiseSyndeticSet hcov
  exact ⟨col, by rwa [Set.univ_inter] at hcol⟩

private lemma poly0_mul_add (a b c : PolySpace 0) : a * (b + c) = a * b + a * c := by
  apply Subtype.ext
  simp only [polySpace_coe_mul, polySpace_coe_add, mul_add]

private def schurPolyFamily : Set (Finset (PolySpace 1)) :=
  {S : Finset (PolySpace 1) | ∃ b c : PolySpace 1, (S : Set (PolySpace 1)) = {b, c, b * c}}

private lemma schurPolyFamily_ramsey : IsFinsetRamseyOn schurPolyFamily := by
  classical
  rw [isFinsetRamseyOn_def]
  intro r hr c
  let schurRado : RadoSystem :=
    { rows := 1
      cols := 3
      colsNonempty := ⟨0⟩
      mat := Matrix.of fun _ j ↦ Matrix.schurMatrix ℤ () j
      colsCond := by
        let L : (Unit → ℚ) ≃ₗ[ℚ] (Fin 1 → ℚ) :=
          { toFun := fun f _ ↦ f ()
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            invFun := fun f _ ↦ f 0
            left_inv := fun _ ↦ rfl
            right_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl }
        have hL : (Matrix.of fun (_ : Fin 1) j ↦ Matrix.schurMatrix ℤ () j).map
            (Int.cast : ℤ → ℚ) = Matrix.of fun i j ↦ L ((Matrix.schurMatrix ℚ).col j) i := by
          ext i j
          fin_cases j <;> simp [L, Matrix.schurMatrix_apply, Matrix.col]
        rw [hL, Matrix.satisfiesColumnsCondition_comp_linearEquiv_iff]
        exact Matrix.satisfiesColumnsCondition_schurMatrix }
  obtain ⟨t, ht, col, hcol⟩ := schurRado.geomTuplePred_ramsey_succ 0 hr c
  have hmul : t 0 * t 1 = t 2 := by
    apply Subtype.ext
    apply ambientToFrac_injective 1
    have hi := ((RadoSystem.geomTuplePred_iff schurRado).mp ht).2 0
    have hmul_eq : (∏ j : Fin 3, (ambientToFrac 1 (t j).1) ^ schurRado.mat 0 j) =
        (ambientToFrac 1 (t 0).1) * (ambientToFrac 1 (t 1).1) *
          (ambientToFrac 1 (t 2).1)⁻¹ := by
      rw [Fin.prod_univ_three]
      change (ambientToFrac 1 (t 0).1) ^ (Matrix.schurMatrix ℤ () 0) *
          (ambientToFrac 1 (t 1).1) ^ (Matrix.schurMatrix ℤ () 1) *
          (ambientToFrac 1 (t 2).1) ^ (Matrix.schurMatrix ℤ () 2) = _
      simp [Matrix.schurMatrix_apply]
    rw [hmul_eq] at hi
    have hne : ambientToFrac 1 (t 2).1 ≠ 0 := (t 2).2.isPosFrac_ambientToFrac.ne_zero
    have heq := congrArg (· * ambientToFrac 1 (t 2).1) hi
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one, one_mul] at heq
    rw [polySpace_coe_mul, map_mul]
    exact heq
  refine ⟨{t 0, t 1, t 0 * t 1}, ⟨t 0, t 1, by simp⟩, col, fun x hx ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact hcol 0
  · exact hcol 1
  · exact hmul ▸ hcol 2

private lemma eval_pnat_mul {p q : PolySpace 1} {d a b : ℕ+}
    (hp : evalFrac p.1 (polySpaceZeroEquiv d).1 = ambientToFrac 0 (polySpaceZeroEquiv a).1)
    (hq : evalFrac q.1 (polySpaceZeroEquiv d).1 = ambientToFrac 0 (polySpaceZeroEquiv b).1) :
    evalFrac (p * q).1 (polySpaceZeroEquiv d).1 =
      ambientToFrac 0 (polySpaceZeroEquiv (a * b)).1 := by
  rw [polySpace_coe_mul, evalFrac_mul, hp, hq, ← map_mul, polySpaceZeroEquiv_mul,
    polySpace_coe_mul]

private lemma eval_pnat_add {p q : PolySpace 1} {d a b : ℕ+}
    (hp : evalFrac p.1 (polySpaceZeroEquiv d).1 = ambientToFrac 0 (polySpaceZeroEquiv a).1)
    (hq : evalFrac q.1 (polySpaceZeroEquiv d).1 = ambientToFrac 0 (polySpaceZeroEquiv b).1) :
    evalFrac (p + q).1 (polySpaceZeroEquiv d).1 =
      ambientToFrac 0 (polySpaceZeroEquiv (a + b)).1 := by
  rw [polySpace_coe_add, evalFrac_add, hp, hq, ← map_add, polySpaceZeroEquiv_add,
    polySpace_coe_add]

private lemma eval_pnat_unique {p : PolySpace 1} {d a b : ℕ+}
    (ha : evalFrac p.1 (polySpaceZeroEquiv d).1 = ambientToFrac 0 (polySpaceZeroEquiv a).1)
    (hb : evalFrac p.1 (polySpaceZeroEquiv d).1 = ambientToFrac 0 (polySpaceZeroEquiv b).1) :
    a = b :=
  polySpaceZeroEquiv.injective (Subtype.ext (ambientToFrac_injective 0 (ha.symm.trans hb)))

/-- **Claim 3.2 (`geo simple claim`)**: depth-2 geometric Schur color-focusing tree over `ℕ+`
with `i ≤ j ≤ k` shift closure and pairwise sum shifts for `a + b + c`. -/
theorem claim_geo_simple (c : ℕ+ → Fin 2) :
    ∃ (P₀ P₁ : Finset (PolySpace 1)) (d₀ d₁ : ℕ+)
      (ev₀ ev₁ : PolySpace 1 → ℕ+)
      (A_empty : Set ℕ+) (col_empty : Fin 2)
      (A_one : P₀ → Set ℕ+) (col_one : P₀ → Fin 2)
      (A_two : P₀ → P₁ → Set ℕ+) (col_two : P₀ → P₁ → Fin 2),
      (∀ g : PolySpace 1 → Fin 2, ∃ b c : PolySpace 1,
        b ∈ P₁ ∧ c ∈ P₁ ∧ b * c ∈ P₁ ∧ ∃ col : Fin 2, g b = col ∧ g c = col ∧ g (b * c) = col) ∧
      (∀ g : PolySpace 1 → Fin (2 ^ (P₁.card + 1)), ∃ b c : PolySpace 1,
        b ∈ P₀ ∧ c ∈ P₀ ∧ b * c ∈ P₀ ∧
        ∃ col : Fin (2 ^ (P₁.card + 1)), g b = col ∧ g c = col ∧ g (b * c) = col) ∧
      (∀ p ∈ P₀, evalFrac p.1 (polySpaceZeroEquiv d₀).1 =
        ambientToFrac 0 (polySpaceZeroEquiv (ev₀ p)).1) ∧
      (∀ p ∈ P₁, evalFrac p.1 (polySpaceZeroEquiv d₁).1 =
        ambientToFrac 0 (polySpaceZeroEquiv (ev₁ p)).1) ∧
      A_empty.Infinite ∧ (∀ p₀, (A_one p₀).Infinite) ∧ (∀ p₀ p₁, (A_two p₀ p₁).Infinite) ∧
      (∀ x ∈ A_empty, c x = col_empty) ∧
      (∀ x ∈ A_empty, ∀ p₀ ∈ P₀, c (x + ev₀ p₀) = col_empty) ∧
      (∀ x ∈ A_empty, ∀ b₀ ∈ P₀, ∀ c₀ ∈ P₀, c (x + ev₀ b₀ + ev₀ c₀) = col_empty) ∧
      (∀ x ∈ A_empty, ∀ p₀ ∈ P₀, ∀ p₁ ∈ P₁, c (x + ev₀ p₀ * ev₁ p₁) = col_empty) ∧
      (∀ x ∈ A_empty, ∀ b₀ ∈ P₀, ∀ c₀ ∈ P₀, ∀ b₁ ∈ P₁, ∀ c₁ ∈ P₁,
        c (x + ev₀ b₀ * ev₁ b₁ + ev₀ c₀ * ev₁ c₁) = col_empty) ∧
      (∀ p₀ : P₀, ∀ x ∈ A_one p₀, c x = col_one p₀) ∧
      (∀ p₀ : P₀, ∀ x ∈ A_one p₀, ∀ p₁ ∈ P₁, c (x + ev₁ p₁) = col_one p₀) ∧
      (∀ p₀ : P₀, ∀ x ∈ A_one p₀, ∀ b₁ ∈ P₁, ∀ c₁ ∈ P₁,
        c (x + ev₁ b₁ + ev₁ c₁) = col_one p₀) ∧
      (∀ p₀ : P₀, ∀ p₁ : P₁, ∀ x ∈ A_two p₀ p₁, c x = col_two p₀ p₁) ∧
      (∀ p₀ : P₀, A_one p₀ = (fun x ↦ ev₀ p₀.1 * x) '' A_empty) ∧
      (∀ p₀ : P₀, ∀ p₁ : P₁, A_two p₀ p₁ = (fun x ↦ ev₁ p₁.1 * x) '' A_one p₀) := by
  classical
  obtain ⟨P₁, hP₁⟩ := schurPolyFamily_ramsey.exists_finset_ramsey (r := 2) (by decide)
  obtain ⟨P₀, hP₀⟩ := schurPolyFamily_ramsey.exists_finset_ramsey
    (r := 2 ^ (P₁.card + 1)) (Nat.one_le_pow _ _ (by decide))
  obtain ⟨col₀, hPS₀⟩ := exists_pnat_ps_color c
  let Q₀ : Finset (PolySpace 1) := P₀ ∪ (P₀ ×ˢ P₀).image (fun bc ↦ bc.1 + bc.2)
  obtain ⟨d₀_s, eval₀, hEv₀, hA₀_PS⟩ := pvd Q₀ hPS₀
  let d₀ : ℕ+ := polySpaceZeroEquiv.symm d₀_s
  let ev₀ : PolySpace 1 → ℕ+ := fun p ↦ polySpaceZeroEquiv.symm (eval₀ p)
  let A₀ : Set (PolySpace 0) :=
    {a : PolySpace 0 | c (polySpaceZeroEquiv.symm a) = col₀} ∩
      ⋂ q ∈ Q₀, Set.leftAddPreimageSet (eval₀ q)
        {a : PolySpace 0 | c (polySpaceZeroEquiv.symm a) = col₀}
  have _ : Fintype (P₀ → Fin 2) := Pi.instFintype
  let colMap₀ : PolySpace 0 → (P₀ → Fin 2) := fun a p₀ ↦
    c (polySpaceZeroEquiv.symm (eval₀ p₀.1 * a))
  have hcov₀ : A₀ ⊆ ⋃ col ∈ (Finset.univ : Finset (P₀ → Fin 2)),
      {a : PolySpace 0 | colMap₀ a = col} :=
    fun a _ ↦ Set.mem_iUnion₂.mpr ⟨colMap₀ a, Finset.mem_univ _, rfl⟩
  obtain ⟨col₁_tup, _, hA₀'_PS⟩ := lemma_tech hA₀_PS hcov₀
  let A₀' : Set (PolySpace 0) := A₀ ∩ {a : PolySpace 0 | colMap₀ a = col₁_tup}
  let scale₀ (p₀ : PolySpace 1) (q : PolySpace 1) : PolySpace 1 :=
    smulFracPos (ambientToFrac 0 (eval₀ p₀).1) (eval₀ p₀).2.isPosFrac_ambientToFrac q
  let invScale₀ (p₀ : PolySpace 1) (q : PolySpace 1) : PolySpace 1 :=
    smulFracPos (ambientToFrac 0 (eval₀ p₀).1)⁻¹ (eval₀ p₀).2.isPosFrac_ambientToFrac.inv q
  let Q₁ : Finset (PolySpace 1) :=
    P₁ ∪ (P₁ ×ˢ P₁).image (fun bc ↦ bc.1 + bc.2) ∪
      (P₀ ×ˢ P₁).image (fun p ↦ scale₀ p.1 p.2) ∪
      (P₀ ×ˢ P₁).image (fun p ↦ invScale₀ p.1 p.2) ∪
      ((P₀ ×ˢ P₁) ×ˢ (P₀ ×ˢ P₁)).image (fun u ↦ scale₀ u.1.1 u.1.2 + scale₀ u.2.1 u.2.2) ∪
      (P₀ ×ˢ (P₁ ×ˢ P₁)).image (fun u ↦ invScale₀ u.1 (u.2.1 + u.2.2))
  obtain ⟨d₁_s, eval₁, hEv₁, hA₁_PS⟩ := pvd Q₁ hA₀'_PS
  let d₁ : ℕ+ := polySpaceZeroEquiv.symm d₁_s
  let ev₁ : PolySpace 1 → ℕ+ := fun p ↦ polySpaceZeroEquiv.symm (eval₁ p)
  let A₁ : Set (PolySpace 0) := A₀' ∩ ⋂ q ∈ Q₁, Set.leftAddPreimageSet (eval₁ q) A₀'
  have _ : Fintype (P₀ × P₁ → Fin 2) := Pi.instFintype
  let colMap₁ : PolySpace 0 → (P₀ × P₁ → Fin 2) := fun a p ↦
    c (polySpaceZeroEquiv.symm (eval₁ p.2.1 * (eval₀ p.1.1 * a)))
  have hcov₁ : A₁ ⊆ ⋃ col ∈ (Finset.univ : Finset (P₀ × P₁ → Fin 2)),
      {a : PolySpace 0 | colMap₁ a = col} :=
    fun a _ ↦ Set.mem_iUnion₂.mpr ⟨colMap₁ a, Finset.mem_univ _, rfl⟩
  obtain ⟨col₂_tup, _, hAempty_PS⟩ := lemma_tech hA₁_PS hcov₁
  let A_emp_s : Set (PolySpace 0) := A₁ ∩ {a : PolySpace 0 | colMap₁ a = col₂_tup}
  let A_empty : Set ℕ+ := polySpaceZeroEquiv.symm '' A_emp_s
  let A_one : P₀ → Set ℕ+ := fun p₀ ↦ (fun x ↦ ev₀ p₀.1 * x) '' A_empty
  let A_two : P₀ → P₁ → Set ℕ+ := fun p₀ p₁ ↦ (fun x ↦ ev₁ p₁.1 * x) '' A_one p₀
  have hd₀ : polySpaceZeroEquiv d₀ = d₀_s := polySpaceZeroEquiv.apply_symm_apply d₀_s
  have hd₁ : polySpaceZeroEquiv d₁ = d₁_s := polySpaceZeroEquiv.apply_symm_apply d₁_s
  have hEv₀_pnat : ∀ q ∈ Q₀, evalFrac q.1 (polySpaceZeroEquiv d₀).1 =
      ambientToFrac 0 (polySpaceZeroEquiv (ev₀ q)).1 := fun q hq ↦ by
    rw [hd₀, polySpaceZeroEquiv.apply_symm_apply (eval₀ q)]
    exact hEv₀ q hq
  have hEv₁_pnat : ∀ q ∈ Q₁, evalFrac q.1 (polySpaceZeroEquiv d₁).1 =
      ambientToFrac 0 (polySpaceZeroEquiv (ev₁ q)).1 := fun q hq ↦ by
    rw [hd₁, polySpaceZeroEquiv.apply_symm_apply (eval₁ q)]
    exact hEv₁ q hq
  have hAemp_inf : A_emp_s.Infinite := isAddPiecewiseSyndeticSet_infinite hAempty_PS
  have hAempty_inf : A_empty.Infinite := hAemp_inf.image polySpaceZeroEquiv.symm.injective.injOn
  have hsub_A1 : ∀ x ∈ A_empty, polySpaceZeroEquiv x ∈ A₁ := by
    rintro x ⟨a, ha, rfl⟩; simpa using ha.1
  have hsub_A0' : ∀ a ∈ A₁, a ∈ A₀' := fun _ ha ↦ ha.1
  have hsub_A0 : ∀ a ∈ A₀', a ∈ A₀ := fun _ ha ↦ ha.1
  have heval₀_add : ∀ b₀ ∈ P₀, ∀ c₀ ∈ P₀, eval₀ (b₀ + c₀) = eval₀ b₀ + eval₀ c₀ := by
    intro b₀ hb₀ c₀ hc₀
    have hbcQ : b₀ + c₀ ∈ Q₀ := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(b₀, c₀), Finset.mem_product.mpr ⟨hb₀, hc₀⟩, rfl⟩)
    apply Subtype.ext; apply ambientToFrac_injective 0
    rw [polySpace_coe_add, map_add, ← hEv₀ _ hbcQ, polySpace_coe_add, evalFrac_add,
      hEv₀ _ (Finset.mem_union_left _ hb₀), hEv₀ _ (Finset.mem_union_left _ hc₀)]
  have heval₁_add : ∀ b₁ ∈ P₁, ∀ c₁ ∈ P₁, eval₁ (b₁ + c₁) = eval₁ b₁ + eval₁ c₁ := by
    intro b₁ hb₁ c₁ hc₁
    have hbcQ : b₁ + c₁ ∈ Q₁ := by
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(b₁, c₁), Finset.mem_product.mpr ⟨hb₁, hc₁⟩, rfl⟩))
    apply Subtype.ext; apply ambientToFrac_injective 0
    have hbQ : b₁ ∈ Q₁ := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hb₁))))
    have hcQ : c₁ ∈ Q₁ := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hc₁))))
    rw [polySpace_coe_add, map_add, ← hEv₁ _ hbcQ, polySpace_coe_add, evalFrac_add,
      hEv₁ _ hbQ, hEv₁ _ hcQ]
  have heval₁_scale : ∀ p₀ ∈ P₀, ∀ p₁ ∈ P₁,
      eval₁ (scale₀ p₀ p₁) = eval₀ p₀ * eval₁ p₁ := by
    intro p₀ hp₀ p₁ hp₁
    have hsQ : scale₀ p₀ p₁ ∈ Q₁ := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(p₀, p₁), Finset.mem_product.mpr ⟨hp₀, hp₁⟩, rfl⟩))))
    have hp₁Q : p₁ ∈ Q₁ := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp₁))))
    apply Subtype.ext; apply ambientToFrac_injective 0
    rw [polySpace_coe_mul, map_mul, ← hEv₁ _ hsQ, ← hEv₁ _ hp₁Q]
    simp [scale₀, evalFrac_smulPosDenom]
  have heval₁_inv : ∀ p₀ ∈ P₀, ∀ q : PolySpace 1, q ∈ Q₁ →
      invScale₀ p₀ q ∈ Q₁ → eval₀ p₀ * eval₁ (invScale₀ p₀ q) = eval₁ q := by
    intro p₀ _ q hq hinvQ
    apply Subtype.ext; apply ambientToFrac_injective 0
    rw [polySpace_coe_mul, map_mul, ← hEv₁ _ hinvQ, ← hEv₁ _ hq]
    simp only [invScale₀, smulFracPos_coe, evalFrac_smulPosDenom, ← mul_assoc,
      mul_inv_cancel₀ (eval₀ p₀).2.isPosFrac_ambientToFrac.ne_zero, one_mul]
  have heval₁_scale_sum : ∀ b₀ ∈ P₀, ∀ c₀ ∈ P₀, ∀ b₁ ∈ P₁, ∀ c₁ ∈ P₁,
      eval₁ (scale₀ b₀ b₁ + scale₀ c₀ c₁) = eval₀ b₀ * eval₁ b₁ + eval₀ c₀ * eval₁ c₁ := by
    intro b₀ hb₀ c₀ hc₀ b₁ hb₁ c₁ hc₁
    have hsumQ : scale₀ b₀ b₁ + scale₀ c₀ c₁ ∈ Q₁ :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨((b₀, b₁), (c₀, c₁)), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hb₀, hb₁⟩,
          Finset.mem_product.mpr ⟨hc₀, hc₁⟩⟩, rfl⟩))
    have hbQ : scale₀ b₀ b₁ ∈ Q₁ := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(b₀, b₁), Finset.mem_product.mpr ⟨hb₀, hb₁⟩, rfl⟩))))
    have hcQ : scale₀ c₀ c₁ ∈ Q₁ := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(c₀, c₁), Finset.mem_product.mpr ⟨hc₀, hc₁⟩, rfl⟩))))
    apply Subtype.ext; apply ambientToFrac_injective 0
    rw [← hEv₁ _ hsumQ, polySpace_coe_add, evalFrac_add, hEv₁ _ hbQ, hEv₁ _ hcQ,
      heval₁_scale b₀ hb₀ b₁ hb₁, heval₁_scale c₀ hc₀ c₁ hc₁, ← map_add, ← polySpace_coe_add]
  refine ⟨P₀, P₁, d₀, d₁, ev₀, ev₁, A_empty, col₀, A_one, col₁_tup, A_two,
    fun p₀ p₁ ↦ col₂_tup (p₀, p₁),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    obtain ⟨B, ⟨b, c', hB_eq⟩, hsub, col, hcol⟩ := hP₁ g
    have hb : b ∈ B := Finset.mem_coe.mp (hB_eq ▸ by simp)
    have hc' : c' ∈ B := Finset.mem_coe.mp (hB_eq ▸ by simp)
    have hbc' : b * c' ∈ B := Finset.mem_coe.mp (hB_eq ▸ by simp)
    refine ⟨b, c', hsub hb, hsub hc', hsub hbc', col, hcol b hb, hcol c' hc', hcol (b * c') hbc'⟩
  · intro g
    obtain ⟨B, ⟨b, c', hB_eq⟩, hsub, col, hcol⟩ := hP₀ g
    have hb : b ∈ B := Finset.mem_coe.mp (hB_eq ▸ by simp)
    have hc' : c' ∈ B := Finset.mem_coe.mp (hB_eq ▸ by simp)
    have hbc' : b * c' ∈ B := Finset.mem_coe.mp (hB_eq ▸ by simp)
    refine ⟨b, c', hsub hb, hsub hc', hsub hbc', col, hcol b hb, hcol c' hc', hcol (b * c') hbc'⟩
  · exact fun p hp ↦ hEv₀_pnat p (Finset.mem_union_left _ hp)
  · exact fun p hp ↦ hEv₁_pnat p (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp)))))
  · exact hAempty_inf
  · exact fun p₀ ↦ hAempty_inf.image (mul_right_injective (ev₀ p₀.1)).injOn
  · exact fun p₀ p₁ ↦ (hAempty_inf.image (mul_right_injective (ev₀ p₀.1)).injOn).image
      (mul_right_injective (ev₁ p₁.1)).injOn
  · intro x hx
    simpa only [Set.mem_ofPred_eq, polySpaceZeroEquiv.symm_apply_apply] using
      (hsub_A0 _ (hsub_A0' _ (hsub_A1 x hx))).1
  · intro x hx p₀ hp₀
    have ha0 := hsub_A0 _ (hsub_A0' _ (hsub_A1 x hx))
    have hmem := Set.mem_iInter₂.mp ha0.2 p₀ (Finset.mem_union_left _ hp₀)
    rw [Set.mem_leftAddPreimageSet_iff] at hmem
    have hshift : eval₀ p₀ + polySpaceZeroEquiv x = polySpaceZeroEquiv (x + ev₀ p₀) := by
      rw [polySpaceZeroEquiv_add, add_comm, polySpaceZeroEquiv.apply_symm_apply]
    rw [hshift] at hmem
    simpa only [Set.mem_ofPred_eq, Equiv.symm_apply_apply] using hmem
  · intro x hx b₀ hb₀ c₀ hc₀
    have ha0 := hsub_A0 _ (hsub_A0' _ (hsub_A1 x hx))
    have hbcQ : b₀ + c₀ ∈ Q₀ := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(b₀, c₀), Finset.mem_product.mpr ⟨hb₀, hc₀⟩, rfl⟩)
    have hmem := Set.mem_iInter₂.mp ha0.2 (b₀ + c₀) hbcQ
    rw [Set.mem_leftAddPreimageSet_iff, heval₀_add b₀ hb₀ c₀ hc₀] at hmem
    have hshift : eval₀ b₀ + eval₀ c₀ + polySpaceZeroEquiv x =
        polySpaceZeroEquiv (x + ev₀ b₀ + ev₀ c₀) := by
      simp only [polySpaceZeroEquiv_add, ev₀, polySpaceZeroEquiv.apply_symm_apply]
      rw [add_comm _ (polySpaceZeroEquiv x), ← add_assoc]
    rw [hshift] at hmem
    simpa only [Set.mem_ofPred_eq, Equiv.symm_apply_apply] using hmem
  · intro x hx p₀ hp₀ p₁ hp₁
    have ha1 := hsub_A1 x hx
    have hsQ : scale₀ p₀ p₁ ∈ Q₁ := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(p₀, p₁), Finset.mem_product.mpr ⟨hp₀, hp₁⟩, rfl⟩))))
    have ha0' := Set.mem_iInter₂.mp ha1.2 (scale₀ p₀ p₁) hsQ
    rw [Set.mem_leftAddPreimageSet_iff] at ha0'
    have hmem := (hsub_A0 _ ha0').1
    rw [heval₁_scale p₀ hp₀ p₁ hp₁] at hmem
    have hshift : eval₀ p₀ * eval₁ p₁ + polySpaceZeroEquiv x =
        polySpaceZeroEquiv (x + ev₀ p₀ * ev₁ p₁) := by
      simp only [polySpaceZeroEquiv_add, polySpaceZeroEquiv_mul, ev₀, ev₁,
        polySpaceZeroEquiv.apply_symm_apply]
      rw [add_comm]
    rw [hshift] at hmem
    simpa only [Set.mem_ofPred_eq, Equiv.symm_apply_apply] using hmem
  · intro x hx b₀ hb₀ c₀ hc₀ b₁ hb₁ c₁ hc₁
    have ha1 := hsub_A1 x hx
    have hsumQ : scale₀ b₀ b₁ + scale₀ c₀ c₁ ∈ Q₁ :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨((b₀, b₁), (c₀, c₁)), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hb₀, hb₁⟩,
          Finset.mem_product.mpr ⟨hc₀, hc₁⟩⟩, rfl⟩))
    have ha0' := Set.mem_iInter₂.mp ha1.2 _ hsumQ
    rw [Set.mem_leftAddPreimageSet_iff] at ha0'
    have hmem := (hsub_A0 _ ha0').1
    rw [heval₁_scale_sum b₀ hb₀ c₀ hc₀ b₁ hb₁ c₁ hc₁] at hmem
    have hshift : eval₀ b₀ * eval₁ b₁ + eval₀ c₀ * eval₁ c₁ + polySpaceZeroEquiv x =
        polySpaceZeroEquiv (x + ev₀ b₀ * ev₁ b₁ + ev₀ c₀ * ev₁ c₁) := by
      simp only [polySpaceZeroEquiv_add, polySpaceZeroEquiv_mul, ev₀, ev₁,
        polySpaceZeroEquiv.apply_symm_apply]
      rw [add_comm _ (polySpaceZeroEquiv x), ← add_assoc]
    rw [hshift] at hmem
    simpa only [Set.mem_ofPred_eq, Equiv.symm_apply_apply] using hmem
  · rintro p₀ _ ⟨x, hx, rfl⟩
    have ha0' := hsub_A0' _ (hsub_A1 x hx)
    have hcol := congrFun ha0'.2 p₀
    have hshift : polySpaceZeroEquiv (ev₀ p₀.1 * x) = eval₀ p₀.1 * polySpaceZeroEquiv x := by
      rw [polySpaceZeroEquiv_mul, polySpaceZeroEquiv.apply_symm_apply]
    dsimp only [colMap₀] at hcol
    rw [← hshift, polySpaceZeroEquiv.symm_apply_apply] at hcol
    exact hcol
  · rintro p₀ _ ⟨x, hx, rfl⟩ p₁ hp₁
    have ha1 := hsub_A1 x hx
    have hpQ : p₁ ∈ Q₁ := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp₁))))
    have hinvQ : invScale₀ p₀.1 p₁ ∈ Q₁ := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(p₀.1, p₁), Finset.mem_product.mpr ⟨p₀.2, hp₁⟩, rfl⟩)))
    have ha0' := Set.mem_iInter₂.mp ha1.2 (invScale₀ p₀.1 p₁) hinvQ
    rw [Set.mem_leftAddPreimageSet_iff] at ha0'
    have hcol := congrFun ha0'.2 p₀
    have hmul : eval₀ p₀.1 * (eval₁ (invScale₀ p₀.1 p₁) + polySpaceZeroEquiv x) =
        polySpaceZeroEquiv (ev₀ p₀.1 * x + ev₁ p₁) := by
      rw [poly0_mul_add, heval₁_inv p₀.1 p₀.2 p₁ hpQ hinvQ, polySpaceZeroEquiv_add,
        polySpaceZeroEquiv_mul, polySpaceZeroEquiv.apply_symm_apply,
        polySpaceZeroEquiv.apply_symm_apply, add_comm]
    dsimp only [colMap₀] at hcol
    rw [hmul, polySpaceZeroEquiv.symm_apply_apply] at hcol
    exact hcol
  · rintro p₀ _ ⟨x, hx, rfl⟩ b₁ hb₁ c₁ hc₁
    have ha1 := hsub_A1 x hx
    have hbcQ : b₁ + c₁ ∈ Q₁ := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(b₁, c₁), Finset.mem_product.mpr ⟨hb₁, hc₁⟩, rfl⟩)))))
    have hinvQ : invScale₀ p₀.1 (b₁ + c₁) ∈ Q₁ := Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(p₀.1, (b₁, c₁)), Finset.mem_product.mpr ⟨p₀.2, Finset.mem_product.mpr ⟨hb₁, hc₁⟩⟩, rfl⟩)
    have ha0' := Set.mem_iInter₂.mp ha1.2 (invScale₀ p₀.1 (b₁ + c₁)) hinvQ
    rw [Set.mem_leftAddPreimageSet_iff] at ha0'
    have hcol := congrFun ha0'.2 p₀
    have hmul : eval₀ p₀.1 * (eval₁ (invScale₀ p₀.1 (b₁ + c₁)) + polySpaceZeroEquiv x) =
        polySpaceZeroEquiv (ev₀ p₀.1 * x + ev₁ b₁ + ev₁ c₁) := by
      rw [poly0_mul_add, heval₁_inv p₀.1 p₀.2 (b₁ + c₁) hbcQ hinvQ, heval₁_add b₁ hb₁ c₁ hc₁]
      simp only [polySpaceZeroEquiv_add, polySpaceZeroEquiv_mul, ev₀, ev₁,
        polySpaceZeroEquiv.apply_symm_apply]
      rw [add_comm (eval₁ b₁ + eval₁ c₁), ← add_assoc]
    dsimp only [colMap₀] at hcol
    rw [hmul, polySpaceZeroEquiv.symm_apply_apply] at hcol
    exact hcol
  · rintro p₀ p₁ _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hx
    have hcol := congrFun ha.2 (p₀, p₁)
    have hshift : polySpaceZeroEquiv (ev₁ p₁.1 * (ev₀ p₀.1 * polySpaceZeroEquiv.symm a)) =
        eval₁ p₁.1 * (eval₀ p₀.1 * a) := by
      simp only [polySpaceZeroEquiv_mul, ev₀, ev₁, polySpaceZeroEquiv.apply_symm_apply]
    dsimp only [colMap₁] at hcol
    rw [← hshift, polySpaceZeroEquiv.symm_apply_apply] at hcol
    exact hcol
  · exact fun _ ↦ rfl
  · exact fun _ _ ↦ rfl

/-- **Proposition 3.1 (`geom2`)**: every 2-coloring of `ℕ+` contains a monochromatic configuration
`{a, a*b, a*c, a*b*c, a + b, a + c, a + b*c, a + b + c}`. -/
theorem geom2 (c : ℕ+ → Fin 2) :
    ∃ a b c' : ℕ+, ∃ col : Fin 2,
      c a = col ∧ c (a * b) = col ∧ c (a * c') = col ∧ c (a * b * c') = col ∧
      c (a + b) = col ∧ c (a + c') = col ∧ c (a + b * c') = col ∧ c (a + b + c') = col := by
  classical
  obtain ⟨P₀, P₁, d₀, d₁, ev₀, ev₁, A_empty, col_empty, A_one, col_one, A_two, col_two,
    hRam₁, hRam₀, hEv₀, hEv₁, hInfE, _, _, hEc, hEadd, hEsum, hEprod, hEprodSum,
    hOc, hOadd, hOsum, hTc, hA1eq, hA2eq⟩ := claim_geo_simple c
  have hev₀_mul : ∀ b₀ ∈ P₀, ∀ c₀ ∈ P₀, b₀ * c₀ ∈ P₀ →
      ev₀ (b₀ * c₀) = ev₀ b₀ * ev₀ c₀ := fun b₀ hb₀ c₀ hc₀ hbc ↦
    eval_pnat_unique (hEv₀ _ hbc) (eval_pnat_mul (hEv₀ _ hb₀) (hEv₀ _ hc₀))
  have hev₁_mul : ∀ b₁ ∈ P₁, ∀ c₁ ∈ P₁, b₁ * c₁ ∈ P₁ →
      ev₁ (b₁ * c₁) = ev₁ b₁ * ev₁ c₁ := fun b₁ hb₁ c₁ hc₁ hbc ↦
    eval_pnat_unique (hEv₁ _ hbc) (eval_pnat_mul (hEv₁ _ hb₁) (hEv₁ _ hc₁))
  let γ := Fin 2 × (P₁ → Fin 2)
  have hγcard : Fintype.card γ = 2 ^ (P₁.card + 1) := by
    simp [γ, Fintype.card_prod, pow_succ']
  let eγ : γ ≃ Fin (2 ^ (P₁.card + 1)) := Fintype.equivFinOfCardEq hγcard
  let g₀ : PolySpace 1 → Fin (2 ^ (P₁.card + 1)) := fun p ↦
    if hp : p ∈ P₀ then eγ (col_one ⟨p, hp⟩, fun q ↦ col_two ⟨p, hp⟩ q) else 0
  obtain ⟨b₀, c₀, hb₀, hc₀, hbc₀, colg₀, hg_b, hg_c, hg_bc⟩ := hRam₀ g₀
  let col₁_val := (eγ.symm colg₀).1
  let f₂ := (eγ.symm colg₀).2
  have hEq_b : (col_one ⟨b₀, hb₀⟩, fun q ↦ col_two ⟨b₀, hb₀⟩ q) = (col₁_val, f₂) := by
    have h : eγ (col_one ⟨b₀, hb₀⟩, fun q ↦ col_two ⟨b₀, hb₀⟩ q) = colg₀ := by
      simpa [g₀, hb₀] using hg_b
    simpa [col₁_val, f₂] using congrArg eγ.symm h
  have hEq_c : (col_one ⟨c₀, hc₀⟩, fun q ↦ col_two ⟨c₀, hc₀⟩ q) = (col₁_val, f₂) := by
    have h : eγ (col_one ⟨c₀, hc₀⟩, fun q ↦ col_two ⟨c₀, hc₀⟩ q) = colg₀ := by
      simpa [g₀, hc₀] using hg_c
    simpa [col₁_val, f₂] using congrArg eγ.symm h
  have hEq_bc : (col_one ⟨b₀ * c₀, hbc₀⟩, fun q ↦ col_two ⟨b₀ * c₀, hbc₀⟩ q) = (col₁_val, f₂) := by
    have h : eγ (col_one ⟨b₀ * c₀, hbc₀⟩, fun q ↦ col_two ⟨b₀ * c₀, hbc₀⟩ q) = colg₀ := by
      simpa [g₀, hbc₀] using hg_bc
    simpa [col₁_val, f₂] using congrArg eγ.symm h
  have hcol1_b : col_one ⟨b₀, hb₀⟩ = col₁_val := congrArg Prod.fst hEq_b
  have hcol1_c : col_one ⟨c₀, hc₀⟩ = col₁_val := congrArg Prod.fst hEq_c
  have hcol1_bc : col_one ⟨b₀ * c₀, hbc₀⟩ = col₁_val := congrArg Prod.fst hEq_bc
  have hcol2_b : ∀ q, col_two ⟨b₀, hb₀⟩ q = f₂ q := fun q ↦ congrFun (congrArg Prod.snd hEq_b) q
  have hcol2_c : ∀ q, col_two ⟨c₀, hc₀⟩ q = f₂ q := fun q ↦ congrFun (congrArg Prod.snd hEq_c) q
  have hcol2_bc : ∀ q, col_two ⟨b₀ * c₀, hbc₀⟩ q = f₂ q :=
    fun q ↦ congrFun (congrArg Prod.snd hEq_bc) q
  have hbc0_mul : ev₀ (b₀ * c₀) = ev₀ b₀ * ev₀ c₀ := hev₀_mul b₀ hb₀ c₀ hc₀ hbc₀
  by_cases hCase1 : col₁_val = col_empty
  · obtain ⟨a, ha⟩ := hInfE.nonempty
    have ha_b : ev₀ b₀ * a ∈ A_one ⟨b₀, hb₀⟩ := (hA1eq ⟨b₀, hb₀⟩).symm ▸ Set.mem_image_of_mem _ ha
    have ha_c : ev₀ c₀ * a ∈ A_one ⟨c₀, hc₀⟩ := (hA1eq ⟨c₀, hc₀⟩).symm ▸ Set.mem_image_of_mem _ ha
    have ha_bc : ev₀ (b₀ * c₀) * a ∈ A_one ⟨b₀ * c₀, hbc₀⟩ :=
      (hA1eq ⟨b₀ * c₀, hbc₀⟩).symm ▸ Set.mem_image_of_mem _ ha
    refine ⟨a, ev₀ b₀, ev₀ c₀, col_empty, hEc a ha, ?_, ?_, ?_,
      hEadd a ha b₀ hb₀, hEadd a ha c₀ hc₀, ?_, hEsum a ha b₀ hb₀ c₀ hc₀⟩
    · rw [mul_comm a]; exact (hOc ⟨b₀, hb₀⟩ _ ha_b).trans (hcol1_b.trans hCase1)
    · rw [mul_comm a]; exact (hOc ⟨c₀, hc₀⟩ _ ha_c).trans (hcol1_c.trans hCase1)
    · rw [mul_assoc a, mul_comm a, ← hbc0_mul]
      exact (hOc ⟨b₀ * c₀, hbc₀⟩ _ ha_bc).trans (hcol1_bc.trans hCase1)
    · rw [← hbc0_mul]; exact hEadd a ha (b₀ * c₀) hbc₀
  · let g₁ : PolySpace 1 → Fin 2 := fun p ↦ if hp : p ∈ P₁ then f₂ ⟨p, hp⟩ else 0
    obtain ⟨b₁, c₁, hb₁, hc₁, hbc₁, col₂_val, hg1_b, hg1_c, hg1_bc⟩ := hRam₁ g₁
    have hf2_b : f₂ ⟨b₁, hb₁⟩ = col₂_val := by simpa [g₁, hb₁] using hg1_b
    have hf2_c : f₂ ⟨c₁, hc₁⟩ = col₂_val := by simpa [g₁, hc₁] using hg1_c
    have hf2_bc : f₂ ⟨b₁ * c₁, hbc₁⟩ = col₂_val := by simpa [g₁, hbc₁] using hg1_bc
    have hbc1_mul : ev₁ (b₁ * c₁) = ev₁ b₁ * ev₁ c₁ := hev₁_mul b₁ hb₁ c₁ hc₁ hbc₁
    by_cases hCase2 : col₂_val = col₁_val
    · obtain ⟨a₀, ha₀⟩ := hInfE.nonempty
      let a := ev₀ b₀ * a₀
      have ha : a ∈ A_one ⟨b₀, hb₀⟩ := (hA1eq ⟨b₀, hb₀⟩).symm ▸ Set.mem_image_of_mem _ ha₀
      have ha_b : ev₁ b₁ * a ∈ A_two ⟨b₀, hb₀⟩ ⟨b₁, hb₁⟩ :=
        (hA2eq ⟨b₀, hb₀⟩ ⟨b₁, hb₁⟩).symm ▸ Set.mem_image_of_mem _ ha
      have ha_c : ev₁ c₁ * a ∈ A_two ⟨b₀, hb₀⟩ ⟨c₁, hc₁⟩ :=
        (hA2eq ⟨b₀, hb₀⟩ ⟨c₁, hc₁⟩).symm ▸ Set.mem_image_of_mem _ ha
      have ha_bc : ev₁ (b₁ * c₁) * a ∈ A_two ⟨b₀, hb₀⟩ ⟨b₁ * c₁, hbc₁⟩ :=
        (hA2eq ⟨b₀, hb₀⟩ ⟨b₁ * c₁, hbc₁⟩).symm ▸ Set.mem_image_of_mem _ ha
      refine ⟨a, ev₁ b₁, ev₁ c₁, col₁_val, (hOc ⟨b₀, hb₀⟩ a ha).trans hcol1_b, ?_, ?_, ?_,
        (hOadd ⟨b₀, hb₀⟩ a ha b₁ hb₁).trans hcol1_b,
        (hOadd ⟨b₀, hb₀⟩ a ha c₁ hc₁).trans hcol1_b, ?_,
        (hOsum ⟨b₀, hb₀⟩ a ha b₁ hb₁ c₁ hc₁).trans hcol1_b⟩
      · rw [mul_comm a]
        exact (hTc ⟨b₀, hb₀⟩ ⟨b₁, hb₁⟩ _ ha_b).trans ((hcol2_b _).trans (hf2_b.trans hCase2))
      · rw [mul_comm a]
        exact (hTc ⟨b₀, hb₀⟩ ⟨c₁, hc₁⟩ _ ha_c).trans ((hcol2_b _).trans (hf2_c.trans hCase2))
      · rw [mul_assoc a, mul_comm a, ← hbc1_mul]
        exact (hTc ⟨b₀, hb₀⟩ ⟨b₁ * c₁, hbc₁⟩ _ ha_bc).trans
          ((hcol2_b _).trans (hf2_bc.trans hCase2))
      · rw [← hbc1_mul]; exact (hOadd ⟨b₀, hb₀⟩ a ha (b₁ * c₁) hbc₁).trans hcol1_b
    · have hcol2_empty : col₂_val = col_empty := by
        apply Fin.ext
        have h1 : col_empty.1 < 2 := col_empty.isLt
        have h2 : col₁_val.1 < 2 := col₁_val.isLt
        have h3 : col₂_val.1 < 2 := col₂_val.isLt
        have hne1 : col₁_val.1 ≠ col_empty.1 := fun h ↦ hCase1 (Fin.ext h)
        have hne2 : col₂_val.1 ≠ col₁_val.1 := fun h ↦ hCase2 (Fin.ext h)
        omega
      obtain ⟨a, ha⟩ := hInfE.nonempty
      have ha_b : ev₁ b₁ * (ev₀ b₀ * a) ∈ A_two ⟨b₀, hb₀⟩ ⟨b₁, hb₁⟩ :=
        (hA2eq ⟨b₀, hb₀⟩ ⟨b₁, hb₁⟩).symm ▸ Set.mem_image_of_mem _
          ((hA1eq ⟨b₀, hb₀⟩).symm ▸ Set.mem_image_of_mem _ ha)
      have ha_c : ev₁ c₁ * (ev₀ c₀ * a) ∈ A_two ⟨c₀, hc₀⟩ ⟨c₁, hc₁⟩ :=
        (hA2eq ⟨c₀, hc₀⟩ ⟨c₁, hc₁⟩).symm ▸ Set.mem_image_of_mem _
          ((hA1eq ⟨c₀, hc₀⟩).symm ▸ Set.mem_image_of_mem _ ha)
      have ha_bc : ev₁ (b₁ * c₁) * (ev₀ (b₀ * c₀) * a) ∈ A_two ⟨b₀ * c₀, hbc₀⟩ ⟨b₁ * c₁, hbc₁⟩ :=
        (hA2eq ⟨b₀ * c₀, hbc₀⟩ ⟨b₁ * c₁, hbc₁⟩).symm ▸ Set.mem_image_of_mem _
          ((hA1eq ⟨b₀ * c₀, hbc₀⟩).symm ▸ Set.mem_image_of_mem _ ha)
      have hmul_b : a * (ev₀ b₀ * ev₁ b₁) = ev₁ b₁ * (ev₀ b₀ * a) := by ring
      have hmul_c : a * (ev₀ c₀ * ev₁ c₁) = ev₁ c₁ * (ev₀ c₀ * a) := by ring
      have hmul_bc : a * (ev₀ b₀ * ev₁ b₁) * (ev₀ c₀ * ev₁ c₁) =
          ev₁ (b₁ * c₁) * (ev₀ (b₀ * c₀) * a) := by
        rw [hbc0_mul, hbc1_mul]; ring
      have hprod_eq : (ev₀ b₀ * ev₁ b₁) * (ev₀ c₀ * ev₁ c₁) =
          ev₀ (b₀ * c₀) * ev₁ (b₁ * c₁) := by
        rw [hbc0_mul, hbc1_mul]; ring
      refine ⟨a, ev₀ b₀ * ev₁ b₁, ev₀ c₀ * ev₁ c₁, col_empty, hEc a ha, ?_, ?_, ?_,
        hEprod a ha b₀ hb₀ b₁ hb₁, hEprod a ha c₀ hc₀ c₁ hc₁, ?_,
        hEprodSum a ha b₀ hb₀ c₀ hc₀ b₁ hb₁ c₁ hc₁⟩
      · rw [hmul_b]
        exact (hTc ⟨b₀, hb₀⟩ ⟨b₁, hb₁⟩ _ ha_b).trans ((hcol2_b _).trans (hf2_b.trans hcol2_empty))
      · rw [hmul_c]
        exact (hTc ⟨c₀, hc₀⟩ ⟨c₁, hc₁⟩ _ ha_c).trans ((hcol2_c _).trans (hf2_c.trans hcol2_empty))
      · rw [hmul_bc]
        exact (hTc ⟨b₀ * c₀, hbc₀⟩ ⟨b₁ * c₁, hbc₁⟩ _ ha_bc).trans
          ((hcol2_bc _).trans (hf2_bc.trans hcol2_empty))
      · rw [hprod_eq]; exact hEprod a ha (b₀ * c₀) hbc₀ (b₁ * c₁) hbc₁

/-! ### 2. Scalar division in `PolySpace 1` and Theorem 3.4 (`mor`) -/

/-- Divide `p : PolySpace 1` by `k : ℕ+` inside `PolySpace 1`. -/
def divNatPoly1 (p : PolySpace 1) (k : ℕ+) : PolySpace 1 :=
  smulFracPos ((k : PolyFrac 0)⁻¹) (isPosFrac_natCast 0 k).inv p

lemma smul_divNatPoly1 (p : PolySpace 1) (k : ℕ+) :
    (k : ℕ) • (divNatPoly1 p k).1 = p.1 := by
  apply toPoly_injective
  have hk_ne : ((k : ℕ) : PolyFrac 0) ≠ 0 := (isPosFrac_natCast 0 k).ne_zero
  rw [map_nsmul, divNatPoly1, smulFracPos_coe, toPoly_smulPosDenom, nsmul_eq_mul,
    ← Polynomial.C_eq_natCast, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hk_ne,
    Polynomial.C_1, one_mul]

lemma divNatPoly1_one (p : PolySpace 1) : divNatPoly1 p 1 = p := by
  apply Subtype.ext
  simpa using smul_divNatPoly1 p 1

lemma evalFrac_divNatPoly1 (p : PolySpace 1) (k : ℕ+) (d : PolyAmbient 0) :
    evalFrac (divNatPoly1 p k).1 d = ((k : ℕ) : PolyFrac 0)⁻¹ * evalFrac p.1 d := by
  rw [divNatPoly1, smulFracPos_coe, evalFrac_smulPosDenom]

lemma eval_divNatPoly1_mul {p : PolySpace 1} {k : ℕ+} {d a b : ℕ+}
    (ha : evalFrac p.1 (polySpaceZeroEquiv d).1 = ambientToFrac 0 (polySpaceZeroEquiv a).1)
    (hb : evalFrac (divNatPoly1 p k).1 (polySpaceZeroEquiv d).1 =
      ambientToFrac 0 (polySpaceZeroEquiv b).1) :
    k * b = a := by
  apply polySpaceZeroEquiv.injective
  apply Subtype.ext
  apply ambientToFrac_injective 0
  have h1 : ambientToFrac 0 (polySpaceZeroEquiv (k * b)).1 =
      ((k : ℕ) : PolyFrac 0) * evalFrac (divNatPoly1 p k).1 (polySpaceZeroEquiv d).1 := by
    rw [polySpaceZeroEquiv_mul, polySpace_coe_mul, map_mul, hb, polySpaceZeroEquiv_ambientToFrac]
  rw [evalFrac_divNatPoly1, ← mul_assoc, mul_inv_cancel₀ (isPosFrac_natCast 0 k).ne_zero,
    one_mul, ha] at h1
  exact h1

/-- **Theorem 3.4 (`mor`)**: for any finite `F : Finset ℕ+` and any finite coloring of
`PolySpace 1`, there exist `x, y : PolySpace 1` and a color `col` such that `x * y` and all
`x + divNatPoly1 y f` (`f ∈ F`) receive color `col`. -/
theorem mor (F : Finset ℕ+) {r : ℕ} (hr : 1 ≤ r) (c : PolySpace 1 → Fin r) :
    ∃ (x y : PolySpace 1) (col : Fin r),
      c (x * y) = col ∧ ∀ f ∈ F, c (x + divNatPoly1 y f) = col := by
  classical
  let ℬ : ∀ m : ℕ, Set (Fin 1 → PolySpace m) := fun _ ↦ Set.univ
  have hℬ : IsGeomRamseySystem (Fin 1) ℬ :=
    { ramsey_succ := fun m _ _ c' ↦
        ⟨fun _ ↦ varXPos m, Set.mem_univ _, c' (varXPos m), fun _ ↦ rfl⟩
      mul_mem := fun _ _ _ _ _ ↦ Set.mem_univ _
      eval_mem := fun _ _ _ _ _ _ _ ↦ Set.mem_univ _ }
  let P : Finset (PolySpace 2) := F.image fun (f : ℕ+) ↦
    smulFracPos (((f : ℕ) : PolyFrac 1)⁻¹) (isPosFrac_natCast 1 f).inv (varXPos 1)
  obtain ⟨X, b, col, evP, hX, _, _, hXbc, hEv, hAdd⟩ := geo_proof hℬ P hr c
  obtain ⟨x, hx⟩ := hX.nonempty
  let y : PolySpace 1 := b 0
  refine ⟨x, y, col, hXbc x hx 0, fun f hf ↦ ?_⟩
  let pf : PolySpace 2 :=
    smulFracPos (((f : ℕ) : PolyFrac 1)⁻¹) (isPosFrac_natCast 1 f).inv (varXPos 1)
  have hpf : pf ∈ P := Finset.mem_image_of_mem _ hf
  have hev_pf : evP pf y = divNatPoly1 y f := by
    apply Subtype.ext
    apply ambientToFrac_injective 1
    rw [← hEv pf hpf 0]
    have hf_emb : embedFrac 0 ((f : ℕ) : PolyFrac 0) = ((f : ℕ) : PolyFrac 1) := by
      simp [map_natCast]
    have hev_left : evalFrac pf.1 y.1 = ((f : ℕ) : PolyFrac 1)⁻¹ * ambientToFrac 1 y.1 := by
      simp [pf]
    have hev_right : ambientToFrac 1 (divNatPoly1 y f).1 =
        ((f : ℕ) : PolyFrac 1)⁻¹ * ambientToFrac 1 y.1 := by
      rw [divNatPoly1, smulFracPos_coe, ambientToFrac_smulPosDenom, map_inv₀, hf_emb]
    exact hev_left.trans hev_right.symm
  rw [← hev_pf]
  exact hAdd x hx 0 pf hpf

/-! ### 3. Iterated 2-color tree and Proposition 3.3 (`iterated 2`) -/

/-- **Claim 3.5 (`tree iterated 2`)**: depth-2 iterated color-focusing tree over `ℕ+`. -/
theorem claim_tree_iterated_2 (c : ℕ+ → Fin 2) :
    ∃ (P₀ P₁ : Finset (PolySpace 1)) (d₀ d₁ : ℕ+)
      (ev₀ ev₁ : PolySpace 1 → ℕ+)
      (A_empty : Set ℕ+) (col_empty : Fin 2)
      (A_one : P₀ → Set ℕ+) (col_one : P₀ → Fin 2)
      (A_two : P₀ → P₁ → Set ℕ+) (col_two : P₀ → P₁ → Fin 2),
      (∀ g : PolySpace 1 → Fin 2, ∃ b₀ c₀ : PolySpace 1,
        b₀ * c₀ ∈ P₀ ∧ b₀ + c₀ ∈ P₀ ∧ ∃ col : Fin 2, g (b₀ * c₀) = col ∧ g (b₀ + c₀) = col) ∧
      (∀ g : PolySpace 1 → Fin 2, ∃ b₁ c₁ : PolySpace 1,
        b₁ * c₁ ∈ P₁ ∧ b₁ + c₁ ∈ P₁ ∧
        (∀ p₀ ∈ P₀, b₁ + divNatPoly1 c₁ (ev₀ p₀) ∈ P₁) ∧
        ∃ col : Fin 2, g (b₁ * c₁) = col ∧ g (b₁ + c₁) = col ∧
          ∀ p₀ ∈ P₀, g (b₁ + divNatPoly1 c₁ (ev₀ p₀)) = col) ∧
      (∀ p ∈ P₀, evalFrac p.1 (polySpaceZeroEquiv d₀).1 =
        ambientToFrac 0 (polySpaceZeroEquiv (ev₀ p)).1) ∧
      (∀ p ∈ P₁, evalFrac p.1 (polySpaceZeroEquiv d₁).1 =
        ambientToFrac 0 (polySpaceZeroEquiv (ev₁ p)).1) ∧
      (∀ g : PolySpace 1 → Fin 2, ∃ b₀ c₀ : PolySpace 1,
        b₀ * c₀ ∈ P₀ ∧ b₀ + c₀ ∈ P₀ ∧
        evalFrac b₀.1 (polySpaceZeroEquiv d₀).1 = ambientToFrac 0 (polySpaceZeroEquiv (ev₀ b₀)).1 ∧
        evalFrac c₀.1 (polySpaceZeroEquiv d₀).1 = ambientToFrac 0 (polySpaceZeroEquiv (ev₀ c₀)).1 ∧
        ∃ col : Fin 2, g (b₀ * c₀) = col ∧ g (b₀ + c₀) = col) ∧
      (∀ g : PolySpace 1 → Fin 2, ∃ b₁ c₁ : PolySpace 1,
        b₁ * c₁ ∈ P₁ ∧ b₁ + c₁ ∈ P₁ ∧
        (∀ p₀ ∈ P₀, b₁ + divNatPoly1 c₁ (ev₀ p₀) ∈ P₁) ∧
        evalFrac b₁.1 (polySpaceZeroEquiv d₁).1 = ambientToFrac 0 (polySpaceZeroEquiv (ev₁ b₁)).1 ∧
        evalFrac c₁.1 (polySpaceZeroEquiv d₁).1 = ambientToFrac 0 (polySpaceZeroEquiv (ev₁ c₁)).1 ∧
        (∀ p₀ ∈ P₀, evalFrac (divNatPoly1 c₁ (ev₀ p₀)).1 (polySpaceZeroEquiv d₁).1 =
          ambientToFrac 0 (polySpaceZeroEquiv (ev₁ (divNatPoly1 c₁ (ev₀ p₀)))).1) ∧
        ∃ col : Fin 2, g (b₁ * c₁) = col ∧ g (b₁ + c₁) = col ∧
          ∀ p₀ ∈ P₀, g (b₁ + divNatPoly1 c₁ (ev₀ p₀)) = col) ∧
      A_empty.Infinite ∧ (∀ p₀, (A_one p₀).Infinite) ∧ (∀ p₀ p₁, (A_two p₀ p₁).Infinite) ∧
      (∀ x ∈ A_empty, c x = col_empty) ∧
      (∀ x ∈ A_empty, ∀ p₀ ∈ P₀, c (x + ev₀ p₀) = col_empty) ∧
      (∀ x ∈ A_empty, ∀ p₀ ∈ P₀, ∀ p₁ ∈ P₁, c (x + ev₀ p₀ * ev₁ p₁) = col_empty) ∧
      (∀ p₀ : P₀, ∀ x ∈ A_one p₀, c x = col_one p₀) ∧
      (∀ p₀ : P₀, ∀ x ∈ A_one p₀, ∀ p₁ ∈ P₁, c (x + ev₁ p₁) = col_one p₀) ∧
      (∀ p₀ : P₀, ∀ p₁ : P₁, ∀ x ∈ A_two p₀ p₁, c x = col_two p₀ p₁) ∧
      (∀ p₀ : P₀, A_one p₀ = (fun x ↦ ev₀ p₀.1 * x) '' A_empty) ∧
      (∀ p₀ : P₀, ∀ p₁ : P₁, A_two p₀ p₁ = (fun x ↦ ev₁ p₁.1 * x) '' A_one p₀) := by
  classical
  let Fam₀ : Set (Finset (PolySpace 1)) :=
    {S : Finset (PolySpace 1) | ∃ b₀ c₀ : PolySpace 1, S = {b₀ * c₀, b₀ + c₀}}
  have hFam₀ : IsFinsetRamseyOn Fam₀ := by
    rw [isFinsetRamseyOn_def]
    intro r hr c'
    obtain ⟨b₀, c₀, col, hmul, hadd⟩ := mor {1} hr c'
    refine ⟨{b₀ * c₀, b₀ + c₀}, ⟨b₀, c₀, rfl⟩, col, fun x hx ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hmul
    · simpa [divNatPoly1_one] using hadd 1 (Finset.mem_singleton_self 1)
  obtain ⟨P₀, hP₀⟩ := hFam₀.exists_finset_ramsey (r := 2) (by decide)
  let getPair₀ : ∀ S : Finset (PolySpace 1), PolySpace 1 × PolySpace 1 := fun S ↦
    if hS : S ∈ Fam₀ then (hS.choose, hS.choose_spec.choose) else (varXPos 0, varXPos 0)
  let W₀ : Finset (PolySpace 1) :=
    P₀ ∪ P₀.powerset.biUnion fun S ↦ {(getPair₀ S).1, (getPair₀ S).2}
  obtain ⟨col₀, hPS₀⟩ := exists_pnat_ps_color c
  obtain ⟨d₀_s, eval₀, hEv₀, hA₀_PS⟩ := pvd W₀ hPS₀
  let d₀ : ℕ+ := polySpaceZeroEquiv.symm d₀_s
  let ev₀ : PolySpace 1 → ℕ+ := fun p ↦ polySpaceZeroEquiv.symm (eval₀ p)
  let A₀ : Set (PolySpace 0) :=
    {a : PolySpace 0 | c (polySpaceZeroEquiv.symm a) = col₀} ∩
      ⋂ q ∈ W₀, Set.leftAddPreimageSet (eval₀ q)
        {a : PolySpace 0 | c (polySpaceZeroEquiv.symm a) = col₀}
  have _ : Fintype (P₀ → Fin 2) := Pi.instFintype
  let colMap₀ : PolySpace 0 → (P₀ → Fin 2) := fun a p₀ ↦
    c (polySpaceZeroEquiv.symm (eval₀ p₀.1 * a))
  have hcov₀ : A₀ ⊆ ⋃ col ∈ (Finset.univ : Finset (P₀ → Fin 2)),
      {a : PolySpace 0 | colMap₀ a = col} :=
    fun a _ ↦ Set.mem_iUnion₂.mpr ⟨colMap₀ a, Finset.mem_univ _, rfl⟩
  obtain ⟨col₁_tup, _, hA₀'_PS⟩ := lemma_tech hA₀_PS hcov₀
  let A₀' : Set (PolySpace 0) := A₀ ∩ {a : PolySpace 0 | colMap₀ a = col₁_tup}
  let F₁ : Finset ℕ+ := insert 1 (P₀.image ev₀)
  let Fam₁ : Set (Finset (PolySpace 1)) :=
    {S : Finset (PolySpace 1) | ∃ b₁ c₁ : PolySpace 1,
      S = insert (b₁ * c₁) (F₁.image fun f ↦ b₁ + divNatPoly1 c₁ f)}
  have hFam₁ : IsFinsetRamseyOn Fam₁ := by
    rw [isFinsetRamseyOn_def]
    intro r hr c'
    obtain ⟨b₁, c₁, col, hmul, hadd⟩ := mor F₁ hr c'
    refine ⟨insert (b₁ * c₁) (F₁.image fun f ↦ b₁ + divNatPoly1 c₁ f), ⟨b₁, c₁, rfl⟩, col, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxI
    · exact hmul
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hxI
      exact hadd f hf
  obtain ⟨P₁, hP₁⟩ := hFam₁.exists_finset_ramsey (r := 2) (by decide)
  let getPair₁ : ∀ S : Finset (PolySpace 1), PolySpace 1 × PolySpace 1 := fun S ↦
    if hS : S ∈ Fam₁ then (hS.choose, hS.choose_spec.choose) else (varXPos 0, varXPos 0)
  let W₁ : Finset (PolySpace 1) :=
    P₁ ∪ P₁.powerset.biUnion fun S ↦
      {(getPair₁ S).1, (getPair₁ S).2} ∪ F₁.image (fun f ↦ divNatPoly1 (getPair₁ S).2 f)
  let scale₀ (p₀ : PolySpace 1) (q : PolySpace 1) : PolySpace 1 :=
    smulFracPos (ambientToFrac 0 (eval₀ p₀).1) (eval₀ p₀).2.isPosFrac_ambientToFrac q
  let invScale₀ (p₀ : PolySpace 1) (q : PolySpace 1) : PolySpace 1 :=
    smulFracPos (ambientToFrac 0 (eval₀ p₀).1)⁻¹ (eval₀ p₀).2.isPosFrac_ambientToFrac.inv q
  let Q₁ : Finset (PolySpace 1) :=
    W₁ ∪ (P₀ ×ˢ P₁).image (fun p ↦ scale₀ p.1 p.2) ∪
      (P₀ ×ˢ P₁).image (fun p ↦ invScale₀ p.1 p.2)
  obtain ⟨d₁_s, eval₁, hEv₁, hA₁_PS⟩ := pvd Q₁ hA₀'_PS
  let d₁ : ℕ+ := polySpaceZeroEquiv.symm d₁_s
  let ev₁ : PolySpace 1 → ℕ+ := fun p ↦ polySpaceZeroEquiv.symm (eval₁ p)
  let A₁ : Set (PolySpace 0) := A₀' ∩ ⋂ q ∈ Q₁, Set.leftAddPreimageSet (eval₁ q) A₀'
  have _ : Fintype (P₀ × P₁ → Fin 2) := Pi.instFintype
  let colMap₁ : PolySpace 0 → (P₀ × P₁ → Fin 2) := fun a p ↦
    c (polySpaceZeroEquiv.symm (eval₁ p.2.1 * (eval₀ p.1.1 * a)))
  have hcov₁ : A₁ ⊆ ⋃ col ∈ (Finset.univ : Finset (P₀ × P₁ → Fin 2)),
      {a : PolySpace 0 | colMap₁ a = col} :=
    fun a _ ↦ Set.mem_iUnion₂.mpr ⟨colMap₁ a, Finset.mem_univ _, rfl⟩
  obtain ⟨col₂_tup, _, hAempty_PS⟩ := lemma_tech hA₁_PS hcov₁
  let A_emp_s : Set (PolySpace 0) := A₁ ∩ {a : PolySpace 0 | colMap₁ a = col₂_tup}
  let A_empty : Set ℕ+ := polySpaceZeroEquiv.symm '' A_emp_s
  let A_one : P₀ → Set ℕ+ := fun p₀ ↦ (fun x ↦ ev₀ p₀.1 * x) '' A_empty
  let A_two : P₀ → P₁ → Set ℕ+ := fun p₀ p₁ ↦ (fun x ↦ ev₁ p₁.1 * x) '' A_one p₀
  have hd₀ : polySpaceZeroEquiv d₀ = d₀_s := polySpaceZeroEquiv.apply_symm_apply d₀_s
  have hd₁ : polySpaceZeroEquiv d₁ = d₁_s := polySpaceZeroEquiv.apply_symm_apply d₁_s
  have hEv₀_pnat : ∀ q ∈ W₀, evalFrac q.1 (polySpaceZeroEquiv d₀).1 =
      ambientToFrac 0 (polySpaceZeroEquiv (ev₀ q)).1 := fun q hq ↦ by
    rw [hd₀, polySpaceZeroEquiv.apply_symm_apply (eval₀ q)]
    exact hEv₀ q hq
  have hEv₁_pnat : ∀ q ∈ Q₁, evalFrac q.1 (polySpaceZeroEquiv d₁).1 =
      ambientToFrac 0 (polySpaceZeroEquiv (ev₁ q)).1 := fun q hq ↦ by
    rw [hd₁, polySpaceZeroEquiv.apply_symm_apply (eval₁ q)]
    exact hEv₁ q hq
  have hP1_Q1 : ∀ p ∈ P₁, p ∈ Q₁ := fun p hp ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
  have hW1_Q1 : ∀ p ∈ W₁, p ∈ Q₁ := fun p hp ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ hp)
  have hAemp_inf : A_emp_s.Infinite := isAddPiecewiseSyndeticSet_infinite hAempty_PS
  have hAempty_inf : A_empty.Infinite := hAemp_inf.image polySpaceZeroEquiv.symm.injective.injOn
  have hsub_A1 : ∀ x ∈ A_empty, polySpaceZeroEquiv x ∈ A₁ := by
    rintro x ⟨a, ha, rfl⟩; simpa using ha.1
  have hsub_A0' : ∀ a ∈ A₁, a ∈ A₀' := fun _ ha ↦ ha.1
  have hsub_A0 : ∀ a ∈ A₀', a ∈ A₀ := fun _ ha ↦ ha.1
  have heval₁_scale : ∀ p₀ ∈ P₀, ∀ p₁ ∈ P₁,
      eval₁ (scale₀ p₀ p₁) = eval₀ p₀ * eval₁ p₁ := by
    intro p₀ hp₀ p₁ hp₁
    have hsQ : scale₀ p₀ p₁ ∈ Q₁ := Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(p₀, p₁), Finset.mem_product.mpr ⟨hp₀, hp₁⟩, rfl⟩))
    apply Subtype.ext; apply ambientToFrac_injective 0
    rw [polySpace_coe_mul, map_mul, ← hEv₁ _ hsQ, ← hEv₁ _ (hP1_Q1 p₁ hp₁)]
    simp [scale₀, evalFrac_smulPosDenom]
  have heval₁_inv : ∀ p₀ ∈ P₀, ∀ p₁ ∈ P₁,
      eval₀ p₀ * eval₁ (invScale₀ p₀ p₁) = eval₁ p₁ := by
    intro p₀ hp₀ p₁ hp₁
    have hinvQ : invScale₀ p₀ p₁ ∈ Q₁ := Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(p₀, p₁), Finset.mem_product.mpr ⟨hp₀, hp₁⟩, rfl⟩)
    apply Subtype.ext; apply ambientToFrac_injective 0
    rw [polySpace_coe_mul, map_mul, ← hEv₁ _ hinvQ, ← hEv₁ _ (hP1_Q1 p₁ hp₁)]
    simp only [invScale₀, smulFracPos_coe, evalFrac_smulPosDenom, ← mul_assoc,
      mul_inv_cancel₀ (eval₀ p₀).2.isPosFrac_ambientToFrac.ne_zero, one_mul]
  have hWit0 : ∀ g : PolySpace 1 → Fin 2, ∃ b₀ c₀ : PolySpace 1,
      b₀ * c₀ ∈ P₀ ∧ b₀ + c₀ ∈ P₀ ∧
      evalFrac b₀.1 (polySpaceZeroEquiv d₀).1 = ambientToFrac 0 (polySpaceZeroEquiv (ev₀ b₀)).1 ∧
      evalFrac c₀.1 (polySpaceZeroEquiv d₀).1 = ambientToFrac 0 (polySpaceZeroEquiv (ev₀ c₀)).1 ∧
      ∃ col : Fin 2, g (b₀ * c₀) = col ∧ g (b₀ + c₀) = col := by
    intro g
    obtain ⟨S, hS_fam, hSP, col, hcol⟩ := hP₀ g
    let b₀ := (getPair₀ S).1; let c₀ := (getPair₀ S).2
    have hS_eq : S = {b₀ * c₀, b₀ + c₀} := by
      simpa only [b₀, c₀, getPair₀, hS_fam, ↓reduceDIte] using hS_fam.choose_spec.choose_spec
    have hmulP : b₀ * c₀ ∈ P₀ := hSP (hS_eq ▸ by simp)
    have haddP : b₀ + c₀ ∈ P₀ := hSP (hS_eq ▸ by simp)
    have hbW : b₀ ∈ W₀ := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨S, Finset.mem_powerset.mpr hSP, by simp [b₀]⟩)
    have hcW : c₀ ∈ W₀ := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨S, Finset.mem_powerset.mpr hSP, by simp [c₀]⟩)
    exact ⟨b₀, c₀, hmulP, haddP, hEv₀_pnat b₀ hbW, hEv₀_pnat c₀ hcW, col,
      hcol _ (hS_eq ▸ by simp), hcol _ (hS_eq ▸ by simp)⟩
  have hWit1 : ∀ g : PolySpace 1 → Fin 2, ∃ b₁ c₁ : PolySpace 1,
      b₁ * c₁ ∈ P₁ ∧ b₁ + c₁ ∈ P₁ ∧
      (∀ p₀ ∈ P₀, b₁ + divNatPoly1 c₁ (ev₀ p₀) ∈ P₁) ∧
      evalFrac b₁.1 (polySpaceZeroEquiv d₁).1 = ambientToFrac 0 (polySpaceZeroEquiv (ev₁ b₁)).1 ∧
      evalFrac c₁.1 (polySpaceZeroEquiv d₁).1 = ambientToFrac 0 (polySpaceZeroEquiv (ev₁ c₁)).1 ∧
      (∀ p₀ ∈ P₀, evalFrac (divNatPoly1 c₁ (ev₀ p₀)).1 (polySpaceZeroEquiv d₁).1 =
        ambientToFrac 0 (polySpaceZeroEquiv (ev₁ (divNatPoly1 c₁ (ev₀ p₀)))).1) ∧
      ∃ col : Fin 2, g (b₁ * c₁) = col ∧ g (b₁ + c₁) = col ∧
        ∀ p₀ ∈ P₀, g (b₁ + divNatPoly1 c₁ (ev₀ p₀)) = col := by
    intro g
    obtain ⟨S, hS_fam, hSP, col, hcol⟩ := hP₁ g
    let b₁ := (getPair₁ S).1; let c₁ := (getPair₁ S).2
    have hS_eq : S = insert (b₁ * c₁) (F₁.image fun f ↦ b₁ + divNatPoly1 c₁ f) := by
      simpa only [b₁, c₁, getPair₁, hS_fam, ↓reduceDIte] using hS_fam.choose_spec.choose_spec
    have h1F : (1 : ℕ+) ∈ F₁ := Finset.mem_insert_self _ _
    have hpF : ∀ p₀ ∈ P₀, ev₀ p₀ ∈ F₁ := fun p₀ hp₀ ↦
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp₀)
    have hmulP : b₁ * c₁ ∈ P₁ := hSP (hS_eq ▸ Finset.mem_insert_self _ _)
    have haddP : b₁ + c₁ ∈ P₁ := hSP (hS_eq ▸ Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨1, h1F, congrArg (b₁ + ·) (divNatPoly1_one c₁)⟩))
    have hdivP : ∀ p₀ ∈ P₀, b₁ + divNatPoly1 c₁ (ev₀ p₀) ∈ P₁ := fun p₀ hp₀ ↦
      hSP (hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hpF p₀ hp₀)))
    have hbW : b₁ ∈ W₁ := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨S, Finset.mem_powerset.mpr hSP, Finset.mem_union_left _ (by simp [b₁])⟩)
    have hcW : c₁ ∈ W₁ := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨S, Finset.mem_powerset.mpr hSP, Finset.mem_union_left _ (by simp [c₁])⟩)
    have hdivW : ∀ p₀ ∈ P₀, divNatPoly1 c₁ (ev₀ p₀) ∈ W₁ := fun p₀ hp₀ ↦
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, Finset.mem_powerset.mpr hSP,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hpF p₀ hp₀))⟩)
    exact ⟨b₁, c₁, hmulP, haddP, hdivP, hEv₁_pnat b₁ (hW1_Q1 b₁ hbW), hEv₁_pnat c₁ (hW1_Q1 c₁ hcW),
      fun p₀ hp₀ ↦ hEv₁_pnat _ (hW1_Q1 _ (hdivW p₀ hp₀)), col,
      hcol _ (hS_eq ▸ Finset.mem_insert_self _ _),
      hcol _ (hS_eq ▸ Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨1, h1F, congrArg (b₁ + ·) (divNatPoly1_one c₁)⟩)),
      fun p₀ hp₀ ↦ hcol _ (hS_eq ▸ Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (hpF p₀ hp₀)))⟩
  refine ⟨P₀, P₁, d₀, d₁, ev₀, ev₁, A_empty, col₀, A_one, col₁_tup, A_two,
    fun p₀ p₁ ↦ col₂_tup (p₀, p₁),
    fun g ↦ let ⟨b₀, c₀, h1, h2, _, _, r⟩ := hWit0 g; ⟨b₀, c₀, h1, h2, r⟩,
    fun g ↦ let ⟨b₁, c₁, h1, h2, h3, _, _, _, r⟩ := hWit1 g; ⟨b₁, c₁, h1, h2, h3, r⟩,
    fun p hp ↦ hEv₀_pnat p (Finset.mem_union_left _ hp), fun p hp ↦ hEv₁_pnat p (hP1_Q1 p hp),
    hWit0, hWit1, hAempty_inf, fun p₀ ↦ hAempty_inf.image (mul_right_injective (ev₀ p₀.1)).injOn,
    fun p₀ p₁ ↦ (hAempty_inf.image (mul_right_injective (ev₀ p₀.1)).injOn).image
      (mul_right_injective (ev₁ p₁.1)).injOn,
    ?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  · intro x hx
    simpa only [Set.mem_ofPred_eq, polySpaceZeroEquiv.symm_apply_apply] using
      (hsub_A0 _ (hsub_A0' _ (hsub_A1 x hx))).1
  · intro x hx p₀ hp₀
    have ha0 := hsub_A0 _ (hsub_A0' _ (hsub_A1 x hx))
    have hmem := Set.mem_iInter₂.mp ha0.2 p₀ (Finset.mem_union_left _ hp₀)
    rw [Set.mem_leftAddPreimageSet_iff] at hmem
    have hshift : eval₀ p₀ + polySpaceZeroEquiv x = polySpaceZeroEquiv (x + ev₀ p₀) := by
      rw [polySpaceZeroEquiv_add, add_comm, polySpaceZeroEquiv.apply_symm_apply]
    rw [hshift] at hmem
    simpa only [Set.mem_ofPred_eq, Equiv.symm_apply_apply] using hmem
  · intro x hx p₀ hp₀ p₁ hp₁
    have ha1 := hsub_A1 x hx
    have hsQ : scale₀ p₀ p₁ ∈ Q₁ := Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(p₀, p₁), Finset.mem_product.mpr ⟨hp₀, hp₁⟩, rfl⟩))
    have ha0' := Set.mem_iInter₂.mp ha1.2 (scale₀ p₀ p₁) hsQ
    rw [Set.mem_leftAddPreimageSet_iff] at ha0'
    have hmem := (hsub_A0 _ ha0').1
    rw [heval₁_scale p₀ hp₀ p₁ hp₁] at hmem
    have hshift : eval₀ p₀ * eval₁ p₁ + polySpaceZeroEquiv x =
        polySpaceZeroEquiv (x + ev₀ p₀ * ev₁ p₁) := by
      simp only [polySpaceZeroEquiv_add, polySpaceZeroEquiv_mul, ev₀, ev₁,
        polySpaceZeroEquiv.apply_symm_apply]
      rw [add_comm]
    rw [hshift] at hmem
    simpa only [Set.mem_ofPred_eq, Equiv.symm_apply_apply] using hmem
  · rintro p₀ _ ⟨x, hx, rfl⟩
    have ha0' := hsub_A0' _ (hsub_A1 x hx)
    have hcol := congrFun ha0'.2 p₀
    have hshift : polySpaceZeroEquiv (ev₀ p₀.1 * x) = eval₀ p₀.1 * polySpaceZeroEquiv x := by
      rw [polySpaceZeroEquiv_mul, polySpaceZeroEquiv.apply_symm_apply]
    dsimp only [colMap₀] at hcol
    rw [← hshift, polySpaceZeroEquiv.symm_apply_apply] at hcol
    exact hcol
  · rintro p₀ _ ⟨x, hx, rfl⟩ p₁ hp₁
    have ha1 := hsub_A1 x hx
    have hinvQ : invScale₀ p₀.1 p₁ ∈ Q₁ := Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(p₀.1, p₁), Finset.mem_product.mpr ⟨p₀.2, hp₁⟩, rfl⟩)
    have ha0' := Set.mem_iInter₂.mp ha1.2 (invScale₀ p₀.1 p₁) hinvQ
    rw [Set.mem_leftAddPreimageSet_iff] at ha0'
    have hcol := congrFun ha0'.2 p₀
    have hmul : eval₀ p₀.1 * (eval₁ (invScale₀ p₀.1 p₁) + polySpaceZeroEquiv x) =
        polySpaceZeroEquiv (ev₀ p₀.1 * x + ev₁ p₁) := by
      rw [poly0_mul_add, heval₁_inv p₀.1 p₀.2 p₁ hp₁, polySpaceZeroEquiv_add,
        polySpaceZeroEquiv_mul, polySpaceZeroEquiv.apply_symm_apply,
        polySpaceZeroEquiv.apply_symm_apply, add_comm]
    dsimp only [colMap₀] at hcol
    rw [hmul, polySpaceZeroEquiv.symm_apply_apply] at hcol
    exact hcol
  · rintro p₀ p₁ _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hx
    have hcol := congrFun ha.2 (p₀, p₁)
    have hshift : polySpaceZeroEquiv (ev₁ p₁.1 * (ev₀ p₀.1 * polySpaceZeroEquiv.symm a)) =
        eval₁ p₁.1 * (eval₀ p₀.1 * a) := by
      simp only [polySpaceZeroEquiv_mul, ev₀, ev₁, polySpaceZeroEquiv.apply_symm_apply]
    dsimp only [colMap₁] at hcol
    rw [← hshift, polySpaceZeroEquiv.symm_apply_apply] at hcol
    exact hcol

/-- **Proposition 3.3 (`iterated 2`)**: every 2-coloring of `ℕ+` contains a monochromatic set of the
form `{a + b + c, a + b*c, a*(b + c), a*b*c}`. -/
theorem iterated_2 (c : ℕ+ → Fin 2) :
    ∃ a b c' : ℕ+, ∃ col : Fin 2,
      c (a + b + c') = col ∧ c (a + b * c') = col ∧
      c (a * (b + c')) = col ∧ c (a * b * c') = col := by
  classical
  obtain ⟨P₀, P₁, d₀, d₁, ev₀, ev₁, A_empty, col_empty, A_one, col_one, A_two, col_two,
    _, _, hEv₀, hEv₁, hWit0, hWit1, hInfE, _, _, _, hEadd, hEprod,
    hOc, hOadd, hTc, hA1eq, hA2eq⟩ := claim_tree_iterated_2 c
  obtain ⟨b₀, c₀, hmul₀, hadd₀, hEv_b₀, hEv_c₀, col₁_val, hcol_mul₀, hcol_add₀⟩ :=
    hWit0 fun p ↦ if hp : p ∈ P₀ then col_one ⟨p, hp⟩ else 0
  have hcol1_mul : col_one ⟨b₀ * c₀, hmul₀⟩ = col₁_val := by simpa [hmul₀] using hcol_mul₀
  have hcol1_add : col_one ⟨b₀ + c₀, hadd₀⟩ = col₁_val := by simpa [hadd₀] using hcol_add₀
  have hev_mul₀ : ev₀ (b₀ * c₀) = ev₀ b₀ * ev₀ c₀ :=
    eval_pnat_unique (hEv₀ _ hmul₀) (eval_pnat_mul hEv_b₀ hEv_c₀)
  have hev_add₀ : ev₀ (b₀ + c₀) = ev₀ b₀ + ev₀ c₀ :=
    eval_pnat_unique (hEv₀ _ hadd₀) (eval_pnat_add hEv_b₀ hEv_c₀)
  by_cases hCase1 : col₁_val = col_empty
  · obtain ⟨a, ha⟩ := hInfE.nonempty
    have ha_mul : ev₀ (b₀ * c₀) * a ∈ A_one ⟨b₀ * c₀, hmul₀⟩ :=
      (hA1eq ⟨b₀ * c₀, hmul₀⟩).symm ▸ Set.mem_image_of_mem _ ha
    have ha_add : ev₀ (b₀ + c₀) * a ∈ A_one ⟨b₀ + c₀, hadd₀⟩ :=
      (hA1eq ⟨b₀ + c₀, hadd₀⟩).symm ▸ Set.mem_image_of_mem _ ha
    refine ⟨a, ev₀ b₀, ev₀ c₀, col_empty, ?_, ?_, ?_, ?_⟩
    · rw [add_assoc, ← hev_add₀]; exact hEadd a ha (b₀ + c₀) hadd₀
    · rw [← hev_mul₀]; exact hEadd a ha (b₀ * c₀) hmul₀
    · rw [mul_comm a, ← hev_add₀]
      exact (hOc ⟨b₀ + c₀, hadd₀⟩ _ ha_add).trans (hcol1_add.trans hCase1)
    · rw [mul_assoc a, mul_comm a, ← hev_mul₀]
      exact (hOc ⟨b₀ * c₀, hmul₀⟩ _ ha_mul).trans (hcol1_mul.trans hCase1)
  · obtain ⟨b₁, c₁, hmul₁, hadd₁, hdiv₁, hEv_b₁, hEv_c₁, hEv_div, col₂_val,
        hcol_mul₁, hcol_add₁, hcol_div₁⟩ :=
      hWit1 fun p ↦ if hp : p ∈ P₁ then col_two ⟨b₀ + c₀, hadd₀⟩ ⟨p, hp⟩ else 0
    have hcol2_mul : col_two ⟨b₀ + c₀, hadd₀⟩ ⟨b₁ * c₁, hmul₁⟩ = col₂_val := by
      simpa [hmul₁] using hcol_mul₁
    have hcol2_add : col_two ⟨b₀ + c₀, hadd₀⟩ ⟨b₁ + c₁, hadd₁⟩ = col₂_val := by
      simpa [hadd₁] using hcol_add₁
    have hcol2_div : ∀ p₀ ∈ P₀, (hp : b₁ + divNatPoly1 c₁ (ev₀ p₀) ∈ P₁) →
        col_two ⟨b₀ + c₀, hadd₀⟩ ⟨b₁ + divNatPoly1 c₁ (ev₀ p₀), hp⟩ = col₂_val :=
      fun p₀ hp₀ hp ↦ by simpa [hp] using hcol_div₁ p₀ hp₀
    have hev_mul₁ : ev₁ (b₁ * c₁) = ev₁ b₁ * ev₁ c₁ :=
      eval_pnat_unique (hEv₁ _ hmul₁) (eval_pnat_mul hEv_b₁ hEv_c₁)
    have hev_add₁ : ev₁ (b₁ + c₁) = ev₁ b₁ + ev₁ c₁ :=
      eval_pnat_unique (hEv₁ _ hadd₁) (eval_pnat_add hEv_b₁ hEv_c₁)
    by_cases hCase2 : col₂_val = col₁_val
    · obtain ⟨a₀, ha₀⟩ := hInfE.nonempty
      let a := ev₀ (b₀ + c₀) * a₀
      have ha : a ∈ A_one ⟨b₀ + c₀, hadd₀⟩ :=
        (hA1eq ⟨b₀ + c₀, hadd₀⟩).symm ▸ Set.mem_image_of_mem _ ha₀
      have ha_mul : ev₁ (b₁ * c₁) * a ∈ A_two ⟨b₀ + c₀, hadd₀⟩ ⟨b₁ * c₁, hmul₁⟩ :=
        (hA2eq ⟨b₀ + c₀, hadd₀⟩ ⟨b₁ * c₁, hmul₁⟩).symm ▸ Set.mem_image_of_mem _ ha
      have ha_add : ev₁ (b₁ + c₁) * a ∈ A_two ⟨b₀ + c₀, hadd₀⟩ ⟨b₁ + c₁, hadd₁⟩ :=
        (hA2eq ⟨b₀ + c₀, hadd₀⟩ ⟨b₁ + c₁, hadd₁⟩).symm ▸ Set.mem_image_of_mem _ ha
      refine ⟨a, ev₁ b₁, ev₁ c₁, col₁_val, ?_, ?_, ?_, ?_⟩
      · rw [add_assoc, ← hev_add₁]; exact (hOadd ⟨b₀ + c₀, hadd₀⟩ a ha _ hadd₁).trans hcol1_add
      · rw [← hev_mul₁]; exact (hOadd ⟨b₀ + c₀, hadd₀⟩ a ha _ hmul₁).trans hcol1_add
      · rw [mul_comm a, ← hev_add₁]
        exact (hTc ⟨b₀ + c₀, hadd₀⟩ ⟨b₁ + c₁, hadd₁⟩ _ ha_add).trans (hcol2_add.trans hCase2)
      · rw [mul_assoc a, mul_comm a, ← hev_mul₁]
        exact (hTc ⟨b₀ + c₀, hadd₀⟩ ⟨b₁ * c₁, hmul₁⟩ _ ha_mul).trans (hcol2_mul.trans hCase2)
    · have hcol2_empty : col₂_val = col_empty := by
        apply Fin.ext
        have h1 : col_empty.1 < 2 := col_empty.isLt
        have h2 : col₁_val.1 < 2 := col₁_val.isLt
        have h3 : col₂_val.1 < 2 := col₂_val.isLt
        have hne1 : col₁_val.1 ≠ col_empty.1 := fun h ↦ hCase1 (Fin.ext h)
        have hne2 : col₂_val.1 ≠ col₁_val.1 := fun h ↦ hCase2 (Fin.ext h)
        omega
      obtain ⟨a, ha⟩ := hInfE.nonempty
      let p₀ := b₀ + c₀
      let u := b₁ + divNatPoly1 c₁ (ev₀ p₀)
      have huP : u ∈ P₁ := hdiv₁ p₀ hadd₀
      have hev_u : ev₁ u = ev₁ b₁ + ev₁ (divNatPoly1 c₁ (ev₀ p₀)) :=
        eval_pnat_unique (hEv₁ u huP) (eval_pnat_add hEv_b₁ (hEv_div p₀ hadd₀))
      have hdiv_cancel : ev₀ p₀ * ev₁ (divNatPoly1 c₁ (ev₀ p₀)) = ev₁ c₁ :=
        eval_divNatPoly1_mul hEv_c₁ (hEv_div p₀ hadd₀)
      have hsum_eq : ev₀ p₀ * ev₁ b₁ + ev₁ c₁ = ev₀ p₀ * ev₁ u := by
        rw [hev_u, mul_add, hdiv_cancel]
      have hprod_eq : (ev₀ p₀ * ev₁ b₁) * ev₁ c₁ = ev₀ p₀ * ev₁ (b₁ * c₁) := by
        rw [hev_mul₁, mul_assoc]
      have ha_mul : ev₁ (b₁ * c₁) * (ev₀ p₀ * a) ∈ A_two ⟨p₀, hadd₀⟩ ⟨b₁ * c₁, hmul₁⟩ :=
        (hA2eq ⟨p₀, hadd₀⟩ ⟨b₁ * c₁, hmul₁⟩).symm ▸ Set.mem_image_of_mem _
          ((hA1eq ⟨p₀, hadd₀⟩).symm ▸ Set.mem_image_of_mem _ ha)
      have ha_u : ev₁ u * (ev₀ p₀ * a) ∈ A_two ⟨p₀, hadd₀⟩ ⟨u, huP⟩ :=
        (hA2eq ⟨p₀, hadd₀⟩ ⟨u, huP⟩).symm ▸ Set.mem_image_of_mem _
          ((hA1eq ⟨p₀, hadd₀⟩).symm ▸ Set.mem_image_of_mem _ ha)
      refine ⟨a, ev₀ p₀ * ev₁ b₁, ev₁ c₁, col_empty, ?_, ?_, ?_, ?_⟩
      · rw [add_assoc, hsum_eq]; exact hEprod a ha p₀ hadd₀ u huP
      · rw [hprod_eq]; exact hEprod a ha p₀ hadd₀ (b₁ * c₁) hmul₁
      · rw [hsum_eq, show a * (ev₀ p₀ * ev₁ u) = ev₁ u * (ev₀ p₀ * a) by ring]
        exact (hTc ⟨p₀, hadd₀⟩ ⟨u, huP⟩ _ ha_u).trans
          ((hcol2_div p₀ hadd₀ huP).trans hcol2_empty)
      · rw [show a * (ev₀ p₀ * ev₁ b₁) * ev₁ c₁ = ev₁ (b₁ * c₁) * (ev₀ p₀ * a) by
          rw [hev_mul₁]; ring]
        exact (hTc ⟨p₀, hadd₀⟩ ⟨b₁ * c₁, hmul₁⟩ _ ha_mul).trans (hcol2_mul.trans hcol2_empty)

end
end
end Papers.arxiv_2210_14311
