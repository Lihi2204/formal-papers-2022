module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongzhong Xiao, "Monochromatic quotients,
   products and polynomial sums in the rationals", arXiv:2212.09244,
   https://arxiv.org/abs/2212.09244, DOI: https://doi.org/10.1016/j.disc.2023.113795. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.PiecewiseSyndeticReturn
public import PaperLib.Combinatorics.Ramsey.SetPolynomial
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Topological Recurrence, Piecewise-Syndetic Return, and $\mathrm{IP}_r^*$ Bridges

Paper-specific bridges for Sections 2.2 and 2.3 of Rongzhong Xiao, *Monochromatic quotients,
products and polynomial sums in the rationals* (`arXiv:2212.09244`), proved under standard Lean
axioms on top of `PaperLib.Combinatorics.Ramsey.{SetPolynomial,PiecewiseSyndeticReturn}`.

## Main declarations

- `Papers.arxiv_2212_09244.exists_setPolynomial_faithful_dist_lt` (and additive counterpart):
  Theorem 2.5 stated for faithful actions with `∀ x, p i ∅ • x = x`.
- `Papers.arxiv_2212_09244.exists_minimal_orbitClosure_ne_false` (and additive counterpart):
  Claim 1 stated via `closure (Set.range (mulShift · (Set.indicatorBool A)))`.
- `Papers.arxiv_2212_09244.exists_isPiecewiseSyndeticSet_inter_setOf_mul_setPolynomial`,
  `Papers.arxiv_2212_09244.exists_isAddPiecewiseSyndeticSet_inter_setOf_add_addSetPolynomial`:
  Proposition 2.7 in `{x | p i α * x ∈ A}` and `{x | x + p i α ∈ A}` form.
- `Papers.arxiv_2212_09244.isIPrStar_addPiecewiseSyndetic_finset_polynomial_eval_rat`:
  `Finset (Polynomial ℚ)` specialization of Proposition 2.9 on canonical
  `Set.IsIPrStar`.

## Source correspondence

- `pattern.tex` (`arXiv:2212.09244`), Section 2.2 (lines 150–165):
  set-polynomial definitions and Remark 2.6 reuse `Combinatorics.setMonomialMap`,
  `Combinatorics.IsSetPolynomialOfDegLe`, `Combinatorics.IsSetPolynomial`,
  `Combinatorics.setPolynomialDegree`, `Dynamics.exists_setPolynomial_dist_lt`,
  `Dynamics.exists_mem_open_setPolynomial_dist_lt`,
  `Dynamics.dense_setPolynomial_dist_lt_of_infinite`, and
  `Dynamics.dense_setPolynomial_dist_lt_of_isometry`; Theorem 2.5 (, lines 160–162)
  with `p_i(∅) = Id_X`: `exists_setPolynomial_faithful_dist_lt`.
- Section 2.3 (lines 166–196): Claim 1 (, lines 175–177):
  `exists_minimal_orbitClosure_ne_false`; Proposition 2.7 (, lines 168–170):
  `exists_isPiecewiseSyndeticSet_inter_setOf_mul_setPolynomial`,
  `exists_isAddPiecewiseSyndeticSet_inter_setOf_add_addSetPolynomial`; Definition 2.8 (lines
  186–188) and Proposition 2.9 (, lines 189–191) reuse
  `GroupPolynomial.mulDiff`, `GroupPolynomial.mulDiffList`,
  `GroupPolynomial.IsMulGroupPolynomialOfDegLe`, `GroupPolynomial.IsGroupPolynomialOfDegLe`,
  `GroupPolynomial.isGroupPolynomialOfDegLe_polynomial_eval`,
  `Combinatorics.isMulIPrStar_piecewiseSyndetic_mulGroupPolynomial`,
  `Combinatorics.isIPrStar_addPiecewiseSyndetic_groupPolynomial`, and
  `Combinatorics.isIPrStar_addPiecewiseSyndetic_polynomial_eval`, together with the `Finset`
  bridge `isIPrStar_addPiecewiseSyndetic_finset_polynomial_eval_rat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_09244

open scoped Pointwise SymbolicDynamics.FullShift.MulSubshift SymbolicDynamics.FullShift.Subshift

/-! ### 1. Faithful-Action Topological Multiple Recurrence (Theorem 2.5) -/

/-- Uniform topological multiple recurrence for a faithful group action on a nonempty compact
metric space `X`, assuming `p i ∅` acts as the identity on `X`. -/
@[to_additive exists_addSetPolynomial_faithful_dist_lt
  /-- Uniform topological multiple recurrence for a faithful additive group action on
  a nonempty compact metric space `X`. -/]
theorem exists_setPolynomial_faithful_dist_lt {X G : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [CommGroup G] [MulAction G X] [FaithfulSMul G X] (k d : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {S : Type*}, (N : ℕ∞) ≤ ENat.card S →
      ∀ (p : Fin k → Finset S → G),
        (∀ i : Fin k, Combinatorics.IsSetPolynomial (p i) ∧
          Combinatorics.setPolynomialDegree (p i) ≤ d ∧ ∀ x : X, p i ∅ • x = x) →
        ∃ (x : X) (α : Finset S), α.Nonempty ∧ ∀ i : Fin k, dist x (p i α • x) < ε := by
  obtain ⟨N, hN, hrec⟩ := Dynamics.exists_setPolynomial_dist_lt (X := X) (G := G) k d hε
  refine ⟨N, hN, fun {S} hS p hp ↦ hrec hS p fun i ↦ ⟨(hp i).1, (hp i).2.1, ?_⟩⟩
  exact eq_of_smul_eq_smul (α := X) fun x ↦ by rw [(hp i).2.2 x, one_smul]

/-! ### 2. Orbit Closures, Piecewise-Syndetic Return, and Rational $\mathrm{IP}_r^*$ Bridge -/

/-- Every piecewise syndetic `A ⊆ G` admits a nonzero `x` in the orbit closure of
`Set.indicatorBool A` whose orbit closure is minimal under the shift action. -/
@[to_additive exists_addMinimal_orbitClosure_ne_false
  /-- Every additively piecewise syndetic `A ⊆ G` admits a nonzero `x` in the additive orbit
  closure of `Set.indicatorBool A` whose orbit closure is minimal under the additive shift. -/]
theorem exists_minimal_orbitClosure_ne_false {G : Type*} [CommMonoid G] {A : Set G}
    (hA : Set.IsPiecewiseSyndeticSet A) :
    ∃ x : G → Bool,
      x ∈ closure (Set.range fun g : G ↦
        SymbolicDynamics.FullShift.mulShift g (Set.indicatorBool A)) ∧
      x ≠ (fun _ ↦ false) ∧ (∃ g : G, x g = true) ∧
      MulAction.IsMinimal G (SymbolicDynamics.FullShift.MulSubshift.hull {x}) := by
  obtain ⟨x, hx, hne, hg, hmin⟩ := hA.exists_minimal_hull_ne_false
  have heq :
      (SymbolicDynamics.FullShift.MulSubshift.hull {Set.indicatorBool A} : Set (G → Bool)) =
        closure (Set.range fun g : G ↦
          SymbolicDynamics.FullShift.mulShift g (Set.indicatorBool A)) := by
    rw [SymbolicDynamics.FullShift.MulSubshift.coe_hull]; congr 1; ext y; simp
  exact ⟨x, heq ▸ hx, hne, hg, hmin⟩

@[to_additive neg_vadd_eq_setOf_left_add]
private lemma inv_smul_eq_setOf_mul {G : Type*} [Group G] (g : G) (A : Set G) :
    g⁻¹ • A = {x : G | g * x ∈ A} := by
  rw [← Set.leftPreimageSet_eq_inv_smul, Set.leftPreimageSet_def]

private lemma neg_vadd_eq_setOf_add {G : Type*} [AddCommGroup G] (g : G) (A : Set G) :
    (-g) +ᵥ A = {x : G | x + g ∈ A} := by
  rw [neg_vadd_eq_setOf_left_add]; ext x; simp [add_comm]

/-- Piecewise-syndetic multiple return along bounded-degree set-polynomials
(`{x : G | p i α * x ∈ A}` form). -/
theorem exists_isPiecewiseSyndeticSet_inter_setOf_mul_setPolynomial {G : Type*} [CommGroup G]
    {A : Set G} (hA : Set.IsPiecewiseSyndeticSet A) (k d : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {S : Type*}, (N : ℕ∞) ≤ ENat.card S →
      ∀ (p : Fin k → Finset S → G),
        (∀ i : Fin k, Combinatorics.IsSetPolynomial (p i) ∧
          Combinatorics.setPolynomialDegree (p i) ≤ d ∧ p i ∅ = 1) →
        ∃ α : Finset S, α.Nonempty ∧
          Set.IsPiecewiseSyndeticSet (A ∩ ⋂ i : Fin k, {x : G | p i α * x ∈ A}) := by
  obtain ⟨N, hN, hret⟩ := Combinatorics.exists_isPiecewiseSyndeticSet_inter_setPolynomial hA k d
  exact ⟨N, hN, fun {S} hS p hp ↦ let ⟨α, hα, hps⟩ := hret hS p hp
    ⟨α, hα, by simpa only [inv_smul_eq_setOf_mul] using hps⟩⟩

/-- Additively piecewise-syndetic multiple return along bounded-degree additive set-polynomials
(`{x : G | x + p i α ∈ A}` form). -/
theorem exists_isAddPiecewiseSyndeticSet_inter_setOf_add_addSetPolynomial {G : Type*}
    [AddCommGroup G] {A : Set G} (hA : Set.IsAddPiecewiseSyndeticSet A) (k d : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {S : Type*}, (N : ℕ∞) ≤ ENat.card S →
      ∀ (p : Fin k → Finset S → G),
        (∀ i : Fin k, Combinatorics.IsAddSetPolynomial (p i) ∧
          Combinatorics.addSetPolynomialDegree (p i) ≤ d ∧ p i ∅ = 0) →
        ∃ α : Finset S, α.Nonempty ∧
          Set.IsAddPiecewiseSyndeticSet (A ∩ ⋂ i : Fin k, {x : G | x + p i α ∈ A}) := by
  obtain ⟨N, hN, hret⟩ :=
    Combinatorics.exists_isAddPiecewiseSyndeticSet_inter_addSetPolynomial hA k d
  exact ⟨N, hN, fun {S} hS p hp ↦ let ⟨α, hα, hps⟩ := hret hS p hp
    ⟨α, hα, by simpa only [neg_vadd_eq_setOf_add] using hps⟩⟩

/-- `Finset (Polynomial ℚ)` variant of uniform additive $\mathrm{IP}_r^*$ return on `ℚ`. -/
theorem isIPrStar_addPiecewiseSyndetic_finset_polynomial_eval_rat {A : Set ℚ}
    (hA : Set.IsAddPiecewiseSyndeticSet A) (T d : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ (Q : Finset (Polynomial ℚ)), Q.card ≤ T →
      (∀ q ∈ Q, q.natDegree ≤ d ∧ q.eval 0 = 0) →
      Set.IsIPrStar r {y : ℚ |
        Set.IsAddPiecewiseSyndeticSet (A ∩ ⋂ q ∈ Q, (-q.eval y) +ᵥ A)} := by
  classical
  obtain ⟨r, hr, hret⟩ := Combinatorics.isIPrStar_addPiecewiseSyndetic_polynomial_eval hA T d
  refine ⟨r, hr, fun Q hQT hQ ↦ ?_⟩
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · exact (Set.isIPrStar_univ_of_one_le hr).mono fun y _ ↦ by simpa using hA
  · let e : ↥Q ≃ Fin Q.card := Q.equivFin
    let P : Fin T → Polynomial ℚ := fun i ↦
      if h : i.1 < Q.card then (e.symm ⟨i.1, h⟩).1 else q₀
    have hP : ∀ i : Fin T, (P i).natDegree ≤ d ∧ (P i).eval 0 = 0 := fun i ↦ by
      dsimp only [P]; split_ifs with h
      · exact hQ _ (e.symm ⟨i.1, h⟩).2
      · exact hQ q₀ hq₀
    refine (hret P hP).mono fun y hy ↦ ?_
    have heq : (⋂ i : Fin T, (-(P i).eval y) +ᵥ A) = ⋂ q ∈ Q, (-q.eval y) +ᵥ A := by
      ext x; simp only [Set.mem_iInter]
      refine ⟨fun hx q hq ↦ ?_, fun hx i ↦ ?_⟩
      · have hlt : (e ⟨q, hq⟩).1 < Q.card := (e ⟨q, hq⟩).isLt
        have hPi : P ⟨(e ⟨q, hq⟩).1, lt_of_lt_of_le hlt hQT⟩ = q := by simp [P, hlt]
        simpa only [hPi] using hx ⟨(e ⟨q, hq⟩).1, lt_of_lt_of_le hlt hQT⟩
      · dsimp only [P]; split_ifs with h
        · exact hx _ (e.symm ⟨i.1, h⟩).2
        · exact hx q₀ hq₀
    rwa [Set.mem_ofPred_eq, ← heq]

end Papers.arxiv_2212_09244
