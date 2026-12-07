module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Harrathi, S. Mabrouk, O. Ncib, S.
   Silvestrov, "Malcev Yang-Baxter equation, weighted $\mathcal{O}$-operators on Malcev algebras
   and post-Malcev algebras", arXiv:2206.03629v1, https://arxiv.org/abs/2206.03629. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.Malcev.Alternative
public import Papers.arxiv_2206_03629.AltDefs
public import Papers.arxiv_2206_03629.Defs

/-!
# $A$-Module Malcev Algebras, Weighted Semidirect Products, and Weighted $\mathcal{O}$-Operators

Formalization under standard Lean axioms of Section 4.1 of Harrathi, Mabrouk, Ncib, and
Silvestrov (`arXiv:2206.03629v1`):

- **Weighted semidirect products of $A$-module Malcev algebras**:
  `MalcevSemidirect.satisfiesSagle_iff`, `MalcevSemidirect.semidirectMalcevRing`,
  `MalcevSemidirect.semidirectWeightedMalcevRing`,
  `isMalcevModuleAlgebra_iff_semidirect_malcevRing`, and torsion-free converses.
- **Adjoint and alternative-bimodule constructions**: `adRep_isMalcevModuleAlgebra_of_sagle`,
  `adRep_isMalcevModuleAlgebra`, `altSubRep`, and `IsAltBimoduleAlgebra.isMalcevModuleAlgebra_sub`.
- **Weighted $\mathcal{O}$-operators, graphs, induced Malcev algebras, and Nijenhuis maps**:
  `isWeightedMalcevOOp_neg_one_adRep_id`, `isWeightedMalcevOOp_neg_one_of_idem_hom`,
  `IsWeightedMalcevOOp.smul`, `IsMalcevRotaBaxterOp.neg_wt_sub`, `graphSubmodule`,
  `isWeightedMalcevOOp_iff_graph_closed`, `InducedMalcev`,
  `WeightedMalcevOOpHom.inducedMalcevHom`, `WeightedMalcevOOpEquiv.inducedMalcevEquiv`,
  `isWeightedMalcevOOp_iff_semidirectNijenhuisMap`,
  `exists_weightedOOp_unweighted_graph_not_closed_octonion`,
  `not_isMalcevNijenhuisOp_unweighted_neg_id_octonion`, and
  `not_isMalcevNijenhuisOp_same_sign_id_octonion`.

## Source correspondence

- `main.tex`:
  - Section 4.1, Proposition 4.1 (Eq. (4.4)) —
    `MalcevSemidirect.satisfiesSagle_iff`, `MalcevSemidirect.semidirectMalcevRing`,
    `MalcevSemidirect.semidirectWeightedMalcevRing`,
    `isMalcevModuleAlgebra_iff_semidirect_malcevRing`
  - Section 4.1, Example 4.1 — `adRep_isMalcevModuleAlgebra`
  - Section 4.1, Proposition 4.2 —
    `altSubRep`, `IsAltBimoduleAlgebra.isMalcevModuleAlgebra_sub`
  - Section 4.1, Example 4.2 — `isMalcevRotaBaxterOp_zero_iff_isMalcevOOp` (in
    `Papers.arxiv_2206_03629.MalcevYBE.Basic`), `isWeightedMalcevOOp_neg_one_adRep_id`,
    `isWeightedMalcevOOp_neg_one_of_idem_hom`, `IsWeightedMalcevOOp.smul`,
    `IsMalcevRotaBaxterOp.neg_wt_sub`
  - Section 4.1, Proposition 4.3 — `graphSubmodule`, `isWeightedMalcevOOp_iff_graph_closed`
  - Section 4.1, Corollary 4.1 — `InducedMalcev`
  - Section 4.1, Proposition 4.4 — `WeightedMalcevOOpHom.inducedMalcevHom`,
    `WeightedMalcevOOpEquiv.inducedMalcevEquiv`
  - Section 4.1, Proposition 4.5 — `isWeightedMalcevOOp_iff_semidirectNijenhuisMap`

## Formalization notes

- In Section 4.1, Propositions 4.3 and 4.5 omit the weight $\lambda$ (respectively $-\lambda$) in
  the semidirect product bracket $A \ltimes_{\rho} V$; `graphSubmodule` uses `MalcevSemidirect ρ wt`
  and `isWeightedMalcevOOp_iff_semidirectNijenhuisMap` uses `MalcevSemidirect ρ (-wt)`.
-/

public section

namespace Papers.arxiv_2206_03629

section SemidirectProduct

variable {R A V : Type*} [CommRing R] [MalcevRing A] [MalcevAlgebra R A]
variable [MalcevRing V] [MalcevAlgebra R V] {ρ : A →ₗ[R] Module.End R V} {wt : R}

namespace MalcevSemidirect

/-- `IsAddTorsionFree` transfers from `A` and `V` to `MalcevSemidirect ρ wt`. -/
instance instIsAddTorsionFree [IsAddTorsionFree A] [IsAddTorsionFree V] :
    IsAddTorsionFree (MalcevSemidirect ρ wt) where
  eq_of_nsmul_eq_nsmul_of_addCommute n hn p q _ hpq := by
    ext
    · exact eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
        (congrArg MalcevSemidirect.fst hpq)
    · exact eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
        (congrArg MalcevSemidirect.snd hpq)

/-- Left additivity of the semidirect Malcev bracket. -/
theorem add_lie (p q r : MalcevSemidirect ρ wt) : ⁅p + q, r⁆ = ⁅p, r⁆ + ⁅q, r⁆ := by
  ext
  · simp only [lie_fst, add_fst, MalcevRing.add_lie]
  · simp only [lie_snd, add_fst, add_snd, map_add, LinearMap.add_apply, MalcevRing.add_lie,
      smul_add]
    abel

/-- Right additivity of the semidirect Malcev bracket. -/
theorem lie_add (p q r : MalcevSemidirect ρ wt) : ⁅p, q + r⁆ = ⁅p, q⁆ + ⁅p, r⁆ := by
  ext
  · simp only [lie_fst, add_fst, MalcevRing.lie_add]
  · simp only [lie_snd, add_fst, add_snd, map_add, LinearMap.add_apply, MalcevRing.lie_add,
      smul_add]
    abel

/-- Diagonal vanishing of the semidirect Malcev bracket. -/
@[simp, grind =] theorem lie_self (p : MalcevSemidirect ρ wt) : ⁅p, p⁆ = 0 := by
  ext
  · simp
  · simp only [lie_snd, MalcevRing.lie_self, smul_zero, sub_self, add_zero, zero_snd]

/-- Skew-symmetry of the semidirect Malcev bracket. -/
theorem lie_skew (p q : MalcevSemidirect ρ wt) : ⁅p, q⁆ = -⁅q, p⁆ := by
  ext
  · simp only [lie_fst, neg_fst]; exact MalcevRing.lie_skew p.fst q.fst
  · simp only [lie_snd, neg_snd, MalcevRing.lie_skew p.snd q.snd, smul_neg]; abel

/-- Left `R`-linearity of the semidirect Malcev bracket. -/
theorem smul_lie (s : R) (p q : MalcevSemidirect ρ wt) : ⁅s • p, q⁆ = s • ⁅p, q⁆ := by
  ext
  · simp only [lie_fst, smul_fst, MalcevAlgebra.smul_lie]
  · simp only [lie_snd, smul_fst, smul_snd, map_smul, LinearMap.smul_apply,
      MalcevAlgebra.smul_lie, smul_sub, smul_add, smul_comm s wt]

/-- Right `R`-linearity of the semidirect Malcev bracket. -/
theorem lie_smul (s : R) (p q : MalcevSemidirect ρ wt) : ⁅p, s • q⁆ = s • ⁅p, q⁆ := by
  ext
  · simp only [lie_fst, smul_fst, MalcevAlgebra.lie_smul]
  · simp only [lie_snd, smul_fst, smul_snd, map_smul, LinearMap.smul_apply,
      MalcevAlgebra.lie_smul, smul_sub, smul_add, smul_comm s wt]

end MalcevSemidirect

section SagleSemidirect

private lemma sagleDefect_cyclic {M : Type*} [AddCommGroup M] [Bracket M M]
    (haddL : ∀ x y z : M, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆)
    (haddR : ∀ x y z : M, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆)
    (hself : ∀ x : M, ⁅x, x⁆ = 0) (p q r s : M) :
    sagleDefect q r s p = sagleDefect p q r s := by
  have hsk : ∀ u v : M, ⁅u, v⁆ = -⁅v, u⁆ := fun u v ↦ eq_neg_of_add_eq_zero_left <| by
    have h := hself (u + v); rw [haddL, haddR, haddR, hself, hself, zero_add, add_zero] at h
    exact h
  have hnegL : ∀ u v : M, ⁅-u, v⁆ = -⁅u, v⁆ := fun u v ↦ eq_neg_of_add_eq_zero_left <| by
    have hz : ⁅(0 : M), v⁆ = 0 := add_left_cancel (by rw [← haddL 0 0 v, zero_add, add_zero])
    rw [← haddL (-u) u v, neg_add_cancel, hz]
  simp only [sagleDefect_apply]
  have hbr : ⁅⁅q, s⁆, ⁅r, p⁆⁆ = ⁅⁅p, r⁆, ⁅q, s⁆⁆ := by
    rw [hsk ⁅q, s⁆ ⁅r, p⁆, hsk r p, hnegL, neg_neg]
  rw [hbr]; abel

private lemma sagleDefect_semidirect_add₁ (p₁ p₁' p₂ p₃ p₄ : MalcevSemidirect ρ 1) :
    sagleDefect (p₁ + p₁') p₂ p₃ p₄ = sagleDefect p₁ p₂ p₃ p₄ + sagleDefect p₁' p₂ p₃ p₄ := by
  simp only [sagleDefect_apply, MalcevSemidirect.add_lie, MalcevSemidirect.lie_add]; abel

private lemma sagleDefect_semidirect_add₂ (p₁ p₂ p₂' p₃ p₄ : MalcevSemidirect ρ 1) :
    sagleDefect p₁ (p₂ + p₂') p₃ p₄ = sagleDefect p₁ p₂ p₃ p₄ + sagleDefect p₁ p₂' p₃ p₄ := by
  simp only [sagleDefect_apply, MalcevSemidirect.add_lie, MalcevSemidirect.lie_add]; abel

private lemma sagleDefect_semidirect_add₃ (p₁ p₂ p₃ p₃' p₄ : MalcevSemidirect ρ 1) :
    sagleDefect p₁ p₂ (p₃ + p₃') p₄ = sagleDefect p₁ p₂ p₃ p₄ + sagleDefect p₁ p₂ p₃' p₄ := by
  simp only [sagleDefect_apply, MalcevSemidirect.add_lie, MalcevSemidirect.lie_add]; abel

private lemma sagleDefect_semidirect_add₄ (p₁ p₂ p₃ p₄ p₄' : MalcevSemidirect ρ 1) :
    sagleDefect p₁ p₂ p₃ (p₄ + p₄') = sagleDefect p₁ p₂ p₃ p₄ + sagleDefect p₁ p₂ p₃ p₄' := by
  simp only [sagleDefect_apply, MalcevSemidirect.add_lie, MalcevSemidirect.lie_add]; abel

private lemma sagleDefect_semidirect_pure_fst (x y z t : A) :
    sagleDefect (MalcevSemidirect.inl ρ (1 : R) x) (MalcevSemidirect.inl ρ (1 : R) y)
        (MalcevSemidirect.inl ρ (1 : R) z) (MalcevSemidirect.inl ρ (1 : R) t) =
      MalcevSemidirect.inl ρ (1 : R) (sagleDefect x y z t) := by
  ext <;> simp [sagleDefect_apply]

private lemma sagleDefect_semidirect_pure_snd (a b c d : V) :
    sagleDefect (MalcevSemidirect.inr ρ (1 : R) a) (MalcevSemidirect.inr ρ (1 : R) b)
        (MalcevSemidirect.inr ρ (1 : R) c) (MalcevSemidirect.inr ρ (1 : R) d) =
      MalcevSemidirect.inr ρ (1 : R) (sagleDefect a b c d) := by
  ext <;> simp [sagleDefect_apply]

private lemma sagleDefect_semidirect_deg31 (x y z : A) (d : V) :
    sagleDefect (MalcevSemidirect.inl ρ (1 : R) y) (MalcevSemidirect.inl ρ (1 : R) x)
        (MalcevSemidirect.inl ρ (1 : R) z) (MalcevSemidirect.inr ρ (1 : R) d) =
      MalcevSemidirect.inr ρ (1 : R)
        (ρ ⁅⁅x, y⁆, z⁆ d - (ρ x (ρ y (ρ z d)) - ρ z (ρ x (ρ y d)) +
          ρ y (ρ ⁅z, x⁆ d) - ρ ⁅y, z⁆ (ρ x d))) := by
  have h1 : ⁅⁅y, x⁆, z⁆ = -⁅⁅x, y⁆, z⁆ := by rw [MalcevRing.lie_skew y x, MalcevRing.neg_lie]
  have h2 : ⁅x, z⁆ = -⁅z, x⁆ := MalcevRing.lie_skew x z
  ext
  · simp [sagleDefect_apply]
  · simp [sagleDefect_apply, h1, h2]; abel

private lemma sagleDefect_semidirect_deg22_adj (x y : A) (a b : V) :
    sagleDefect (MalcevSemidirect.inl ρ (1 : R) x) (MalcevSemidirect.inl ρ (1 : R) y)
        (MalcevSemidirect.inr ρ (1 : R) a) (MalcevSemidirect.inr ρ (1 : R) b) =
      MalcevSemidirect.inr ρ (1 : R)
        (⁅ρ x a, ρ y b⁆ - (⁅ρ ⁅x, y⁆ a, b⁆ - ρ x ⁅ρ y a, b⁆ +
          ρ y (ρ x ⁅a, b⁆) + ⁅ρ y (ρ x b), a⁆)) := by
  ext
  · simp [sagleDefect_apply]
  · simp [sagleDefect_apply]; abel

private lemma sagleDefect_semidirect_deg22_alt (x y : A) (a b : V) :
    sagleDefect (MalcevSemidirect.inl ρ (1 : R) x) (MalcevSemidirect.inr ρ (1 : R) a)
        (MalcevSemidirect.inl ρ (1 : R) y) (MalcevSemidirect.inr ρ (1 : R) b) =
      MalcevSemidirect.inr ρ (1 : R)
        (ρ ⁅x, y⁆ ⁅a, b⁆ - (ρ x ⁅ρ y a, b⁆ - ⁅ρ y (ρ x a), b⁆ -
          ⁅ρ x (ρ y b), a⁆ + ρ y ⁅ρ x b, a⁆)) := by
  ext
  · simp [sagleDefect_apply]
  · simp [sagleDefect_apply]; abel

private lemma sagleDefect_semidirect_deg13 (x : A) (a b c : V) :
    sagleDefect (MalcevSemidirect.inl ρ (1 : R) x) (MalcevSemidirect.inr ρ (1 : R) b)
        (MalcevSemidirect.inr ρ (1 : R) a) (MalcevSemidirect.inr ρ (1 : R) c) =
      MalcevSemidirect.inr ρ (1 : R)
        (⁅ρ x a, ⁅b, c⁆⁆ - (⁅⁅ρ x b, a⁆, c⁆ - ρ x ⁅⁅b, a⁆, c⁆ -
          ⁅ρ x ⁅a, c⁆, b⁆ - ⁅⁅ρ x c, b⁆, a⁆)) := by
  ext
  · simp [sagleDefect_apply]
  · simp [sagleDefect_apply]; abel

private lemma sagleDefect_semidirect_cyclic (p q r s : MalcevSemidirect ρ 1) :
    sagleDefect q r s p = sagleDefect p q r s :=
  sagleDefect_cyclic MalcevSemidirect.add_lie MalcevSemidirect.lie_add
    MalcevSemidirect.lie_self p q r s

private lemma sagleDefect_semidirect_mixed_eq_zero (hρ : IsMalcevModuleAlgebra R ρ)
    (p₁ p₂ p₃ p₄ : MalcevSemidirect ρ 1) :
    sagleDefect p₁ p₂ p₃ p₄ =
      MalcevSemidirect.inl ρ (1 : R) (sagleDefect p₁.fst p₂.fst p₃.fst p₄.fst) +
        MalcevSemidirect.inr ρ (1 : R) (sagleDefect p₁.snd p₂.snd p₃.snd p₄.snd) := by
  have hd31 (u v w : A) (e : V) :
      sagleDefect (MalcevSemidirect.inl ρ (1 : R) u) (MalcevSemidirect.inl ρ (1 : R) v)
        (MalcevSemidirect.inl ρ (1 : R) w) (MalcevSemidirect.inr ρ (1 : R) e) = 0 := by
    rw [sagleDefect_semidirect_deg31, hρ.isMalcevRep.apply_eq v u w e, sub_self, map_zero]
  have hd22a (u v : A) (e f : V) :
      sagleDefect (MalcevSemidirect.inl ρ (1 : R) u) (MalcevSemidirect.inl ρ (1 : R) v)
        (MalcevSemidirect.inr ρ (1 : R) e) (MalcevSemidirect.inr ρ (1 : R) f) = 0 := by
    rw [sagleDefect_semidirect_deg22_adj, hρ.act_lie_act u v e f, sub_self, map_zero]
  have hd22b (u v : A) (e f : V) :
      sagleDefect (MalcevSemidirect.inl ρ (1 : R) u) (MalcevSemidirect.inr ρ (1 : R) e)
        (MalcevSemidirect.inl ρ (1 : R) v) (MalcevSemidirect.inr ρ (1 : R) f) = 0 := by
    rw [sagleDefect_semidirect_deg22_alt, hρ.lie_act_lie u v e f, sub_self, map_zero]
  have hd13 (u : A) (e f g : V) :
      sagleDefect (MalcevSemidirect.inl ρ (1 : R) u) (MalcevSemidirect.inr ρ (1 : R) e)
        (MalcevSemidirect.inr ρ (1 : R) f) (MalcevSemidirect.inr ρ (1 : R) g) = 0 := by
    rw [sagleDefect_semidirect_deg13, hρ.act_lie_inner u f e g, sub_self, map_zero]
  have hc₁ : ∀ {q₁ q₂ q₃ q₄ : MalcevSemidirect ρ 1},
      sagleDefect q₂ q₃ q₄ q₁ = 0 → sagleDefect q₁ q₂ q₃ q₄ = 0 := fun h ↦ by
    rwa [← sagleDefect_semidirect_cyclic]
  have hc₂ : ∀ {q₁ q₂ q₃ q₄ : MalcevSemidirect ρ 1},
      sagleDefect q₃ q₄ q₁ q₂ = 0 → sagleDefect q₁ q₂ q₃ q₄ = 0 := fun h ↦ hc₁ (hc₁ h)
  have hc₃ : ∀ {q₁ q₂ q₃ q₄ : MalcevSemidirect ρ 1},
      sagleDefect q₄ q₁ q₂ q₃ = 0 → sagleDefect q₁ q₂ q₃ q₄ = 0 := fun h ↦ hc₁ (hc₂ h)
  conv_lhs =>
    rw [← MalcevSemidirect.inl_fst_add_inr_snd p₁, ← MalcevSemidirect.inl_fst_add_inr_snd p₂,
      ← MalcevSemidirect.inl_fst_add_inr_snd p₃, ← MalcevSemidirect.inl_fst_add_inr_snd p₄]
  simp only [sagleDefect_semidirect_add₁, sagleDefect_semidirect_add₂,
    sagleDefect_semidirect_add₃, sagleDefect_semidirect_add₄, sagleDefect_semidirect_pure_fst,
    sagleDefect_semidirect_pure_snd, hd31, hd22a, hd22b, hd13,
    hc₁ (hd31 _ _ _ _), hc₂ (hd31 _ _ _ _), hc₃ (hd31 _ _ _ _),
    hc₁ (hd22a _ _ _ _), hc₂ (hd22a _ _ _ _), hc₃ (hd22a _ _ _ _),
    hc₁ (hd22b _ _ _ _), hc₁ (hd13 _ _ _ _), hc₂ (hd13 _ _ _ _), hc₃ (hd13 _ _ _ _),
    add_zero, zero_add]

/-- Characterization of Sagle's identity on `MalcevSemidirect ρ 1` in terms of `A`, `V`, and
`IsMalcevModuleAlgebra R ρ`, valid in arbitrary characteristic. -/
theorem MalcevSemidirect.satisfiesSagle_iff_and :
    SatisfiesSagle (MalcevSemidirect ρ (1 : R)) ↔
      SatisfiesSagle A ∧ SatisfiesSagle V ∧ IsMalcevModuleAlgebra R ρ := by
  simp only [satisfiesSagle_iff]
  refine ⟨fun h ↦ ⟨fun x y z t ↦ ?_, fun a b c d ↦ ?_, ?_⟩, fun ⟨hA, hV, hρ⟩ p₁ p₂ p₃ p₄ ↦ ?_⟩
  · have h' := congrArg MalcevSemidirect.fst (h (MalcevSemidirect.inl ρ 1 x)
      (MalcevSemidirect.inl ρ 1 y) (MalcevSemidirect.inl ρ 1 z) (MalcevSemidirect.inl ρ 1 t))
    simpa [sagleDefect_semidirect_pure_fst] using h'
  · have h' := congrArg MalcevSemidirect.snd (h (MalcevSemidirect.inr ρ 1 a)
      (MalcevSemidirect.inr ρ 1 b) (MalcevSemidirect.inr ρ 1 c) (MalcevSemidirect.inr ρ 1 d))
    simpa [sagleDefect_semidirect_pure_snd] using h'
  · refine ⟨isMalcevRep_iff_apply.mpr fun x y z d ↦ sub_eq_zero.mp ?_,
      fun x y a b ↦ sub_eq_zero.mp ?_, fun x y a b ↦ sub_eq_zero.mp ?_,
      fun x a b c ↦ sub_eq_zero.mp ?_⟩
    · have h' := congrArg MalcevSemidirect.snd (h (MalcevSemidirect.inl ρ 1 y)
        (MalcevSemidirect.inl ρ 1 x) (MalcevSemidirect.inl ρ 1 z) (MalcevSemidirect.inr ρ 1 d))
      simpa [sagleDefect_semidirect_deg31] using h'
    · have h' := congrArg MalcevSemidirect.snd (h (MalcevSemidirect.inl ρ 1 x)
        (MalcevSemidirect.inr ρ 1 a) (MalcevSemidirect.inl ρ 1 y) (MalcevSemidirect.inr ρ 1 b))
      simpa [sagleDefect_semidirect_deg22_alt] using h'
    · have h' := congrArg MalcevSemidirect.snd (h (MalcevSemidirect.inl ρ 1 x)
        (MalcevSemidirect.inl ρ 1 y) (MalcevSemidirect.inr ρ 1 a) (MalcevSemidirect.inr ρ 1 b))
      simpa [sagleDefect_semidirect_deg22_adj] using h'
    · have h' := congrArg MalcevSemidirect.snd (h (MalcevSemidirect.inl ρ 1 x)
        (MalcevSemidirect.inr ρ 1 b) (MalcevSemidirect.inr ρ 1 a) (MalcevSemidirect.inr ρ 1 c))
      simpa [sagleDefect_semidirect_deg13] using h'
  · rw [sagleDefect_semidirect_mixed_eq_zero hρ, hA, hV, map_zero, map_zero, add_zero]

/-- When both `A` and `V` satisfy Sagle's identity, `MalcevSemidirect ρ 1` satisfies Sagle's
identity if and only if `(V, ρ)` is an `A`-module Malcev algebra. -/
theorem MalcevSemidirect.satisfiesSagle_iff (hA : SatisfiesSagle A) (hV : SatisfiesSagle V) :
    SatisfiesSagle (MalcevSemidirect ρ (1 : R)) ↔ IsMalcevModuleAlgebra R ρ := by
  rw [MalcevSemidirect.satisfiesSagle_iff_and]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hA, hV, h⟩⟩

namespace MalcevSemidirect

/-- Characteristic-free `MalcevRing` structure on the unweighted semidirect product
`MalcevSemidirect ρ 1` for any `A`-module Malcev algebra `(V, ρ)`. -/
@[expose, instance_reducible] def semidirectMalcevRing (hρ : IsMalcevModuleAlgebra R ρ) :
    MalcevRing (MalcevSemidirect ρ (1 : R)) where
  add_lie := add_lie
  lie_add := lie_add
  lie_self := lie_self
  malcev_jacobi p q r := sub_eq_zero.mp <| by
    rw [malcevJacobian_sub_eq_sagleDefect add_lie lie_add lie_self p q r,
      sagleDefect_semidirect_mixed_eq_zero hρ,
      ← malcevJacobian_sub_eq_sagleDefect MalcevRing.add_lie MalcevRing.lie_add
        MalcevRing.lie_self p.fst q.fst r.fst,
      ← malcevJacobian_sub_eq_sagleDefect MalcevRing.add_lie MalcevRing.lie_add
        MalcevRing.lie_self p.snd q.snd r.snd,
      MalcevRing.malcev_jacobi_eq, MalcevRing.malcev_jacobi_eq, sub_self, sub_self,
      map_zero, map_zero, add_zero]

/-- Characteristic-free `MalcevAlgebra R` structure on `MalcevSemidirect ρ 1` associated to
`semidirectMalcevRing hρ`. -/
@[expose, instance_reducible] def semidirectMalcevAlgebra (hρ : IsMalcevModuleAlgebra R ρ) :
    @MalcevAlgebra R (MalcevSemidirect ρ (1 : R)) _ (semidirectMalcevRing hρ) :=
  let _ := semidirectMalcevRing hρ
  { toModule := instModule, smul_lie := smul_lie, lie_smul := lie_smul }

/-- Canonical `R`-linear equivalence identifying `MalcevSemidirect (scaledRep wt ρ) 1` with the
`wt`-weighted semidirect product `MalcevSemidirect ρ wt`. -/
@[expose] def scaleEquiv (wt : R) (ρ : A →ₗ[R] Module.End R V) :
    MalcevSemidirect (scaledRep wt ρ) (1 : R) ≃ₗ[R] MalcevSemidirect ρ wt where
  toFun p := ⟨p.fst, p.snd.toMalcev⟩
  invFun p := ⟨p.fst, ScaledMalcev.of wt p.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem scaleEquiv_apply (wt : R) (ρ : A →ₗ[R] Module.End R V)
    (p : MalcevSemidirect (scaledRep wt ρ) (1 : R)) :
    scaleEquiv wt ρ p = ⟨p.fst, p.snd.toMalcev⟩ := rfl

@[simp, grind =] theorem scaleEquiv_symm_apply (wt : R) (ρ : A →ₗ[R] Module.End R V)
    (p : MalcevSemidirect ρ wt) :
    (scaleEquiv wt ρ).symm p = ⟨p.fst, ScaledMalcev.of wt p.snd⟩ := rfl

/-- `scaleEquiv wt ρ` preserves the semidirect bracket. -/
theorem map_lie_scaleEquiv (wt : R) (ρ : A →ₗ[R] Module.End R V)
    (p q : MalcevSemidirect (scaledRep wt ρ) (1 : R)) :
    scaleEquiv wt ρ ⁅p, q⁆ = ⁅scaleEquiv wt ρ p, scaleEquiv wt ρ q⁆ := by
  ext
  · simp
  · simp only [scaleEquiv_apply, lie_snd, scaledRep_apply, ScaledMalcev.lie_def,
      ScaledMalcev.toMalcev_add, ScaledMalcev.toMalcev_sub, ScaledMalcev.toMalcev_of, one_smul]

/-- Sagle's identity on the `wt`-weighted semidirect product `MalcevSemidirect ρ wt`. -/
theorem satisfiesSagle_weighted_of_sagle (wt : R) (hA : SatisfiesSagle A) (hV : SatisfiesSagle V)
    (hρ : IsMalcevModuleAlgebra R ρ) : SatisfiesSagle (MalcevSemidirect ρ wt) := by
  intro p₁ p₂ p₃ p₄
  let q₁ := (scaleEquiv wt ρ).symm p₁
  let q₂ := (scaleEquiv wt ρ).symm p₂
  let q₃ := (scaleEquiv wt ρ).symm p₃
  let q₄ := (scaleEquiv wt ρ).symm p₄
  have hs : SatisfiesSagle (MalcevSemidirect (scaledRep wt ρ) (1 : R)) :=
    (satisfiesSagle_iff hA (ScaledMalcev.satisfiesSagle wt hV)).mpr (hρ.scaleBracket wt)
  have hm : scaleEquiv wt ρ (sagleDefect q₁ q₂ q₃ q₄) = sagleDefect p₁ p₂ p₃ p₄ := by
    simp only [sagleDefect_apply, map_sub, map_add, map_lie_scaleEquiv, q₁, q₂, q₃, q₄,
      LinearEquiv.apply_symm_apply]
  rw [← hm, hs q₁ q₂ q₃ q₄, map_zero]

/-- Characteristic-free `MalcevRing` structure on the `wt`-weighted semidirect product
`MalcevSemidirect ρ wt` for any `A`-module Malcev algebra `(V, ρ)`. -/
@[expose, instance_reducible]
def semidirectWeightedMalcevRing (wt : R) (hρ : IsMalcevModuleAlgebra R ρ) :
    MalcevRing (MalcevSemidirect ρ wt) where
  add_lie := add_lie
  lie_add := lie_add
  lie_self := lie_self
  malcev_jacobi p q r := by
    let _ := semidirectMalcevRing (hρ.scaleBracket wt)
    let e := scaleEquiv wt ρ
    have hm : ∀ u v : MalcevSemidirect (scaledRep wt ρ) 1, e ⁅u, v⁆ = ⁅e u, e v⁆ :=
      map_lie_scaleEquiv wt ρ
    have hj := congrArg e (MalcevRing.malcev_jacobi_eq (e.symm p) (e.symm q) (e.symm r))
    simpa only [malcevJacobian_apply, map_add, hm, e, LinearEquiv.apply_symm_apply] using hj

/-- Characteristic-free `MalcevAlgebra R` structure on the `wt`-weighted semidirect product
`MalcevSemidirect ρ wt`. -/
@[expose, instance_reducible] def semidirectWeightedMalcevAlgebra (wt : R)
    (hρ : IsMalcevModuleAlgebra R ρ) :
    @MalcevAlgebra R (MalcevSemidirect ρ wt) _ (semidirectWeightedMalcevRing wt hρ) :=
  let _ := semidirectWeightedMalcevRing wt hρ
  { toModule := instModule, smul_lie := smul_lie, lie_smul := lie_smul }

end MalcevSemidirect

private lemma malcev_jacobi_of_eq {M : Type*} {g₀ : AddCommGroup M} {b₀ : Bracket M M}
    (hM : MalcevRing M) (hg : hM.toAddCommGroup = g₀) (hb : hM.toBracket = b₀) (p q r : M) :
    @malcevJacobian M g₀.toAdd b₀ p q (@Bracket.bracket M M b₀ p r) =
      @Bracket.bracket M M b₀ (@malcevJacobian M g₀.toAdd b₀ p q r) p := by
  have h := hM.malcev_jacobi p q r
  rw [← hg, ← hb]
  exact h

/-- Converse of the semidirect product characterization from Malcev's identity when `2` is
invertible in `R`. -/
theorem isMalcevModuleAlgebra_of_semidirect_malcevJacobi [Invertible (2 : R)]
    (hmj : ∀ p q r : MalcevSemidirect ρ (1 : R),
      malcevJacobian p q ⁅p, r⁆ = ⁅malcevJacobian p q r, p⁆) :
    IsMalcevModuleAlgebra R ρ := by
  let _ : MalcevRing (MalcevSemidirect ρ 1) :=
    ⟨MalcevSemidirect.add_lie, MalcevSemidirect.lie_add, MalcevSemidirect.lie_self, hmj⟩
  let _ : MalcevAlgebra R (MalcevSemidirect ρ 1) :=
    ⟨MalcevSemidirect.smul_lie, MalcevSemidirect.lie_smul⟩
  exact (MalcevSemidirect.satisfiesSagle_iff_and.mp
    (MalcevAlgebra.satisfiesSagle_of_invertible_two R)).2.2

/-- Converse of the semidirect product characterization from a `MalcevRing` structure extending
the semidirect addition and bracket when `2` is invertible in `R`. -/
theorem isMalcevModuleAlgebra_of_semidirect_malcevRing [Invertible (2 : R)]
    (hM : MalcevRing (MalcevSemidirect ρ (1 : R)))
    (hadd : hM.toAddCommGroup = MalcevSemidirect.instAddCommGroup)
    (hbr : hM.toBracket = MalcevSemidirect.instBracket) :
    IsMalcevModuleAlgebra R ρ :=
  isMalcevModuleAlgebra_of_semidirect_malcevJacobi (malcev_jacobi_of_eq hM hadd hbr)

/-- Equivalence characterizing `IsMalcevModuleAlgebra R ρ` via the existence of a `MalcevRing`
structure extending `MalcevSemidirect ρ 1` when `2` is invertible in `R`. -/
theorem isMalcevModuleAlgebra_iff_semidirect_malcevRing [Invertible (2 : R)] :
    IsMalcevModuleAlgebra R ρ ↔
      Nonempty { hM : MalcevRing (MalcevSemidirect ρ (1 : R)) //
        hM.toAddCommGroup = MalcevSemidirect.instAddCommGroup ∧
        hM.toBracket = MalcevSemidirect.instBracket } :=
  ⟨fun hρ ↦ ⟨⟨MalcevSemidirect.semidirectMalcevRing hρ, rfl, rfl⟩⟩,
   fun ⟨⟨hM, hadd, hbr⟩⟩ ↦ isMalcevModuleAlgebra_of_semidirect_malcevRing hM hadd hbr⟩

/-- Torsion-free converse of the semidirect product characterization from a `MalcevRing` structure
extending `MalcevSemidirect ρ 1`. -/
theorem isMalcevModuleAlgebra_of_semidirect_malcevRing_of_isAddTorsionFree
    [IsAddTorsionFree A] [IsAddTorsionFree V]
    (hM : MalcevRing (MalcevSemidirect ρ (1 : R)))
    (hadd : hM.toAddCommGroup = MalcevSemidirect.instAddCommGroup)
    (hbr : hM.toBracket = MalcevSemidirect.instBracket) :
    IsMalcevModuleAlgebra R ρ := by
  let _ : MalcevRing (MalcevSemidirect ρ 1) :=
    ⟨MalcevSemidirect.add_lie, MalcevSemidirect.lie_add, MalcevSemidirect.lie_self,
      malcev_jacobi_of_eq hM hadd hbr⟩
  exact (MalcevSemidirect.satisfiesSagle_iff_and.mp
    MalcevRing.satisfiesSagle_of_isAddTorsionFree).2.2

/-- The adjoint representation turns any Malcev algebra satisfying Sagle's identity into a module
Malcev algebra over itself. -/
theorem adRep_isMalcevModuleAlgebra_of_sagle (hA : SatisfiesSagle A) :
    IsMalcevModuleAlgebra R (adRep R A) where
  isMalcevRep := isMalcevRep_iff_apply.mpr fun x y z v ↦ by
    have hs := hA y x z v; rw [sagleDefect_apply] at hs
    simp only [adRep_apply]
    have h1 : ⁅⁅y, x⁆, z⁆ = -⁅⁅x, y⁆, z⁆ := by rw [MalcevRing.lie_skew y x, MalcevRing.neg_lie]
    have h2 : ⁅x, z⁆ = -⁅z, x⁆ := MalcevRing.lie_skew x z
    have h4 : ⁅⁅⁅x, z⁆, v⁆, y⁆ = ⁅y, ⁅⁅z, x⁆, v⁆⁆ := by
      rw [h2, MalcevRing.neg_lie, MalcevRing.neg_lie, MalcevRing.lie_skew _ y, neg_neg]
    have h5 : ⁅⁅⁅z, v⁆, y⁆, x⁆ = ⁅x, ⁅y, ⁅z, v⁆⁆⁆ := by
      rw [MalcevRing.lie_skew _ x, MalcevRing.lie_skew ⁅z, v⁆ y, MalcevRing.lie_neg, neg_neg]
    have h6 : ⁅⁅⁅v, y⁆, x⁆, z⁆ = -⁅z, ⁅x, ⁅y, v⁆⁆⁆ := by
      rw [MalcevRing.lie_skew _ z, MalcevRing.lie_skew ⁅v, y⁆ x, MalcevRing.lie_skew v y,
        MalcevRing.lie_neg, MalcevRing.lie_neg, neg_neg, MalcevRing.lie_neg]
    rw [h1, MalcevRing.neg_lie, h4, h5, h6] at hs
    exact eq_of_sub_eq_zero (Eq.trans (by abel) hs)
  lie_act_lie x y a b := by
    have hs := hA x a y b; rw [sagleDefect_apply] at hs
    simp only [adRep_apply]
    have h1 : ⁅⁅⁅x, a⁆, y⁆, b⁆ = -⁅⁅y, ⁅x, a⁆⁆, b⁆ := by
      rw [MalcevRing.lie_skew ⁅x, a⁆ y, MalcevRing.neg_lie]
    have h2 : ⁅⁅⁅a, y⁆, b⁆, x⁆ = ⁅x, ⁅⁅y, a⁆, b⁆⁆ := by
      rw [MalcevRing.lie_skew _ x, MalcevRing.lie_skew a y, MalcevRing.neg_lie,
        MalcevRing.lie_neg, neg_neg]
    have h3 : ⁅⁅⁅y, b⁆, x⁆, a⁆ = -⁅⁅x, ⁅y, b⁆⁆, a⁆ := by
      rw [MalcevRing.lie_skew ⁅y, b⁆ x, MalcevRing.neg_lie]
    have h4 : ⁅⁅⁅b, x⁆, a⁆, y⁆ = ⁅y, ⁅⁅x, b⁆, a⁆⁆ := by
      rw [MalcevRing.lie_skew _ y, MalcevRing.lie_skew b x, MalcevRing.neg_lie,
        MalcevRing.lie_neg, neg_neg]
    rw [h1, h2, h3, h4] at hs
    exact eq_of_sub_eq_zero (Eq.trans (by abel) hs)
  act_lie_act x y a b := by
    have hs := hA x y a b; rw [sagleDefect_apply] at hs
    simp only [adRep_apply]
    have h2 : ⁅⁅⁅y, a⁆, b⁆, x⁆ = -⁅x, ⁅⁅y, a⁆, b⁆⁆ := MalcevRing.lie_skew _ x
    have h3 : ⁅⁅⁅a, b⁆, x⁆, y⁆ = ⁅y, ⁅x, ⁅a, b⁆⁆⁆ := by
      rw [MalcevRing.lie_skew _ y, MalcevRing.lie_skew ⁅a, b⁆ x, MalcevRing.lie_neg, neg_neg]
    have h4 : ⁅⁅⁅b, x⁆, y⁆, a⁆ = ⁅⁅y, ⁅x, b⁆⁆, a⁆ := by
      rw [MalcevRing.lie_skew b x, MalcevRing.neg_lie, MalcevRing.neg_lie,
        MalcevRing.lie_skew ⁅x, b⁆ y, MalcevRing.neg_lie, neg_neg]
    rw [h2, h3, h4] at hs
    exact eq_of_sub_eq_zero (Eq.trans (by abel) hs)
  act_lie_inner x a b c := by
    have hs := hA x b a c; rw [sagleDefect_apply] at hs
    simp only [adRep_apply]
    have h1 : ⁅⁅⁅b, a⁆, c⁆, x⁆ = -⁅x, ⁅⁅b, a⁆, c⁆⁆ := MalcevRing.lie_skew _ x
    have h2 : ⁅⁅⁅a, c⁆, x⁆, b⁆ = -⁅⁅x, ⁅a, c⁆⁆, b⁆ := by
      rw [MalcevRing.lie_skew ⁅a, c⁆ x, MalcevRing.neg_lie]
    have h3 : ⁅⁅⁅c, x⁆, b⁆, a⁆ = -⁅⁅⁅x, c⁆, b⁆, a⁆ := by
      rw [MalcevRing.lie_skew c x, MalcevRing.neg_lie, MalcevRing.neg_lie]
    rw [h1, h2, h3] at hs
    exact eq_of_sub_eq_zero (Eq.trans (by abel) hs)

/-- When `2` is invertible in `R`, the adjoint representation turns any Malcev `R`-algebra into
an `A`-module Malcev algebra over itself. -/
theorem adRep_isMalcevModuleAlgebra [Invertible (2 : R)] :
    IsMalcevModuleAlgebra R (adRep R A) :=
  adRep_isMalcevModuleAlgebra_of_sagle (MalcevAlgebra.satisfiesSagle_of_invertible_two R)

/-- Without additive torsion, the adjoint representation turns `A` into an `A`-module Malcev
algebra over itself. -/
theorem adRep_isMalcevModuleAlgebra_of_isAddTorsionFree [IsAddTorsionFree A] :
    IsMalcevModuleAlgebra R (adRep R A) :=
  adRep_isMalcevModuleAlgebra_of_sagle MalcevRing.satisfiesSagle_of_isAddTorsionFree

end SagleSemidirect

end SemidirectProduct

section AltBimoduleToMalcev

section AltSubRepDef

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
variable [NonUnitalNonAssocRing V] [Module R V]

/-- Linear map `(l - r)` transported from an alternative bimodule `(l, r)` on `V` to an action of
`AltMalcev A` on `AltMalcev V`. -/
@[expose] def altSubRep (l r : A →ₗ[R] Module.End R V) :
    AltMalcev A →ₗ[R] Module.End R (AltMalcev V) where
  toFun x :=
    ⟨⟨fun a ↦ AltMalcev.of (l x.toRing a.toRing - r x.toRing a.toRing),
      fun a b ↦ by simp [map_add]; abel⟩,
     fun s a ↦ by simp [map_smul, smul_sub]⟩
  map_add' x y := LinearMap.ext fun a ↦ by simp; abel
  map_smul' s x := LinearMap.ext fun a ↦ by simp [smul_sub]

theorem altSubRep_def (l r : A →ₗ[R] Module.End R V) (x : AltMalcev A) (a : AltMalcev V) :
    altSubRep l r x a = AltMalcev.of (l x.toRing a.toRing - r x.toRing a.toRing) := rfl

@[simp, grind =] theorem altSubRep_apply (l r : A →ₗ[R] Module.End R V) (x : AltMalcev A)
    (a : AltMalcev V) :
    altSubRep l r x a = AltMalcev.of (l x.toRing a.toRing - r x.toRing a.toRing) := rfl

end AltSubRepDef

section AltSemidirectAlternative

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A] [IsAlternative A]
variable [NonUnitalNonAssocRing V] [Module R V] [IsAlternative V]

private lemma altSemidirect_associator_add_swap_left {l r : A →ₗ[R] Module.End R V}
    (hV : IsAltBimoduleAlgebra R l r) (p q t : AltSemidirect l r) :
    associator p q t + associator q p t = 0 := by
  ext
  · simp only [AltSemidirect.add_fst, AltSemidirect.zero_fst, associator_apply,
      AltSemidirect.sub_fst, AltSemidirect.mul_fst]
    simpa only [associator_apply] using associator_add_swap_left p.fst q.fst t.fst
  · simp only [AltSemidirect.add_snd, AltSemidirect.zero_snd, associator_apply,
      AltSemidirect.sub_snd, AltSemidirect.mul_fst, AltSemidirect.mul_snd, map_add, add_mul,
      mul_add]
    have h1 := hV.isAltBimodule.left_alt_apply p.fst q.fst t.snd
    have h2 := hV.isAltBimodule.left_right_two_apply p.fst t.fst q.snd
    have h3 := hV.isAltBimodule.left_right_two_apply q.fst t.fst p.snd
    have h4 := hV.right_mul_comm_sum t.fst p.snd q.snd
    have h5 := hV.mixed_mul_one p.fst q.snd t.snd
    have h6 := hV.mixed_mul_one q.fst p.snd t.snd
    have h7 := associator_add_swap_left p.snd q.snd t.snd
    simp only [associator_apply] at h7
    have h0 := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2)
      (congrArg₂ (· + ·) h3 h4)) (congrArg₂ (· + ·) h5 (congrArg₂ (· + ·) h6 h7))
    simp only [add_zero] at h0
    exact eq_of_sub_eq_zero (Eq.trans (by abel) h0)

private lemma altSemidirect_associator_add_swap_right {l r : A →ₗ[R] Module.End R V}
    (hV : IsAltBimoduleAlgebra R l r) (t p q : AltSemidirect l r) :
    associator t p q + associator t q p = 0 := by
  ext
  · simp only [AltSemidirect.add_fst, AltSemidirect.zero_fst, associator_apply,
      AltSemidirect.sub_fst, AltSemidirect.mul_fst]
    simpa only [associator_apply] using associator_add_swap_right t.fst p.fst q.fst
  · simp only [AltSemidirect.add_snd, AltSemidirect.zero_snd, associator_apply,
      AltSemidirect.sub_snd, AltSemidirect.mul_fst, AltSemidirect.mul_snd, map_add, add_mul,
      mul_add]
    have h1 := hV.isAltBimodule.right_alt_apply p.fst q.fst t.snd
    have h2 := hV.isAltBimodule.left_right_one_apply t.fst p.fst q.snd
    have h3 := hV.isAltBimodule.left_right_one_apply t.fst q.fst p.snd
    have h4 := hV.left_mul_comm_sum t.fst p.snd q.snd
    have h5 := hV.mixed_mul_two p.fst t.snd q.snd
    have h6 := hV.mixed_mul_two q.fst t.snd p.snd
    have h7 := associator_add_swap_right t.snd p.snd q.snd
    simp only [associator_apply] at h7
    have h0 := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2)
      (congrArg₂ (· + ·) h3 h4)) (congrArg₂ (· + ·) h5 (congrArg₂ (· + ·) h6 h7))
    simp only [add_zero] at h0
    exact eq_of_sub_eq_zero (Eq.trans (by abel) h0)

private lemma isAlternative_altSemidirect_of_two_nsmul {l r : A →ₗ[R] Module.End R V}
    (hV : IsAltBimoduleAlgebra R l r)
    (h2 : ∀ x : AltSemidirect l r, (2 : ℕ) • x = 0 → x = 0) :
    IsAlternative (AltSemidirect l r) where
  left_alt p q := sub_eq_zero.mp <| by
    rw [← associator_apply]
    exact h2 _ (by simpa only [two_nsmul] using altSemidirect_associator_add_swap_left hV p p q)
  right_alt p q := sub_eq_zero.mp <| by
    rw [← associator_apply]
    exact h2 _ (by simpa only [two_nsmul] using altSemidirect_associator_add_swap_right hV p q q)

variable [IsScalarTower R A A] [SMulCommClass R A A]
variable [IsScalarTower R V V] [SMulCommClass R V V]

private lemma isMalcevModuleAlgebra_sub_of_altSemidirect {l r : A →ₗ[R] Module.End R V}
    (halt : IsAlternative (AltSemidirect l r)) :
    IsMalcevModuleAlgebra R (A := AltMalcev A) (V := AltMalcev V) (altSubRep l r) := by
  let _ := halt
  have hs : SatisfiesSagle (AltMalcev (AltSemidirect l r)) := AltMalcev.satisfiesSagle
  let e : AltMalcev (AltSemidirect l r) ≃ₗ[R] MalcevSemidirect (altSubRep l r) (1 : R) :=
    { toFun := fun p ↦ ⟨AltMalcev.of p.toRing.fst, AltMalcev.of p.toRing.snd⟩
      invFun := fun q ↦ AltMalcev.of ⟨q.fst.toRing, q.snd.toRing⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hml : ∀ p q : AltMalcev (AltSemidirect l r), e ⁅p, q⁆ = ⁅e p, e q⁆ := fun p q ↦ by
    ext
    · change AltMalcev.of (p.toRing.fst * q.toRing.fst - q.toRing.fst * p.toRing.fst) =
        ⁅AltMalcev.of p.toRing.fst, AltMalcev.of q.toRing.fst⁆
      simp [AltMalcev.lie_def]
    · simp only [e, AltMalcev.lie_def, MalcevSemidirect.lie_snd, altSubRep_apply, one_smul]
      change AltMalcev.of ((l p.toRing.fst q.toRing.snd + r q.toRing.fst p.toRing.snd +
          p.toRing.snd * q.toRing.snd) - (l q.toRing.fst p.toRing.snd +
          r p.toRing.fst q.toRing.snd + q.toRing.snd * p.toRing.snd)) =
        AltMalcev.of (l p.toRing.fst q.toRing.snd - r p.toRing.fst q.toRing.snd) -
          AltMalcev.of (l q.toRing.fst p.toRing.snd - r q.toRing.fst p.toRing.snd) +
          AltMalcev.of (p.toRing.snd * q.toRing.snd - q.toRing.snd * p.toRing.snd)
      simp only [← AltMalcev.of_sub, ← AltMalcev.of_add]; congr 1; abel
  have hms : SatisfiesSagle (MalcevSemidirect (altSubRep l r) (1 : R)) := fun p₁ p₂ p₃ p₄ ↦ by
    have hs' := congrArg e (hs (e.symm p₁) (e.symm p₂) (e.symm p₃) (e.symm p₄))
    simpa only [sagleDefect_apply, map_sub, map_add, map_zero, hml,
      LinearEquiv.apply_symm_apply] using hs'
  exact (MalcevSemidirect.satisfiesSagle_iff_and.mp hms).2.2

/-- Every $A$-bimodule alternative algebra `(V, l, r)` defines an `AltMalcev A`-module Malcev
algebra structure on `AltMalcev V` via `altSubRep l r` (`l - r`) when `2` is invertible in `R`. -/
theorem IsAltBimoduleAlgebra.isMalcevModuleAlgebra_sub [Invertible (2 : R)]
    {l r : A →ₗ[R] Module.End R V} (hV : IsAltBimoduleAlgebra R l r) :
    IsMalcevModuleAlgebra R (A := AltMalcev A) (V := AltMalcev V) (altSubRep l r) :=
  isMalcevModuleAlgebra_sub_of_altSemidirect <|
    isAlternative_altSemidirect_of_two_nsmul hV fun x hx ↦ by
      have hx' : (2 : R) • x = 0 := by simpa only [two_nsmul, two_smul] using hx
      calc x = (⅟(2 : R) * (2 : R)) • x := by rw [invOf_mul_self, one_smul]
        _ = ⅟(2 : R) • ((2 : R) • x) := mul_smul _ _ _
        _ = 0 := by rw [hx', smul_zero]

/-- Torsion-free variant of `IsAltBimoduleAlgebra.isMalcevModuleAlgebra_sub`. -/
theorem IsAltBimoduleAlgebra.isMalcevModuleAlgebra_sub_of_isAddTorsionFree
    [IsAddTorsionFree A] [IsAddTorsionFree V]
    {l r : A →ₗ[R] Module.End R V} (hV : IsAltBimoduleAlgebra R l r) :
    IsMalcevModuleAlgebra R (A := AltMalcev A) (V := AltMalcev V) (altSubRep l r) :=
  isMalcevModuleAlgebra_sub_of_altSemidirect <|
    isAlternative_altSemidirect_of_two_nsmul hV fun x hx ↦ by
      have h2 : (2 : ℕ) • x = (2 : ℕ) • (0 : AltSemidirect l r) := by
        simpa only [smul_zero] using hx
      ext
      · exact eq_of_nsmul_eq_nsmul_of_addCommute (by decide : (2 : ℕ) ≠ 0)
          (AddCommute.zero_right _) (congrArg AltSemidirect.fst h2)
      · exact eq_of_nsmul_eq_nsmul_of_addCommute (by decide : (2 : ℕ) ≠ 0)
          (AddCommute.zero_right _) (congrArg AltSemidirect.snd h2)

end AltSemidirectAlternative

end AltBimoduleToMalcev

section WeightedOOpSection

variable {R A V : Type*} [CommRing R] [MalcevRing A] [MalcevAlgebra R A]
variable [MalcevRing V] [MalcevAlgebra R V]

/-- The identity map on `A` is a `(-1)`-weighted $\mathcal{O}$-operator associated to
`adRep R A`. -/
theorem isWeightedMalcevOOp_neg_one_adRep_id :
    IsWeightedMalcevOOp (adRep R A) (-1 : R) (LinearMap.id : A →ₗ[R] A) :=
  isWeightedMalcevOOp_iff.mpr fun a b ↦ by simp [adRep_apply, MalcevRing.lie_skew b a]

/-- The identity map on `A` is a `(-1)`-weighted Rota–Baxter operator. -/
theorem isMalcevRotaBaxterOp_neg_one_id :
    IsMalcevRotaBaxterOp (-1 : R) (LinearMap.id : A →ₗ[R] A) :=
  (isMalcevRotaBaxterOp_iff_isWeightedMalcevOOp_adRep (-1) LinearMap.id).mpr
    isWeightedMalcevOOp_neg_one_adRep_id

/-- Every idempotent Malcev algebra endomorphism `f` is a `(-1)`-weighted $\mathcal{O}$-operator
associated to `adRep R A`. -/
theorem isWeightedMalcevOOp_neg_one_of_idem_hom (f : MalcevHom R A A) (hf : f.comp f = f) :
    IsWeightedMalcevOOp (adRep R A) (-1 : R) (f : A →ₗ[R] A) := by
  rw [← isMalcevRotaBaxterOp_iff_isWeightedMalcevOOp_adRep, isMalcevRotaBaxterOp_iff]
  intro x y
  have hfxy : ∀ z : A, f (f z) = f z := fun z ↦ DFunLike.congr_fun hf z
  simp only [MalcevHom.coe_toLinearMap, map_add, MalcevHom.map_lie, hfxy, neg_one_smul, map_neg]
  abel

/-- Scalar rescaling of a weighted $\mathcal{O}$-operator: if `T` has weight `wt`, then `ν • T`
has weight `ν * wt`. -/
theorem IsWeightedMalcevOOp.smul {ρ : A →ₗ[R] Module.End R V} {wt : R} {T : V →ₗ[R] A}
    (hT : IsWeightedMalcevOOp ρ wt T) (ν : R) :
    IsWeightedMalcevOOp ρ (ν * wt) (ν • T) :=
  isWeightedMalcevOOp_iff.mpr fun a b ↦ by
    rw [isWeightedMalcevOOp_iff] at hT
    rw [LinearMap.smul_apply, LinearMap.smul_apply, MalcevAlgebra.smul_lie,
      MalcevAlgebra.lie_smul, hT a b, smul_smul, LinearMap.smul_apply]
    simp only [LinearMap.smul_apply, map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul,
      mul_assoc]

/-- Reflection of a `wt`-weighted Rota–Baxter operator `P`: `-(wt • LinearMap.id) - P` is also a
`wt`-weighted Rota–Baxter operator. -/
theorem IsMalcevRotaBaxterOp.neg_wt_sub {wt : R} {P : A →ₗ[R] A} (hP : IsMalcevRotaBaxterOp wt P) :
    IsMalcevRotaBaxterOp wt (-(wt • LinearMap.id) - P) := by
  rw [isMalcevRotaBaxterOp_iff] at hP ⊢
  intro x y
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.id_apply,
    MalcevRing.sub_lie, MalcevRing.neg_lie, MalcevRing.lie_sub, MalcevRing.lie_neg,
    MalcevAlgebra.smul_lie, MalcevAlgebra.lie_smul, map_add, map_sub, map_neg, map_smul,
    smul_sub, smul_neg, hP x y]
  abel

/-- Adjoint $\mathcal{O}$-operator version of `IsMalcevRotaBaxterOp.neg_wt_sub`. -/
theorem IsWeightedMalcevOOp.neg_wt_sub {wt : R} {P : A →ₗ[R] A}
    (hP : IsWeightedMalcevOOp (adRep R A) wt P) :
    IsWeightedMalcevOOp (adRep R A) wt (-(wt • LinearMap.id) - P) :=
  (isMalcevRotaBaxterOp_iff_isWeightedMalcevOOp_adRep wt _).mp
    (((isMalcevRotaBaxterOp_iff_isWeightedMalcevOOp_adRep wt P).mpr hP).neg_wt_sub)

/-- The graph submodule `{⟨T a, a⟩ | a : V}` inside the `wt`-weighted semidirect product
`MalcevSemidirect ρ wt`. -/
@[expose] def graphSubmodule (ρ : A →ₗ[R] Module.End R V) (wt : R) (T : V →ₗ[R] A) :
    Submodule R (MalcevSemidirect ρ wt) where
  carrier := {p | p.fst = T p.snd}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    change (p + q).fst = T (p + q).snd
    rw [MalcevSemidirect.add_fst, MalcevSemidirect.add_snd, map_add, hp, hq]
  smul_mem' r p hp := by
    change (r • p).fst = T (r • p).snd
    rw [MalcevSemidirect.smul_fst, MalcevSemidirect.smul_snd, map_smul, hp]

theorem graphSubmodule_def (ρ : A →ₗ[R] Module.End R V) (wt : R) (T : V →ₗ[R] A) :
    (graphSubmodule ρ wt T : Set (MalcevSemidirect ρ wt)) = {p | p.fst = T p.snd} := rfl

@[simp, grind =] theorem mem_graphSubmodule_iff {ρ : A →ₗ[R] Module.End R V} {wt : R}
    {T : V →ₗ[R] A} {p : MalcevSemidirect ρ wt} :
    p ∈ graphSubmodule ρ wt T ↔ p.fst = T p.snd := Iff.rfl

/-- Graph characterization of `wt`-weighted $\mathcal{O}$-operators on pairs `⟨T a, a⟩` inside
`MalcevSemidirect ρ wt`. -/
theorem isWeightedMalcevOOp_iff_graph_closed (ρ : A →ₗ[R] Module.End R V) (wt : R)
    (T : V →ₗ[R] A) :
    IsWeightedMalcevOOp ρ wt T ↔
      ∀ a b : V, ⁅(⟨T a, a⟩ : MalcevSemidirect ρ wt), ⟨T b, b⟩⁆ ∈ graphSubmodule ρ wt T := by
  simp only [isWeightedMalcevOOp_iff, mem_graphSubmodule_iff, MalcevSemidirect.lie_fst,
    MalcevSemidirect.lie_snd]

/-- Full submodule bracket-closure characterization of `wt`-weighted $\mathcal{O}$-operators inside
`MalcevSemidirect ρ wt`. -/
theorem isWeightedMalcevOOp_iff_forall_mem_graph_closed (ρ : A →ₗ[R] Module.End R V) (wt : R)
    (T : V →ₗ[R] A) :
    IsWeightedMalcevOOp ρ wt T ↔
      ∀ p q : MalcevSemidirect ρ wt,
        p ∈ graphSubmodule ρ wt T → q ∈ graphSubmodule ρ wt T → ⁅p, q⁆ ∈ graphSubmodule ρ wt T := by
  rw [isWeightedMalcevOOp_iff_graph_closed]
  refine ⟨fun h p q hp hq ↦ ?_, fun h a b ↦ h ⟨T a, a⟩ ⟨T b, b⟩ rfl rfl⟩
  rw [mem_graphSubmodule_iff] at hp hq ⊢
  have hpq : p = ⟨T p.snd, p.snd⟩ := by ext <;> simp [hp]
  have hqp : q = ⟨T q.snd, q.snd⟩ := by ext <;> simp [hq]
  rw [hpq, hqp]; exact h p.snd q.snd

/-- Scalar-part bracket computation on standard split-octonion basis elements `e₁, e₄`. -/
theorem octonion_basis_bracket_a :
    let a : AltMalcev (TauCeti.Octonion ℚ) := AltMalcev.of ⟨0, 0, ![1, 0, 0], 0⟩
    let b : AltMalcev (TauCeti.Octonion ℚ) := AltMalcev.of ⟨0, 0, 0, ![1, 0, 0]⟩
    ⁅a, b⁆.toRing.a = 1 := by
  simp [AltMalcev.lie_def, TauCeti.Octonion.mul_a]

/-- Counterexample on `AltMalcev (TauCeti.Octonion ℚ)`: `LinearMap.id` is a `(-1)`-weighted
$\mathcal{O}$-operator, yet its graph is not closed in the unweighted semidirect product
`MalcevSemidirect (adRep ℚ _) 1`. -/
theorem exists_weightedOOp_unweighted_graph_not_closed_octonion :
    IsWeightedMalcevOOp (adRep ℚ (AltMalcev (TauCeti.Octonion ℚ))) (-1) LinearMap.id ∧
      ∃ a b : AltMalcev (TauCeti.Octonion ℚ),
        ⁅(⟨a, a⟩ : MalcevSemidirect (adRep ℚ _) (1 : ℚ)), ⟨b, b⟩⁆ ∉
          graphSubmodule (adRep ℚ _) (1 : ℚ) LinearMap.id := by
  refine ⟨isWeightedMalcevOOp_neg_one_adRep_id,
    AltMalcev.of ⟨0, 0, ![1, 0, 0], 0⟩, AltMalcev.of ⟨0, 0, 0, ![1, 0, 0]⟩, fun hmem ↦ ?_⟩
  rw [mem_graphSubmodule_iff, MalcevSemidirect.lie_fst, MalcevSemidirect.lie_snd] at hmem
  have ha := congrArg (fun x : AltMalcev (TauCeti.Octonion ℚ) ↦ x.toRing.a) hmem
  simp only [LinearMap.id_apply, adRep_apply, one_smul, AltMalcev.toRing_add,
    AltMalcev.toRing_sub, TauCeti.Octonion.add_a, TauCeti.Octonion.sub_a,
    octonion_basis_bracket_a] at ha
  norm_num at ha

/-- Induced Malcev algebra carrier on `V` associated to a `wt`-weighted $\mathcal{O}$-operator
`T : V →ₗ[R] A` with respect to `(V, ρ)`. -/
@[expose] def InducedMalcev {ρ : A →ₗ[R] Module.End R V} (wt : R)
    (T : V →ₗ[R] A) (_hρ : IsMalcevModuleAlgebra R ρ)
    (_hT : IsWeightedMalcevOOp ρ wt T) : Type _ := V

namespace InducedMalcev

section Basic

variable {ρ : A →ₗ[R] Module.End R V} {wt : R} {T : V →ₗ[R] A}
variable {hρ : IsMalcevModuleAlgebra R ρ} {hT : IsWeightedMalcevOOp ρ wt T}

/-- Wraps an element of `V` into `InducedMalcev wt T hρ hT`. -/
@[expose] def of (a : V) : InducedMalcev wt T hρ hT := a

/-- Extracts the underlying element of `V` from `InducedMalcev wt T hρ hT`. -/
@[expose] def toMod (a : InducedMalcev wt T hρ hT) : V := a

@[simp] theorem toMod_of (a : V) : toMod (of a : InducedMalcev wt T hρ hT) = a := rfl
@[simp] theorem of_toMod (a : InducedMalcev wt T hρ hT) : of (toMod a) = a := rfl

instance instNonempty [Nonempty V] : Nonempty (InducedMalcev wt T hρ hT) := ‹Nonempty V›
instance instNontrivial [Nontrivial V] : Nontrivial (InducedMalcev wt T hρ hT) := ‹Nontrivial V›
instance instInhabited [Inhabited V] : Inhabited (InducedMalcev wt T hρ hT) := ‹Inhabited V›
instance instAddCommGroup : AddCommGroup (InducedMalcev wt T hρ hT) :=
  inferInstanceAs (AddCommGroup V)
instance instModule : Module R (InducedMalcev wt T hρ hT) := inferInstanceAs (Module R V)

@[simp] theorem of_zero : of (0 : V) = (0 : InducedMalcev wt T hρ hT) := rfl
@[simp] theorem toMod_zero : toMod (0 : InducedMalcev wt T hρ hT) = 0 := rfl
@[simp] theorem of_add (a b : V) :
    (of (a + b) : InducedMalcev wt T hρ hT) = of a + of b := rfl
@[simp] theorem toMod_add (a b : InducedMalcev wt T hρ hT) :
    toMod (a + b) = toMod a + toMod b := rfl
@[simp] theorem of_neg (a : V) : (of (-a) : InducedMalcev wt T hρ hT) = -of a := rfl
@[simp] theorem toMod_neg (a : InducedMalcev wt T hρ hT) : toMod (-a) = -toMod a := rfl
@[simp] theorem of_sub (a b : V) :
    (of (a - b) : InducedMalcev wt T hρ hT) = of a - of b := rfl
@[simp] theorem toMod_sub (a b : InducedMalcev wt T hρ hT) :
    toMod (a - b) = toMod a - toMod b := rfl
@[simp] theorem of_smul (r : R) (a : V) :
    (of (r • a) : InducedMalcev wt T hρ hT) = r • of a := rfl
@[simp] theorem toMod_smul (r : R) (a : InducedMalcev wt T hρ hT) :
    toMod (r • a) = r • toMod a := rfl

/-- Induced Malcev bracket `⁅a, b⁆ = of (ρ (T a.toMod) b.toMod - ρ (T b.toMod) a.toMod +
wt • ⁅a.toMod, b.toMod⁆)`. -/
instance instBracket : Bracket (InducedMalcev wt T hρ hT) (InducedMalcev wt T hρ hT) :=
  ⟨fun a b ↦ of (ρ (T a.toMod) b.toMod - ρ (T b.toMod) a.toMod + wt • ⁅a.toMod, b.toMod⁆)⟩

@[simp, grind =] theorem lie_def (a b : InducedMalcev wt T hρ hT) :
    ⁅a, b⁆ = of (ρ (T a.toMod) b.toMod - ρ (T b.toMod) a.toMod + wt • ⁅a.toMod, b.toMod⁆) := rfl

private def toGraph : InducedMalcev wt T hρ hT →ₗ[R] MalcevSemidirect ρ wt where
  toFun a := ⟨T a.toMod, a.toMod⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private lemma toGraph_injective :
    Function.Injective (toGraph : InducedMalcev wt T hρ hT →ₗ[R] MalcevSemidirect ρ wt) :=
  fun _ _ h ↦ by
    have hsnd := congrArg MalcevSemidirect.snd h
    exact (of_toMod _).symm.trans ((congrArg (of : V → InducedMalcev wt T hρ hT) hsnd).trans
      (of_toMod _))

private lemma toGraph_map_lie (a b : InducedMalcev wt T hρ hT) :
    (toGraph : InducedMalcev wt T hρ hT →ₗ[R] MalcevSemidirect ρ wt) ⁅a, b⁆ =
      ⁅(toGraph : InducedMalcev wt T hρ hT →ₗ[R] MalcevSemidirect ρ wt) a,
       (toGraph : InducedMalcev wt T hρ hT →ₗ[R] MalcevSemidirect ρ wt) b⁆ := by
  ext <;> simp [toGraph, hT a.toMod b.toMod]

/-- Characteristic-free `MalcevRing` structure on `InducedMalcev wt T hρ hT`. -/
instance instMalcevRing : MalcevRing (InducedMalcev wt T hρ hT) where
  add_lie a b c := by
    apply toGraph_injective (hρ := hρ) (hT := hT)
    simp only [map_add, toGraph_map_lie, MalcevSemidirect.add_lie]
  lie_add a b c := by
    apply toGraph_injective (hρ := hρ) (hT := hT)
    simp only [map_add, toGraph_map_lie, MalcevSemidirect.lie_add]
  lie_self a := by
    apply toGraph_injective (hρ := hρ) (hT := hT)
    simp only [map_zero, toGraph_map_lie, MalcevSemidirect.lie_self]
  malcev_jacobi a b c := by
    apply toGraph_injective (hρ := hρ) (hT := hT)
    let _ := MalcevSemidirect.semidirectWeightedMalcevRing wt hρ
    have hj := MalcevRing.malcev_jacobi_eq
      ((toGraph : InducedMalcev wt T hρ hT →ₗ[R] MalcevSemidirect ρ wt) a)
      ((toGraph : InducedMalcev wt T hρ hT →ₗ[R] MalcevSemidirect ρ wt) b)
      ((toGraph : InducedMalcev wt T hρ hT →ₗ[R] MalcevSemidirect ρ wt) c)
    simpa only [malcevJacobian_apply, map_add, toGraph_map_lie] using hj

/-- Characteristic-free `MalcevAlgebra R` structure on `InducedMalcev wt T hρ hT`. -/
instance instMalcevAlgebra : MalcevAlgebra R (InducedMalcev wt T hρ hT) where
  smul_lie r a b := by
    apply toGraph_injective (hρ := hρ) (hT := hT)
    simp only [map_smul, toGraph_map_lie, MalcevSemidirect.smul_lie]
  lie_smul r a b := by
    apply toGraph_injective (hρ := hρ) (hT := hT)
    simp only [map_smul, toGraph_map_lie, MalcevSemidirect.lie_smul]

/-- `T` lifts to a Malcev algebra homomorphism `InducedMalcev wt T hρ hT → A`. -/
@[expose] def toTargetHom : MalcevHom R (InducedMalcev wt T hρ hT) A where
  toFun a := T a.toMod
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  map_lie' a b := by simp only [lie_def, toMod_of, ← hT a.toMod b.toMod]

@[simp, grind =] theorem toTargetHom_apply (a : InducedMalcev wt T hρ hT) :
    (toTargetHom : InducedMalcev wt T hρ hT → A) a = T a.toMod := rfl

end Basic

end InducedMalcev

section InducedMorphisms

variable {A' V' : Type*} [MalcevRing A'] [MalcevAlgebra R A'] [MalcevRing V'] [MalcevAlgebra R V']
variable {ρ : A →ₗ[R] Module.End R V} {ρ' : A' →ₗ[R] Module.End R V'}
variable {wt : R} {T : V →ₗ[R] A} {T' : V' →ₗ[R] A'}
variable {hρ : IsMalcevModuleAlgebra R ρ} {hρ' : IsMalcevModuleAlgebra R ρ'}
variable {hT : IsWeightedMalcevOOp ρ wt T} {hT' : IsWeightedMalcevOOp ρ' wt T'}

/-- A homomorphism `f : WeightedMalcevOOpHom ρ T ρ' T'` induces a Malcev algebra homomorphism
between the induced Malcev algebras `InducedMalcev wt T hρ hT → InducedMalcev wt T' hρ' hT'`. -/
@[expose] def WeightedMalcevOOpHom.inducedMalcevHom (f : WeightedMalcevOOpHom ρ T ρ' T') :
    MalcevHom R (InducedMalcev wt T hρ hT) (InducedMalcev wt T' hρ' hT') where
  toFun a := InducedMalcev.of (f.modHom a.toMod)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  map_lie' a b := by
    simp only [InducedMalcev.lie_def, InducedMalcev.toMod_of, map_add, map_sub, map_smul,
      MalcevHom.map_lie, f.equivar, f.comm]

@[simp, grind =] theorem WeightedMalcevOOpHom.inducedMalcevHom_apply
    (f : WeightedMalcevOOpHom ρ T ρ' T') (a : InducedMalcev wt T hρ hT) :
    (f.inducedMalcevHom : InducedMalcev wt T hρ hT → InducedMalcev wt T' hρ' hT') a =
      InducedMalcev.of (f.modHom a.toMod) := rfl

/-- An isomorphism `e : WeightedMalcevOOpEquiv ρ T ρ' T'` induces a Malcev algebra equivalence
between `InducedMalcev wt T hρ hT` and `InducedMalcev wt T' hρ' hT'`. -/
@[expose] def WeightedMalcevOOpEquiv.inducedMalcevEquiv (e : WeightedMalcevOOpEquiv ρ T ρ' T') :
    MalcevEquiv R (InducedMalcev wt T hρ hT) (InducedMalcev wt T' hρ' hT') where
  toFun a := InducedMalcev.of (e.modEquiv a.toMod)
  invFun b := InducedMalcev.of (e.modEquiv.symm b.toMod)
  left_inv a := by simp
  right_inv b := by simp
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  map_lie' a b := by
    simp only [InducedMalcev.lie_def, InducedMalcev.toMod_of, map_add, map_sub, map_smul,
      MalcevEquiv.map_lie, e.equivar, e.comm]

@[simp, grind =] theorem WeightedMalcevOOpEquiv.inducedMalcevEquiv_apply
    (e : WeightedMalcevOOpEquiv ρ T ρ' T') (a : InducedMalcev wt T hρ hT) :
    (e.inducedMalcevEquiv : InducedMalcev wt T hρ hT → InducedMalcev wt T' hρ' hT') a =
      InducedMalcev.of (e.modEquiv a.toMod) := rfl

end InducedMorphisms

section NijenhuisCharacterization

/-- Nijenhuis characterization of `wt`-weighted $\mathcal{O}$-operators inside the `(-wt)`-weighted
semidirect product `MalcevSemidirect ρ (-wt)`, valid in arbitrary characteristic. -/
theorem isWeightedMalcevOOp_iff_semidirectNijenhuisMap {ρ : A →ₗ[R] Module.End R V}
    (hρ : IsMalcevModuleAlgebra R ρ) (wt : R) (T : V →ₗ[R] A) :
    IsWeightedMalcevOOp ρ wt T ↔
      @IsMalcevNijenhuisOp R (MalcevSemidirect ρ (-wt)) _
        (MalcevSemidirect.semidirectWeightedMalcevRing (-wt) hρ)
        (MalcevSemidirect.semidirectWeightedMalcevAlgebra (-wt) hρ)
        (semidirectNijenhuisMap ρ (-wt) T) := by
  let _ := MalcevSemidirect.semidirectWeightedMalcevRing (-wt) hρ
  let _ := MalcevSemidirect.semidirectWeightedMalcevAlgebra (-wt) hρ
  rw [isWeightedMalcevOOp_iff, isMalcevNijenhuisOp_iff]
  refine ⟨fun h p q ↦ ?_, fun h a b ↦ ?_⟩
  · ext
    · simp only [MalcevSemidirect.lie_fst, semidirectNijenhuisMap_fst,
        MalcevSemidirect.sub_fst, MalcevSemidirect.lie_snd, semidirectNijenhuisMap_snd,
        LinearMap.add_apply, map_zero, map_sub, map_add, map_neg, map_smul,
        MalcevRing.add_lie, MalcevRing.lie_add, MalcevRing.zero_lie,
        smul_zero, add_zero, sub_zero, neg_smul, h p.snd q.snd]
      have hskew : ⁅q.fst, p.fst⁆ + ⁅T q.snd, p.fst⁆ = -(⁅p.fst, q.fst⁆ + ⁅p.fst, T q.snd⁆) := by
        rw [MalcevRing.lie_skew q.fst p.fst, MalcevRing.lie_skew (T q.snd) p.fst]; abel
      rw [hskew]; abel
    · simp
  · have h' := congrArg MalcevSemidirect.fst
      (h (MalcevSemidirect.inr ρ (-wt) a) (MalcevSemidirect.inr ρ (-wt) b))
    simp only [semidirectNijenhuisMap_fst, semidirectNijenhuisMap_snd, MalcevSemidirect.inr_fst,
      MalcevSemidirect.inr_snd, zero_add, MalcevSemidirect.lie_fst, MalcevSemidirect.sub_fst,
      MalcevSemidirect.sub_snd, MalcevSemidirect.lie_snd, map_zero, zero_sub, sub_zero, neg_smul,
      LinearMap.zero_apply, map_neg, MalcevRing.zero_lie, MalcevRing.lie_zero, smul_zero,
      add_zero] at h'
    rw [h', map_add, neg_neg, add_comm]

/-- Counterexample on `AltMalcev (TauCeti.Octonion ℚ)`: `-LinearMap.id` is a `1`-weighted
$\mathcal{O}$-operator, yet the unweighted Nijenhuis block map fails `IsMalcevNijenhuisOp` on
`MalcevSemidirect (adRep ℚ _) 1`. -/
theorem not_isMalcevNijenhuisOp_unweighted_neg_id_octonion :
    let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
    IsWeightedMalcevOOp (adRep ℚ (AltMalcev (TauCeti.Octonion ℚ))) 1 (-LinearMap.id) ∧
      ¬ @IsMalcevNijenhuisOp ℚ
          (MalcevSemidirect (adRep ℚ (AltMalcev (TauCeti.Octonion ℚ))) (1 : ℚ)) _
          (MalcevSemidirect.semidirectMalcevRing adRep_isMalcevModuleAlgebra)
          (MalcevSemidirect.semidirectMalcevAlgebra adRep_isMalcevModuleAlgebra)
          (semidirectNijenhuisMap (adRep ℚ _) (1 : ℚ) (-LinearMap.id)) := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let _ := MalcevSemidirect.semidirectMalcevRing (R := ℚ)
    (A := AltMalcev (TauCeti.Octonion ℚ)) adRep_isMalcevModuleAlgebra
  let _ := MalcevSemidirect.semidirectMalcevAlgebra (R := ℚ)
    (A := AltMalcev (TauCeti.Octonion ℚ)) adRep_isMalcevModuleAlgebra
  have hid : IsWeightedMalcevOOp (adRep ℚ (AltMalcev (TauCeti.Octonion ℚ))) 1 (-LinearMap.id) := by
    have h := (isWeightedMalcevOOp_neg_one_adRep_id
      (R := ℚ) (A := AltMalcev (TauCeti.Octonion ℚ))).smul (-1 : ℚ)
    rwa [neg_mul, one_mul, neg_neg, neg_one_smul] at h
  refine ⟨hid, fun hN ↦ ?_⟩
  rw [isMalcevNijenhuisOp_iff] at hN
  let a : AltMalcev (TauCeti.Octonion ℚ) := AltMalcev.of ⟨0, 0, ![1, 0, 0], 0⟩
  let b : AltMalcev (TauCeti.Octonion ℚ) := AltMalcev.of ⟨0, 0, 0, ![1, 0, 0]⟩
  have hfst := congrArg (fun p : MalcevSemidirect (adRep ℚ _) (1 : ℚ) ↦ p.fst.toRing.a)
    (hN (MalcevSemidirect.inr _ 1 a) (MalcevSemidirect.inr _ 1 b))
  simp only [semidirectNijenhuisMap_fst, semidirectNijenhuisMap_snd, MalcevSemidirect.inr_fst,
    MalcevSemidirect.inr_snd, LinearMap.neg_apply, LinearMap.id_apply, zero_add,
    MalcevSemidirect.lie_fst, MalcevSemidirect.lie_snd, MalcevSemidirect.sub_fst,
    MalcevSemidirect.sub_snd, adRep_apply, map_zero, zero_sub, sub_zero, one_smul,
    MalcevRing.lie_zero, MalcevRing.zero_lie, MalcevRing.neg_lie, MalcevRing.lie_neg,
    neg_neg, MalcevRing.lie_skew b a, AltMalcev.lie_def, AltMalcev.toRing_of,
    AltMalcev.toRing_add, AltMalcev.toRing_sub, AltMalcev.toRing_neg, TauCeti.Octonion.add_a,
    TauCeti.Octonion.sub_a, TauCeti.Octonion.neg_a, TauCeti.Octonion.mul_a, a, b, mul_zero,
    zero_add, Matrix.dotProduct_cons, Matrix.head_cons, Matrix.tail_cons,
    Matrix.dotProduct_of_isEmpty, mul_one, add_zero] at hfst
  norm_num at hfst

/-- Counterexample on `AltMalcev (TauCeti.Octonion ℚ)`: `LinearMap.id` is `(-1)`-weighted, yet
using the same weight `-1` (instead of `+1`) in `MalcevSemidirect` fails `IsMalcevNijenhuisOp`. -/
theorem not_isMalcevNijenhuisOp_same_sign_id_octonion :
    let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
    IsWeightedMalcevOOp (adRep ℚ (AltMalcev (TauCeti.Octonion ℚ))) (-1) LinearMap.id ∧
      ¬ @IsMalcevNijenhuisOp ℚ
          (MalcevSemidirect (adRep ℚ (AltMalcev (TauCeti.Octonion ℚ))) (-1 : ℚ)) _
          (MalcevSemidirect.semidirectWeightedMalcevRing (-1) adRep_isMalcevModuleAlgebra)
          (MalcevSemidirect.semidirectWeightedMalcevAlgebra (-1) adRep_isMalcevModuleAlgebra)
          (semidirectNijenhuisMap (adRep ℚ _) (-1 : ℚ) LinearMap.id) := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let _ := MalcevSemidirect.semidirectWeightedMalcevRing (R := ℚ)
    (A := AltMalcev (TauCeti.Octonion ℚ)) (-1) adRep_isMalcevModuleAlgebra
  let _ := MalcevSemidirect.semidirectWeightedMalcevAlgebra (R := ℚ)
    (A := AltMalcev (TauCeti.Octonion ℚ)) (-1) adRep_isMalcevModuleAlgebra
  refine ⟨isWeightedMalcevOOp_neg_one_adRep_id, fun hN ↦ ?_⟩
  rw [isMalcevNijenhuisOp_iff] at hN
  let a : AltMalcev (TauCeti.Octonion ℚ) := AltMalcev.of ⟨0, 0, ![1, 0, 0], 0⟩
  let b : AltMalcev (TauCeti.Octonion ℚ) := AltMalcev.of ⟨0, 0, 0, ![1, 0, 0]⟩
  have hfst := congrArg (fun p : MalcevSemidirect (adRep ℚ _) (-1 : ℚ) ↦ p.fst.toRing.a)
    (hN (MalcevSemidirect.inr _ (-1) a) (MalcevSemidirect.inr _ (-1) b))
  simp only [semidirectNijenhuisMap_fst, semidirectNijenhuisMap_snd, MalcevSemidirect.inr_fst,
    MalcevSemidirect.inr_snd, LinearMap.id_apply, zero_add, MalcevSemidirect.lie_fst,
    MalcevSemidirect.lie_snd, MalcevSemidirect.sub_fst, MalcevSemidirect.sub_snd, adRep_apply,
    map_zero, zero_sub, sub_zero, neg_one_smul, MalcevRing.lie_zero, MalcevRing.zero_lie,
    MalcevRing.lie_skew b a, AltMalcev.lie_def, AltMalcev.toRing_of, AltMalcev.toRing_add,
    AltMalcev.toRing_sub, AltMalcev.toRing_neg, TauCeti.Octonion.add_a, TauCeti.Octonion.sub_a,
    TauCeti.Octonion.neg_a, TauCeti.Octonion.mul_a, a, b, mul_zero, zero_add,
    Matrix.dotProduct_cons, Matrix.head_cons, Matrix.tail_cons, Matrix.dotProduct_of_isEmpty,
    mul_one, add_zero] at hfst
  norm_num at hfst

end NijenhuisCharacterization

end WeightedOOpSection

end Papers.arxiv_2206_03629
