module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Cros, Pierre-Olivier Amblard,
   Christophe Prieur, Jean-François Da Rocha, "Conic Frameworks Infinitesimal Rigidity",
   arXiv:2207.03310 (arXiv:2207.03310v1), https://arxiv.org/abs/2207.03310. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2207_03310.FieldExtension

/-!
# Multidimensional Generic Rank Invariance, Theorem 4.1, and Algebraic Invertibility

Generic rank maximization (Lemma 4.5), conic-equivalence rank invariance (Lemma 4.6), the
multidimensional generic rigidity dichotomy (Theorem 4.1), and the algebraic invertibility lemma
for $D(H, p) + A(p)$ (Lemma 4.9 and Appendix A.2) of Cros, Amblard, Prieur, and Da Rocha,
*Conic Frameworks Infinitesimal Rigidity* (`arXiv:2207.03310v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2207.03310».rank_conicRigidityMatrix_le_of_isGenericConicConfig`: Lemma 4.5.
* `Papers.«arxiv-2207.03310».rank_conicRigidityMatrix_eq_of_areConicEquivalent`: Lemma 4.6.
* `Papers.«arxiv-2207.03310».rank_conicRigidityMatrix_eq_of_toConicGraph_eq`,
  `Papers.«arxiv-2207.03310».multidimensional_conic_rigidity_dichotomy`,
  `Papers.«arxiv-2207.03310».ConicGraph.isRigidIn_iff_exists`,
  `Papers.«arxiv-2207.03310».ConicGraph.isIndependentIn_iff_exists`: Theorem 4.1 and existential
  characterizations.
* `Papers.«arxiv-2207.03310».det_diag_distElem_add_ne_zero_of_disjoint`,
  `Papers.«arxiv-2207.03310».det_diag_dist_add_ne_zero_of_disjoint`,
  `Papers.«arxiv-2207.03310».isUnit_diag_dist_add_of_disjoint`: Lemma 4.9 and Appendix A.2.

## Source correspondence

* `article.tex` (`arXiv:2207.03310v1`):
  - `\label{the: Multidimensional case rigidity}` (L375--377, L510--517):
    `rank_conicRigidityMatrix_eq_of_toConicGraph_eq`, `multidimensional_conic_rigidity_dichotomy`,
    `ConicGraph.isRigidIn_iff_exists`, `ConicGraph.isIndependentIn_iff_exists`.
  - `\label{lem: Generic configuration maximizes the rank}` (L486--495):
    `rank_conicRigidityMatrix_le_of_isGenericConicConfig`,
    `isGreatest_rank_conicRigidityMatrix_of_isGenericConicConfig`.
  - `\label{lem: Generic configuration equivalent rank}` (L499--507):
    `rank_conicRigidityMatrix_eq_of_areConicEquivalent`.
  - `\label{lem: Inversibility algebric}` (L548--552, L927--941):
    `det_diag_dist_add_ne_zero_of_disjoint`, `isUnit_diag_dist_add_of_disjoint`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2207_03310


/-! ### Section 4.2: Symbolic Conic Rigidity Matrix, Lemmas 4.5 & 4.6, and Theorem 4.1 -/

section GenericRankAndTheorem41

private noncomputable def sym2DistAt {V : Type*} {d : ℕ} (x : V → EuclideanSpace ℝ (Fin d))
    (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u w ↦ ‖x u - x w‖, fun u w ↦ norm_sub_rev (x u) (x w)⟩ e

private noncomputable def evalPolySpatial {V : Type*} {d : ℕ} (E : Finset (Sym2 V))
    (x : V → EuclideanSpace ℝ (Fin d)) : MvPolynomial ((V × Fin d) ⊕ E) ℚ →ₐ[ℚ] ℝ :=
  MvPolynomial.aeval (Sum.elim (fun zi : V × Fin d ↦ x zi.1 zi.2) (fun e : E ↦ sym2DistAt x e.1))

private lemma exists_powerset_expansion_evalPolySpatial {V : Type*} {d : ℕ}
    (E : Finset (Sym2 V)) (P : MvPolynomial ((V × Fin d) ⊕ E) ℚ) :
    ∃ c : E.powerset → MvPolynomial (V × Fin d) ℚ, ∀ x : V → EuclideanSpace ℝ (Fin d),
      evalPolySpatial E x P = ∑ F : E.powerset,
        MvPolynomial.aeval (fun zi : V × Fin d ↦ x zi.1 zi.2) (c F) *
          ∏ e ∈ F.1, sym2DistAt x e := by
  classical
  induction P using MvPolynomial.induction_on with
  | C q =>
    refine ⟨fun F ↦ if F.1 = ∅ then MvPolynomial.C q else 0, fun x ↦ ?_⟩
    rw [evalPolySpatial, MvPolynomial.aeval_C,
      Finset.sum_eq_single ⟨∅, Finset.empty_mem_powerset E⟩]
    · simp
    · intro F _ hF; have hne : F.1 ≠ ∅ := fun h ↦ hF (Subtype.ext h); simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | add P₁ P₂ ih₁ ih₂ =>
    obtain ⟨c₁, hc₁⟩ := ih₁; obtain ⟨c₂, hc₂⟩ := ih₂
    exact ⟨fun F ↦ c₁ F + c₂ F, fun x ↦ by
      simp only [map_add, hc₁ x, hc₂ x, add_mul, Finset.sum_add_distrib]⟩
  | mul_X P idx ih =>
    obtain ⟨c, hc⟩ := ih
    rcases idx with zi | ⟨e₀, he₀⟩
    · refine ⟨fun F ↦ c F * MvPolynomial.X zi, fun x ↦ ?_⟩
      simp only [evalPolySpatial, map_mul, MvPolynomial.aeval_X, Sum.elim_inl] at *
      rw [hc x, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · let toggleFun : E.powerset → E.powerset := fun F ↦
        if e₀ ∈ F.1 then ⟨F.1.erase e₀, Finset.mem_powerset.mpr
            ((Finset.erase_subset e₀ F.1).trans (Finset.mem_powerset.mp F.2))⟩
        else ⟨insert e₀ F.1, Finset.mem_powerset.mpr
            (Finset.insert_subset he₀ (Finset.mem_powerset.mp F.2))⟩
      have htoggle_inv : Function.Involutive toggleFun := fun F ↦ by
        dsimp [toggleFun]; split_ifs with h1 h2 h2
        · exact (Finset.notMem_erase e₀ F.1 h2).elim
        · exact Subtype.ext (Finset.insert_erase h1)
        · exact Subtype.ext (Finset.erase_insert h1)
        · exact (h2 (Finset.mem_insert_self e₀ F.1)).elim
      let toggle : E.powerset ≃ E.powerset := htoggle_inv.toPerm
      let c' : E.powerset → MvPolynomial (V × Fin d) ℚ := fun G ↦
        if e₀ ∈ G.1 then c (toggle G) else c (toggle G) * distSqMvPoly d e₀
      refine ⟨c', fun x ↦ ?_⟩
      have hxX : evalPolySpatial E x (MvPolynomial.X (.inr ⟨e₀, he₀⟩)) = sym2DistAt x e₀ := by
        simp [evalPolySpatial]
      rw [map_mul, hxX, hc x, Finset.sum_mul, ← Equiv.sum_comp toggle]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      by_cases hmem : e₀ ∈ F.1
      · have hc'F : c' F = c (toggle F) := by simp [c', hmem]
        have herase : (toggle F).1 = F.1.erase e₀ := by
          change (toggleFun F).1 = F.1.erase e₀; simp [toggleFun, hmem]
        rw [hc'F, herase, ← Finset.mul_prod_erase F.1 (sym2DistAt x) hmem]; ring
      · have hc'F : c' F = c (toggle F) * distSqMvPoly d e₀ := by simp [c', hmem]
        have hins : (toggle F).1 = insert e₀ F.1 := by
          change (toggleFun F).1 = insert e₀ F.1; simp [toggleFun, hmem]
        have hsq : MvPolynomial.aeval (fun zi : V × Fin d ↦ x zi.1 zi.2) (distSqMvPoly d e₀) =
            sym2DistAt x e₀ * sym2DistAt x e₀ := by
          induction e₀ using Sym2.inductionOn with | _ u w =>
          rw [distSqMvPoly_mk, sym2DistAt, Sym2.lift_mk, ← sq, ← real_inner_self_eq_norm_sq]
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, map_sum,
            sq, map_mul, map_sub, MvPolynomial.aeval_X]
        rw [hc'F, map_mul, hsq, hins, Finset.prod_insert hmem]; ring

private lemma evalPolySpatial_eq_zero_of_isGenericConfig {V : Type*} [Finite V] {d : ℕ}
    (hd : 2 ≤ d) {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag)
    {P : MvPolynomial ((V × Fin d) ⊕ E) ℚ} {x : V → EuclideanSpace ℝ (Fin d)}
    (hx : EuclideanGeometry.IsGenericConfig x) (h0 : evalPolySpatial E x P = 0)
    (x' : V → EuclideanSpace ℝ (Fin d)) : evalPolySpatial E x' P = 0 := by
  classical
  obtain ⟨c, hc⟩ := exists_powerset_expansion_evalPolySpatial E P
  let ι := algebraMap (MvPolynomial (V × Fin d) ℚ) (CoordRatField V d)
  let f : conicFuncSpace d E := ∑ F : E.powerset, ι (c F) • conicNaturalBasis hd hE F
  have hfx : f.1 ⟨x, hx⟩ = 0 := by
    have hsum : f.1 ⟨x, hx⟩ = ∑ F : E.powerset,
        MvPolynomial.aeval (fun zi : V × Fin d ↦ x zi.1 zi.2) (c F) *
          ∏ e ∈ F.1, sym2DistAt x e := by
      rw [← evalConicFuncSpace_apply ⟨x, hx⟩ f]
      dsimp only [f]
      rw [evalConicFuncSpace_sum]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      rw [evalConicFuncSpace_smul]; dsimp only [ι]
      rw [evalCoordRatAt_algebraMap, conicNaturalBasis_apply, evalConicFuncSpace_apply,
        conicBasisVec_coe, Finset.prod_apply]
      congr 1; refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [distFunc_apply]; rfl
    rw [hsum, ← hc x]; exact h0
  have hf0 : f = 0 := eq_zero_of_apply_generic_eq_zero hd hE hx hfx
  have hc0 : ∀ F : E.powerset, c F = 0 := fun F ↦
    IsFractionRing.injective (MvPolynomial (V × Fin d) ℚ) (CoordRatField V d) <|
      (Fintype.linearIndependent_iff.mp (conicNaturalBasis hd hE).linearIndependent
        (fun G ↦ ι (c G)) hf0 F).trans (map_zero ι).symm
  simp [hc x', hc0]

/-- Lemma 4.5 (`\label{lem: Generic configuration maximizes the rank}`, L486–495): for $d \ge 2$ and
any generic conic configuration $p$, $\mathrm{rank}\,M(\Gamma, p') \le \mathrm{rank}\,M(\Gamma, p)$
for every configuration $p'$ of $\Gamma$. -/
theorem rank_conicRigidityMatrix_le_of_isGenericConicConfig {V : Type*} [Fintype V] {d : ℕ}
    (hd : 2 ≤ d) (Γ : Digraph V) {p : V → EuclideanSpace ℝ (Fin d) × ℝ}
    (hp : IsGenericConicConfig p) (p' : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    (conicRigidityMatrix Γ p').rank ≤ (conicRigidityMatrix Γ p).rank := by
  classical
  let _ : DecidableRel Γ.toSimpleGraphInclusive.Adj := Classical.decRel _
  let E := Γ.toSimpleGraphInclusive.edgeFinset
  have hE : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦
    Γ.toSimpleGraphInclusive.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
  let Msym : Matrix {e : V × V // Γ.Adj e.1 e.2} ((V × Fin d) ⊕ V)
      (MvPolynomial ((V × Fin d) ⊕ E) ℚ) :=
    Matrix.of fun e ↦ Sum.elim
      (fun zi ↦
        (if zi.1 = e.1.1 then
          MvPolynomial.X (.inl (e.1.1, zi.2)) - MvPolynomial.X (.inl (e.1.2, zi.2)) else 0) +
        (if zi.1 = e.1.2 then
          MvPolynomial.X (.inl (e.1.2, zi.2)) - MvPolynomial.X (.inl (e.1.1, zi.2)) else 0))
      (fun z ↦ (if hne : e.1.1 = e.1.2 then 0 else MvPolynomial.X (.inr ⟨s(e.1.1, e.1.2),
          SimpleGraph.mem_edgeFinset.mpr (Γ.toSimpleGraphInclusive.mem_edgeSet.mpr
            ⟨hne, .inl e.2⟩)⟩)) * ((if z = e.1.2 then 1 else 0) - (if z = e.1.1 then 1 else 0)))
  have hmap : ∀ q : V → EuclideanSpace ℝ (Fin d) × ℝ,
      Msym.map (evalPolySpatial E (spatialPos q)) = conicRigidityMatrix Γ q := by
    intro q; ext e (zi | z)
    · simp only [Matrix.map_apply, Msym, Matrix.of_apply, Sum.elim_inl,
        conicRigidityMatrix_apply_inl, conicEuclideanBlock_apply, evalPolySpatial, map_add]
      congr 1 <;> split_ifs <;> simp [spatialPos_apply]
    · simp only [Matrix.map_apply, Msym, Matrix.of_apply, Sum.elim_inr,
        conicRigidityMatrix_apply_inr, conicBiasBlock_apply, evalPolySpatial, map_mul, map_sub]
      congr 1
      · split_ifs with hne
        · rw [hne]; simp
        · simp [sym2DistAt, spatialPos_apply]
      · split_ifs <;> simp
  let _ : Fintype {e : V × V // Γ.Adj e.1 e.2} := Subtype.fintype _
  rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]; intro r c
  have hp_zero : ((conicRigidityMatrix Γ p).submatrix r c).det = 0 :=
    (Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp le_rfl) r c
  have hdet_eq : ∀ q : V → EuclideanSpace ℝ (Fin d) × ℝ,
      ((conicRigidityMatrix Γ q).submatrix r c).det =
        evalPolySpatial E (spatialPos q) ((Msym.submatrix r c).det) := by
    intro q; rw [← hmap q]
    change ((Msym.submatrix r c).map (evalPolySpatial E (spatialPos q)).toRingHom).det = _
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  rw [hdet_eq p] at hp_zero; rw [hdet_eq p']
  exact evalPolySpatial_eq_zero_of_isGenericConfig hd hE (isGenericConicConfig_iff.mp hp) hp_zero
    (spatialPos p')

/-- Maximum-rank formulation of Lemma 4.5 (`\label{lem: Generic configuration maximizes the rank}`,
L488–491). -/
theorem isGreatest_rank_conicRigidityMatrix_of_isGenericConicConfig {V : Type*} [Fintype V]
    {d : ℕ} (hd : 2 ≤ d) (Γ : Digraph V) {p : V → EuclideanSpace ℝ (Fin d) × ℝ}
    (hp : IsGenericConicConfig p) :
    IsGreatest (Set.range fun p' : V → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (conicRigidityMatrix Γ p').rank) (conicRigidityMatrix Γ p).rank :=
  ⟨⟨p, rfl⟩, fun _ ⟨p', heq⟩ ↦ heq ▸ rank_conicRigidityMatrix_le_of_isGenericConicConfig hd Γ hp p'⟩

/-- Any two generic configurations of the same digraph $\Gamma$ in dimension $d \ge 2$ yield equal
ranks of `conicRigidityMatrix Γ` (L513). -/
theorem rank_conicRigidityMatrix_eq_of_isGenericConicConfig {V : Type*} [Fintype V] {d : ℕ}
    (hd : 2 ≤ d) (Γ : Digraph V) {p p' : V → EuclideanSpace ℝ (Fin d) × ℝ}
    (hp : IsGenericConicConfig p) (hp' : IsGenericConicConfig p') :
    (conicRigidityMatrix Γ p).rank = (conicRigidityMatrix Γ p').rank :=
  le_antisymm (rank_conicRigidityMatrix_le_of_isGenericConicConfig hd Γ hp' p)
    (rank_conicRigidityMatrix_le_of_isGenericConicConfig hd Γ hp p')

private lemma card_add_card_eq_symmDiff_add_two_mul_inter {α : Type*} [DecidableEq α]
    (A B : Finset α) : A.card + B.card = (symmDiff A B).card + 2 * (A ∩ B).card := by
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hB
  have hdj : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdj]; omega

private noncomputable def conicSignFlipLinearEquiv {V : Type*} [Finite V] {d : ℕ} (hd : 2 ≤ d)
    {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (S_flip : Finset (Sym2 V)) :
    conicFuncSpace d E ≃ₗ[CoordRatField V d] conicFuncSpace d E := by
  classical
  let b := conicNaturalBasis hd hE
  let L : conicFuncSpace d E →ₗ[CoordRatField V d] conicFuncSpace d E :=
    b.constr (CoordRatField V d) fun F ↦ ((-1 : CoordRatField V d) ^ (F.1 ∩ S_flip).card) • b F
  have hL_inv : ∀ x : conicFuncSpace d E, L (L x) = x := by
    suffices L.comp L = LinearMap.id from fun x ↦ DFunLike.congr_fun this x
    refine b.ext fun F ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, L, Module.Basis.constr_basis, map_smul,
      smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  exact { toLinearMap := L, invFun := L, left_inv := hL_inv, right_inv := hL_inv }

/-- Sign-flipping $\mathbb{K}$-algebra automorphism of $\mathbb{L}(E)$ negating $D_e$ for
$e \in S_{\mathrm{flip}}$ and fixing $D_e$ for $e \notin S_{\mathrm{flip}}$ (Lemma 4.6, L505–507).
-/
noncomputable def conicSignFlipAlgEquiv {V : Type*} [Finite V] {d : ℕ} (hd : 2 ≤ d)
    {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (S_flip : Finset (Sym2 V)) :
    conicFuncSpace d E ≃ₐ[CoordRatField V d] conicFuncSpace d E := by
  classical
  let b := conicNaturalBasis hd hE
  let eL := conicSignFlipLinearEquiv hd hE S_flip
  have heL_apply : ∀ F : E.powerset,
      eL (b F) = ((-1 : CoordRatField V d) ^ (F.1 ∩ S_flip).card) • b F := fun F ↦ by
    change ((b.constr (CoordRatField V d) _) (b F)) = _; rw [Module.Basis.constr_basis]
  have hL_one : eL 1 = 1 := by
    have h1 : (1 : conicFuncSpace d E) = b ⟨∅, Finset.empty_mem_powerset E⟩ := by
      simp [b]
    rw [h1, heL_apply]; simp
  have hL_mul : ∀ x y : conicFuncSpace d E, eL (x * y) = eL x * eL y := by
    suffices ∀ F₁ F₂ : E.powerset, eL (b F₁ * b F₂) = eL (b F₁) * eL (b F₂) by
      intro x y
      have hx : x ∈ Submodule.span (CoordRatField V d) (Set.range b) := by rw [b.span_eq]; trivial
      refine Submodule.span_induction (fun a ha ↦ ?_) (by rw [zero_mul, eL.map_zero, zero_mul])
        (fun u v _ _ hu hv ↦ by rw [add_mul, map_add, map_add, add_mul, hu, hv])
        (fun c u _ hu ↦ by rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hu]) hx
      obtain ⟨F₁, rfl⟩ := ha
      have hy : y ∈ Submodule.span (CoordRatField V d) (Set.range b) := by rw [b.span_eq]; trivial
      refine Submodule.span_induction (fun a ha ↦ ?_) (by rw [mul_zero, eL.map_zero, mul_zero])
        (fun u v _ _ hu hv ↦ by rw [mul_add, map_add, map_add, mul_add, hu, hv])
        (fun c u _ hu ↦ by rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hu]) hy
      obtain ⟨F₂, rfl⟩ := ha; exact this F₁ F₂
    intro F₁ F₂
    have hmul : b F₁ * b F₂ = (∏ e ∈ F₁.1 ∩ F₂.1, distSqRat d e) •
        b ⟨symmDiff F₁.1 F₂.1, Finset.mem_powerset.mpr <|
          (Finset.symmDiff_def F₁.1 F₂.1).symm ▸ Finset.union_subset
            (Finset.sdiff_subset.trans (Finset.mem_powerset.mp F₁.2))
            (Finset.sdiff_subset.trans (Finset.mem_powerset.mp F₂.2))⟩ := by
      simp only [b, conicNaturalBasis_apply]; exact conicBasisVec_mul d E F₁ F₂
    rw [heL_apply, heL_apply, smul_mul_smul_comm, hmul, map_smul, heL_apply, smul_smul, smul_smul,
      mul_comm (∏ e ∈ F₁.1 ∩ F₂.1, distSqRat d e), ← pow_add]
    have hset : symmDiff F₁.1 F₂.1 ∩ S_flip = symmDiff (F₁.1 ∩ S_flip) (F₂.1 ∩ S_flip) := by
      ext e; simp only [Finset.mem_inter, Finset.mem_symmDiff]; tauto
    rw [hset, card_add_card_eq_symmDiff_add_two_mul_inter (F₁.1 ∩ S_flip) (F₂.1 ∩ S_flip),
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  exact AlgEquiv.ofLinearEquiv eL hL_one hL_mul

private lemma conicSignFlipAlgEquiv_distFuncElem {V : Type*} [Finite V] {d : ℕ}
    (hd : 2 ≤ d) {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (S_flip : Finset (Sym2 V))
    [DecidablePred (· ∈ S_flip)] {e : Sym2 V} (he : e ∈ E) :
    conicSignFlipAlgEquiv hd hE S_flip (distFuncElem d he) =
      if e ∈ S_flip then -distFuncElem d he else distFuncElem d he := by
  classical
  let idx : E.powerset := ⟨{e}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr he)⟩
  have hb : distFuncElem d he = conicNaturalBasis hd hE idx := by
    rw [conicNaturalBasis_apply]; exact (conicBasisVec_singleton d he).symm
  have happ : conicSignFlipAlgEquiv hd hE S_flip (distFuncElem d he) =
      ((-1 : CoordRatField V d) ^ (idx.1 ∩ S_flip).card) • distFuncElem d he := by
    conv_lhs => rw [hb]
    change conicSignFlipLinearEquiv hd hE S_flip (conicNaturalBasis hd hE idx) = _
    change ((conicNaturalBasis hd hE).constr (CoordRatField V d) _)
      (conicNaturalBasis hd hE idx) = _
    rw [Module.Basis.constr_basis, ← hb]
  rw [happ]; by_cases hs : e ∈ S_flip
  · have h1 : (idx.1 ∩ S_flip).card = 1 := by
      change (({e} : Finset (Sym2 V)) ∩ S_flip).card = 1
      rw [Finset.singleton_inter_of_mem hs, Finset.card_singleton]
    rw [h1, pow_one, neg_one_smul]; simp [hs]
  · have h0 : (idx.1 ∩ S_flip).card = 0 := by
      change (({e} : Finset (Sym2 V)) ∩ S_flip).card = 0
      rw [Finset.singleton_inter_of_notMem hs, Finset.card_empty]
    rw [h0, pow_zero, one_smul]; simp [hs]

/-- Lemma 4.6 (`\label{lem: Generic configuration equivalent rank}`, L499–507): for $d \ge 2$,
loopless conic-equivalent digraphs $\Gamma, \Gamma'$, and any generic conic configuration $p$,
$\mathrm{rank}\,M(\Gamma, p) = \mathrm{rank}\,M(\Gamma', p)$. -/
theorem rank_conicRigidityMatrix_eq_of_areConicEquivalent {V : Type*} [Fintype V] {d : ℕ}
    (hd : 2 ≤ d) {Γ Γ' : Digraph V} (hΓ : Γ.IsLoopless) (hΓ' : Γ'.IsLoopless)
    (hEq : AreConicEquivalent Γ Γ') {p : V → EuclideanSpace ℝ (Fin d) × ℝ}
    (hp : IsGenericConicConfig p) :
    (conicRigidityMatrix Γ p).rank = (conicRigidityMatrix Γ' p).rank := by
  classical
  obtain ⟨h_incl, h_strict⟩ := areConicEquivalent_iff_inclusive_and_strict.mp hEq
  let _ : DecidableRel Γ.Adj := Classical.decRel _
  let _ : DecidableRel Γ'.Adj := Classical.decRel _
  let _ : DecidableRel Γ.toSimpleGraphInclusive.Adj := Classical.decRel _
  let E : Finset (Sym2 V) := Γ.toSimpleGraphInclusive.edgeFinset
  have hE : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦
    Γ.toSimpleGraphInclusive.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
  have hmemE_Γ : ∀ a : {e : V × V // Γ.Adj e.1 e.2}, s(a.1.1, a.1.2) ∈ E := fun a ↦
    SimpleGraph.mem_edgeFinset.mpr
      (Γ.toSimpleGraphInclusive.mem_edgeSet.mpr ⟨hΓ.ne_of_adj a.2, .inl a.2⟩)
  have hmemE_Γ' : ∀ a : {e : V × V // Γ'.Adj e.1 e.2}, s(a.1.1, a.1.2) ∈ E := fun a ↦
    SimpleGraph.mem_edgeFinset.mpr <| by
      rw [h_incl]; exact Γ'.toSimpleGraphInclusive.mem_edgeSet.mpr ⟨hΓ'.ne_of_adj a.2, .inl a.2⟩
  have hrev_Γ' : ∀ {u w : V}, Γ.Adj u w → ¬ Γ'.Adj u w → Γ'.Adj w u := fun {u w} huw hn ↦ by
    have hin : Γ'.toSimpleGraphInclusive.Adj u w := by
      rw [← h_incl]; exact ⟨hΓ.ne_of_adj huw, .inl huw⟩
    exact hin.2.resolve_left hn
  have hrev_Γ : ∀ {u w : V}, Γ'.Adj u w → ¬ Γ.Adj u w → Γ.Adj w u := fun {u w} huw' hn ↦ by
    have hin : Γ.toSimpleGraphInclusive.Adj u w := by
      rw [h_incl]; exact ⟨hΓ'.ne_of_adj huw', .inl huw'⟩
    exact hin.2.resolve_left hn
  let arcEquiv : {e : V × V // Γ.Adj e.1 e.2} ≃ {e : V × V // Γ'.Adj e.1 e.2} :=
    { toFun := fun a ↦ if h : Γ'.Adj a.1.1 a.1.2 then ⟨a.1, h⟩ else ⟨a.1.swap, hrev_Γ' a.2 h⟩
      invFun := fun b ↦ if h : Γ.Adj b.1.1 b.1.2 then ⟨b.1, h⟩ else ⟨b.1.swap, hrev_Γ b.2 h⟩
      left_inv := fun ⟨⟨u, w⟩, huw⟩ ↦ by
        dsimp; split_ifs with h1 h2
        · rfl
        · have hst : Γ.toSimpleGraphStrict.Adj u w := ⟨hΓ.ne_of_adj huw, huw, h2⟩
          rw [h_strict] at hst; exact (h1 hst.2.1).elim
        · rfl
      right_inv := fun ⟨⟨u, w⟩, huw'⟩ ↦ by
        dsimp; split_ifs with h1 h2
        · rfl
        · have hst : Γ'.toSimpleGraphStrict.Adj u w := ⟨hΓ'.ne_of_adj huw', huw', h2⟩
          rw [← h_strict] at hst; exact (h1 hst.2.1).elim
        · rfl }
  have harc_pos : ∀ {u w : V} (huw : Γ.Adj u w), Γ'.Adj u w →
      (arcEquiv ⟨(u, w), huw⟩).1 = (u, w) := fun _ h' ↦ by simp [arcEquiv, h']
  have harc_neg : ∀ {u w : V} (huw : Γ.Adj u w), ¬ Γ'.Adj u w →
      (arcEquiv ⟨(u, w), huw⟩).1 = (w, u) := fun _ h' ↦ by simp [arcEquiv, h']
  let isFlipped : Sym2 V → Prop :=
    Sym2.lift ⟨fun u w ↦ (Γ.Adj u w ∧ ¬ Γ'.Adj u w) ∨ (Γ.Adj w u ∧ ¬ Γ'.Adj w u),
      fun _ _ ↦ propext or_comm⟩
  let S_flip : Finset (Sym2 V) := E.filter isFlipped
  let τ := conicSignFlipAlgEquiv hd hE S_flip
  let symM : ∀ (D : Digraph V) (hmem : ∀ a : {e : V × V // D.Adj e.1 e.2}, s(a.1.1, a.1.2) ∈ E),
      Matrix {e : V × V // D.Adj e.1 e.2} ((V × Fin d) ⊕ V) (conicFuncSpace d E) :=
    fun D hmem ↦ Matrix.of fun a ↦ Sum.elim
      (fun zi ↦
        (if zi.1 = a.1.1 then coordFunc d E a.1.1 zi.2 - coordFunc d E a.1.2 zi.2 else 0) +
        (if zi.1 = a.1.2 then coordFunc d E a.1.2 zi.2 - coordFunc d E a.1.1 zi.2 else 0))
      (fun z ↦ distFuncElem d (hmem a) *
        ((if z = a.1.2 then 1 else 0) - (if z = a.1.1 then 1 else 0)))
  let xp : GenSpatialConfig V d := ⟨spatialPos p, isGenericConicConfig_iff.mp hp⟩
  have hev_symM : ∀ (D : Digraph V) (hmem),
      (symM D hmem).map (evalConicFuncSpace xp) = conicRigidityMatrix D p := by
    intro D hmem; refine Matrix.ext fun a col ↦ ?_; rcases col with zi | z
    · simp only [Matrix.map_apply, symM, Matrix.of_apply, Sum.elim_inl,
        conicRigidityMatrix_apply_inl, conicEuclideanBlock_apply]
      rw [RingHom.map_add]
      congr 1 <;> split_ifs <;>
        simp only [RingHom.map_sub, RingHom.map_zero, evalConicFuncSpace_coordFunc, xp,
          spatialPos_apply]
    · simp only [Matrix.map_apply, symM, Matrix.of_apply, Sum.elim_inr,
        conicRigidityMatrix_apply_inr, conicBiasBlock_apply]
      rw [RingHom.map_mul, RingHom.map_sub, evalConicFuncSpace_distFuncElem]
      congr 1
      · simp [xp, distFunc_mk, spatialPos_apply]
      · congr 1 <;> split_ifs <;> simp
  have hτ_symM : (symM Γ hmemE_Γ).map (fun f ↦ τ f) =
      (symM Γ' hmemE_Γ').submatrix arcEquiv id := by
    refine Matrix.ext fun ⟨⟨u, w⟩, huw⟩ col ↦ ?_; rcases col with zi | z
    · simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, symM, Matrix.of_apply,
        Sum.elim_inl]
      rw [map_add τ]
      have hcoord : ∀ v i, τ (coordFunc d E v i) = coordFunc d E v i := fun v i ↦ by
        rw [coordFunc_def]; exact τ.commutes (coordRat V d v i)
      by_cases h' : Γ'.Adj u w
      · rw [harc_pos huw h']; congr 1 <;> split_ifs <;> simp [map_sub τ, hcoord]
      · rw [harc_neg huw h', add_comm]; congr 1 <;> split_ifs <;> simp [map_sub τ, hcoord]
    · simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, symM, Matrix.of_apply,
        Sum.elim_inr]
      rw [map_mul τ, conicSignFlipAlgEquiv_distFuncElem]
      have hscalar : τ ((if z = w then (1 : conicFuncSpace d E) else 0) -
          (if z = u then 1 else 0)) = (if z = w then 1 else 0) - (if z = u then 1 else 0) := by
        rw [map_sub τ]; congr 1 <;> split_ifs <;> simp
      rw [hscalar]; by_cases h' : Γ'.Adj u w
      · have hnflip : s(u, w) ∉ S_flip := by
          simp only [S_flip, Finset.mem_filter, hmemE_Γ ⟨(u, w), huw⟩, true_and, isFlipped,
            Sym2.lift_mk, not_or, not_and, not_not]
          refine ⟨fun _ ↦ h', fun hwu ↦ ?_⟩
          have hst : Γ.toSimpleGraphStrict.Adj u w := ⟨hΓ.ne_of_adj huw, huw, hwu⟩
          rw [h_strict] at hst; exact hst.2.2
        have harc := harc_pos huw h'
        have hpair : s((arcEquiv ⟨(u, w), huw⟩).1.1, (arcEquiv ⟨(u, w), huw⟩).1.2) = s(u, w) := by
          simp [harc]
        have hd_eq : distFuncElem d (hmemE_Γ ⟨(u, w), huw⟩) =
            distFuncElem d (hmemE_Γ' (arcEquiv ⟨(u, w), huw⟩)) := by
          apply Subtype.ext; rw [coe_distFuncElem, coe_distFuncElem, hpair]
        simp only [hnflip, ↓reduceIte, hd_eq, harc]
      · have hflip : s(u, w) ∈ S_flip := by
          simp only [S_flip, Finset.mem_filter, hmemE_Γ ⟨(u, w), huw⟩, true_and, isFlipped,
            Sym2.lift_mk]; exact .inl ⟨huw, h'⟩
        have harc := harc_neg huw h'
        have hpair : s((arcEquiv ⟨(u, w), huw⟩).1.1, (arcEquiv ⟨(u, w), huw⟩).1.2) = s(u, w) := by
          simp [harc, Sym2.eq_swap]
        have hd_eq : distFuncElem d (hmemE_Γ ⟨(u, w), huw⟩) =
            distFuncElem d (hmemE_Γ' (arcEquiv ⟨(u, w), huw⟩)) := by
          apply Subtype.ext; rw [coe_distFuncElem, coe_distFuncElem, hpair]
        simp only [hflip, ↓reduceIte, hd_eq, harc]; ring
  let _ : Fintype {e : V × V // Γ.Adj e.1 e.2} := Subtype.fintype _
  let _ : Fintype {e : V × V // Γ'.Adj e.1 e.2} := Subtype.fintype _
  have hminor_iff : ∀ {k : ℕ} (r : Fin k ↪ {e : V × V // Γ.Adj e.1 e.2})
      (c : Fin k ↪ (V × Fin d) ⊕ V),
      ((conicRigidityMatrix Γ p).submatrix r c).det ≠ 0 ↔
        ((conicRigidityMatrix Γ' p).submatrix (r.trans arcEquiv.toEmbedding) c).det ≠ 0 := by
    intro k r c; rw [← hev_symM Γ hmemE_Γ, ← hev_symM Γ' hmemE_Γ']
    change (((symM Γ hmemE_Γ).submatrix r c).map (evalConicFuncSpace xp)).det ≠ 0 ↔
      (((symM Γ' hmemE_Γ').submatrix (r.trans arcEquiv.toEmbedding) c).map
        (evalConicFuncSpace xp)).det ≠ 0
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det,
      map_ne_zero_iff _ (evalConicFuncSpace_injective hd hE xp),
      map_ne_zero_iff _ (evalConicFuncSpace_injective hd hE xp)]
    have hdet_τ : τ (((symM Γ hmemE_Γ).submatrix r c).det) =
        ((symM Γ' hmemE_Γ').submatrix (r.trans arcEquiv.toEmbedding) c).det := by
      change τ.toRingEquiv.toRingHom (((symM Γ hmemE_Γ).submatrix r c).det) = _
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      change (((symM Γ hmemE_Γ).map (fun f ↦ τ f)).submatrix r c).det = _
      rw [hτ_symM, Matrix.submatrix_submatrix]; rfl
    rw [← hdet_τ]
    exact ⟨fun h h0 ↦ h (τ.injective (h0.trans (map_zero τ).symm)),
      fun h h0 ↦ h (by rw [h0, map_zero τ])⟩
  refine eq_of_forall_le_iff fun k ↦ ?_
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero,
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨fun ⟨r, c, hrc⟩ ↦ ⟨r.trans arcEquiv.toEmbedding, c, (hminor_iff r c).mp hrc⟩,
    fun ⟨r', c, hrc'⟩ ↦ ⟨r'.trans arcEquiv.symm.toEmbedding, c, ?_⟩⟩
  have hrr' : (r'.trans arcEquiv.symm.toEmbedding).trans arcEquiv.toEmbedding = r' :=
    Function.Embedding.ext fun i ↦ arcEquiv.apply_symm_apply (r' i)
  exact (hminor_iff _ c).mpr (hrr'.symm ▸ hrc')

/-- Theorem 4.1, rank invariance (`\label{the: Multidimensional case rigidity}`, L510–517): for
$d \ge 2$, any two generic conic frameworks $(\Gamma, p)$ and $(\Gamma', p')$ sharing the same
underlying conic graph satisfy $\mathrm{rank}\,M(\Gamma, p) = \mathrm{rank}\,M(\Gamma', p')$. -/
theorem rank_conicRigidityMatrix_eq_of_toConicGraph_eq {V : Type*} [Fintype V] {d : ℕ}
    (hd : 2 ≤ d) {Γ Γ' : Digraph V} (hΓ : Γ.IsLoopless) (hΓ' : Γ'.IsLoopless)
    (hEq : toConicGraph Γ = toConicGraph Γ') {p p' : V → EuclideanSpace ℝ (Fin d) × ℝ}
    (hp : IsGenericConicConfig p) (hp' : IsGenericConicConfig p') :
    (conicRigidityMatrix Γ p).rank = (conicRigidityMatrix Γ' p').rank :=
  (rank_conicRigidityMatrix_eq_of_isGenericConicConfig hd Γ hp hp').trans
    (rank_conicRigidityMatrix_eq_of_areConicEquivalent hd hΓ hΓ'
      (areConicEquivalent_iff.mpr hEq) hp')

/-- Theorem 4.1 (`\label{the: Multidimensional case rigidity}`, L375–377): for $d \ge 2$ and any
conic graph $C$, either every generic $d$-dimensional conic framework with conic graph $C$ is
infinitesimally rigid (`C.IsRigidIn d`), or none of them is. -/
theorem multidimensional_conic_rigidity_dichotomy {V : Type*} [Fintype V] {d : ℕ} (hd : 2 ≤ d)
    (C : ConicGraph V) :
    C.IsRigidIn d ∨
      ∀ (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ),
        Γ.IsLoopless → toConicGraph Γ = C → IsGenericConicConfig p →
          ¬ IsConicInfinitesimallyRigid Γ p := by
  by_cases h : C.IsRigidIn d
  · exact .inl h
  · right; rw [ConicGraph.isRigidIn_def] at h; simp only [not_forall] at h
    obtain ⟨Γ₀, p₀, hloop₀, hC₀, hp₀, hnrig₀⟩ := h
    intro Γ p hloop hC hp hrig; apply hnrig₀
    rw [isConicInfinitesimallyRigid_iff] at hrig ⊢
    rw [← rank_conicRigidityMatrix_eq_of_toConicGraph_eq hd hloop hloop₀ (hC.trans hC₀.symm) hp hp₀]
    exact hrig

/-- Existential witness characterization of `ConicGraph.IsRigidIn` for $d \ge 2$. -/
theorem ConicGraph.isRigidIn_iff_exists {V : Type*} [Fintype V] {d : ℕ} (hd : 2 ≤ d)
    (C : ConicGraph V) :
    C.IsRigidIn d ↔
      ∃ (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ),
        Γ.IsLoopless ∧ toConicGraph Γ = C ∧ IsGenericConicConfig p ∧
          IsConicInfinitesimallyRigid Γ p := by
  refine ⟨fun h ↦ ?_, fun ⟨Γ, p, hloop, hC, hp, hrig⟩ ↦ ?_⟩
  · rw [ConicGraph.isRigidIn_def] at h
    obtain ⟨Γ, hloop, hC⟩ := exists_isLoopless_toConicGraph_eq C
    obtain ⟨p, hp⟩ := exists_isGenericConicConfig V d
    exact ⟨Γ, p, hloop, hC, hp, h Γ p hloop hC hp⟩
  · rcases multidimensional_conic_rigidity_dichotomy hd C with h | hnone
    · exact h
    · exact (hnone Γ p hloop hC hp hrig).elim

/-- Existential witness characterization of `ConicGraph.IsIndependentIn` for $d \ge 2$ (L536). -/
theorem ConicGraph.isIndependentIn_iff_exists {V : Type*} [Fintype V] {d : ℕ} (hd : 2 ≤ d)
    (C : ConicGraph V) :
    C.IsIndependentIn d ↔
      ∃ (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ),
        Γ.IsLoopless ∧ toConicGraph Γ = C ∧ IsGenericConicConfig p ∧
          LinearIndependent ℝ (conicRigidityMatrix Γ p).row := by
  rw [ConicGraph.isIndependentIn_def]
  refine ⟨fun h ↦ ?_, fun ⟨Γ₀, p₀, hloop₀, hC₀, hp₀, hli₀⟩ Γ p hloop hC hp ↦ ?_⟩
  · obtain ⟨Γ, hloop, hC⟩ := exists_isLoopless_toConicGraph_eq C
    obtain ⟨p, hp⟩ := exists_isGenericConicConfig V d
    exact ⟨Γ, p, hloop, hC, hp, h Γ p hloop hC hp⟩
  · rw [linearIndependent_row_iff_rank_eq_natCard, natCard_arcs_eq_edgeCount_toConicGraph hloop,
      hC, rank_conicRigidityMatrix_eq_of_toConicGraph_eq hd hloop hloop₀ (hC.trans hC₀.symm) hp hp₀,
      ← hC₀, ← natCard_arcs_eq_edgeCount_toConicGraph hloop₀]
    exact (linearIndependent_row_iff_rank_eq_natCard _).mp hli₀

end GenericRankAndTheorem41

/-! ### Lemma 4.9 & Appendix A.2: Algebraic Invertibility of $D(H, p) + A(p)$ -/

section AlgebraicInvertibility

private lemma mem_span_conicNaturalBasis_of_coe_mem {V : Type*} [Finite V] {d : ℕ} (hd : 2 ≤ d)
    {E T : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (hTE : T ⊆ E) {f : conicFuncSpace d E}
    (hf : f.1 ∈ conicFuncSpace d T) (P : E.powerset → Prop)
    (hP : ∀ F : E.powerset, F.1 ⊆ T → P F) :
    f ∈ Submodule.span (CoordRatField V d)
      ((conicNaturalBasis hd hE) '' {F : E.powerset | P F}) := by
  let fT : conicFuncSpace d T := ⟨f.1, hf⟩
  have hf_eq : conicFuncSpaceInclusion hTE fT = f :=
    Subtype.ext (coe_conicFuncSpaceInclusion_apply hTE fT)
  rw [← hf_eq]
  have hfT_span : fT ∈ Submodule.span (CoordRatField V d) (Set.range (conicBasisVec d T)) := by
    rw [span_conicBasisVec_eq_top]; trivial
  refine Submodule.span_induction (fun a ha ↦ ?_) (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
    (fun c _ _ hu ↦ by rw [AlgHom.map_smul_of_tower]; exact Submodule.smul_mem _ c hu) hfT_span
  obtain ⟨F, rfl⟩ := ha
  let F' : E.powerset := ⟨F.1, Finset.mem_powerset.mpr ((Finset.mem_powerset.mp F.2).trans hTE)⟩
  have hinc : conicFuncSpaceInclusion hTE (conicBasisVec d T F) = conicNaturalBasis hd hE F' := by
    rw [conicNaturalBasis_apply]; ext x
    rw [coe_conicFuncSpaceInclusion_apply, conicBasisVec_coe, conicBasisVec_coe]
  rw [hinc]; exact Submodule.subset_span ⟨F', hP F' (Finset.mem_powerset.mp F.2), rfl⟩

private lemma prod_sub_basis_mem_span_not_subset {V : Type*} [Finite V] [DecidableEq V] {d : ℕ}
    (hd : 2 ≤ d) {E E_G : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (hGE : E_G ⊆ E)
    {S : Finset (Sym2 V)} (hSE : S ⊆ E) (hdisj : Disjoint S E_G)
    (g : Sym2 V → conicFuncSpace d E)
    (hg : ∀ s (hs : s ∈ S), (g s - distFuncElem d (hSE hs)).1 ∈ conicFuncSpace d E_G) :
    (∏ s ∈ S, g s) - conicNaturalBasis hd hE ⟨S, Finset.mem_powerset.mpr hSE⟩ ∈
      Submodule.span (CoordRatField V d)
        ((conicNaturalBasis hd hE) '' {F : E.powerset | F.1 ⊆ E_G ∪ S ∧ ¬ S ⊆ F.1}) := by
  induction S using Finset.induction_on with
  | empty =>
    have h1 : conicNaturalBasis hd hE ⟨∅, Finset.empty_mem_powerset E⟩ = 1 := by
      simp
    simp [h1]
  | @insert s₀ S₀ hs₀ ih =>
    have hs₀E : s₀ ∈ E := hSE (Finset.mem_insert_self s₀ S₀)
    have hS₀E : S₀ ⊆ E := (Finset.subset_insert s₀ S₀).trans hSE
    have hdisj₀ : Disjoint S₀ E_G := hdisj.mono_left (Finset.subset_insert s₀ S₀)
    have hs₀_notG : s₀ ∉ E_G := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self s₀ S₀)
    let b := conicNaturalBasis hd hE
    let W := Submodule.span (CoordRatField V d)
      (b '' {F : E.powerset | F.1 ⊆ E_G ∪ insert s₀ S₀ ∧ ¬ insert s₀ S₀ ⊆ F.1})
    let r₀ := g s₀ - distFuncElem d hs₀E
    let w₀ := (∏ s ∈ S₀, g s) - b ⟨S₀, Finset.mem_powerset.mpr hS₀E⟩
    have hw₀ : w₀ ∈ Submodule.span (CoordRatField V d)
        (b '' {F : E.powerset | F.1 ⊆ E_G ∪ S₀ ∧ ¬ S₀ ⊆ F.1}) :=
      ih hS₀E hdisj₀ fun s hs ↦ hg s (Finset.mem_insert_of_mem hs)
    have hprod_split : (∏ s ∈ insert s₀ S₀, g s) -
        b ⟨insert s₀ S₀, Finset.mem_powerset.mpr hSE⟩ =
        distFuncElem d hs₀E * w₀ + r₀ * (∏ s ∈ S₀, g s) := by
      have hb_ins : distFuncElem d hs₀E * b ⟨S₀, Finset.mem_powerset.mpr hS₀E⟩ =
          b ⟨insert s₀ S₀, Finset.mem_powerset.mpr hSE⟩ := by
        simp only [b, conicNaturalBasis_apply]; exact distFuncElem_mul_conicBasisVec d hs₀E hs₀
      rw [Finset.prod_insert hs₀, ← hb_ins]; dsimp [r₀, w₀]; ring
    rw [hprod_split]; refine W.add_mem ?_ ?_
    · refine Submodule.span_induction (fun a ha ↦ ?_) (by simp)
        (fun _ _ _ _ hu hv ↦ by rw [mul_add]; exact W.add_mem hu hv)
        (fun c _ _ hu ↦ by rw [mul_smul_comm]; exact W.smul_mem c hu) hw₀
      obtain ⟨F, ⟨hF_sub, hF_not⟩, rfl⟩ := ha
      have hs₀_notF : s₀ ∉ F.1 := fun h ↦ (Finset.mem_union.mp (hF_sub h)).elim hs₀_notG hs₀
      have hmul_b : distFuncElem d hs₀E * b F =
          b ⟨insert s₀ F.1, Finset.mem_powerset.mpr
            (Finset.insert_subset hs₀E (Finset.mem_powerset.mp F.2))⟩ := by
        simp only [b, conicNaturalBasis_apply]; exact distFuncElem_mul_conicBasisVec d hs₀E hs₀_notF
      rw [hmul_b]
      refine Submodule.subset_span ⟨_, ⟨fun x hx ↦ ?_, fun hins ↦ hF_not fun x hxS₀ ↦ ?_⟩, rfl⟩
      · rcases Finset.mem_insert.mp hx with hx_eq | hxF
        · exact Finset.mem_union_right _ (hx_eq ▸ Finset.mem_insert_self s₀ S₀)
        · exact Finset.union_subset_union_right (Finset.subset_insert s₀ S₀) (hF_sub hxF)
      · exact (Finset.mem_insert.mp (hins (Finset.mem_insert_of_mem hxS₀))).resolve_left
          (fun h ↦ hs₀ (h ▸ hxS₀))
    · have hGS₀_sub : E_G ∪ S₀ ⊆ E := Finset.union_subset hGE hS₀E
      have hr₀_mem : r₀.1 ∈ conicFuncSpace d (E_G ∪ S₀) :=
        conicFuncSpace_mono Finset.subset_union_left (hg s₀ (Finset.mem_insert_self s₀ S₀))
      have hprod_mem : (∏ s ∈ S₀, g s).1 ∈ conicFuncSpace d (E_G ∪ S₀) := by
        change (conicFuncSpace d E).val (∏ s ∈ S₀, g s) ∈ _; rw [map_prod]
        refine prod_mem fun s hs ↦ ?_
        have hgs : (conicFuncSpace d E).val (g s) =
            distFunc d s + (g s - distFuncElem d (hS₀E hs)).1 := by
          change (g s).1 = _; rw [Subalgebra.coe_sub, coe_distFuncElem]; ring
        rw [hgs]
        exact Subalgebra.add_mem _ (distFunc_mem_conicFuncSpace (Finset.mem_union_right E_G hs))
          (conicFuncSpace_mono Finset.subset_union_left (hg s (Finset.mem_insert_of_mem hs)))
      refine mem_span_conicNaturalBasis_of_coe_mem hd hE hGS₀_sub
        (Subalgebra.mul_mem _ hr₀_mem hprod_mem) _ fun F hF ↦
        ⟨hF.trans (Finset.union_subset_union_right (Finset.subset_insert s₀ S₀)), fun hins ↦ ?_⟩
      exact (Finset.mem_union.mp (hF (hins (Finset.mem_insert_self s₀ S₀)))).elim hs₀_notG hs₀

/-- Symbolic Lemma 4.9 (`\label{lem: Inversibility algebric}`, Appendix A.2 L928–941): if
$E_H \cap E_G = \emptyset$ are loopless edge sets and $A$ is an $E_H \times E_H$ matrix over
$\mathbb{L}(E_G)$, then $\det(D(H) + A) \neq 0$ in $\mathbb{L}(E_G \cup E_H)$. -/
theorem det_diag_distElem_add_ne_zero_of_disjoint {V : Type*} [Finite V] [DecidableEq V] {d : ℕ}
    (hd : 2 ≤ d) {E_H E_G : Finset (Sym2 V)} (hH : ∀ e ∈ E_H, ¬ e.IsDiag)
    (hG : ∀ e ∈ E_G, ¬ e.IsDiag) (hdisj : Disjoint E_H E_G)
    (A : Matrix E_H E_H (conicFuncSpace d E_G)) :
    (Matrix.diagonal (fun e : E_H ↦ distFuncElem d (Finset.mem_union_right E_G e.2)) +
      A.map (conicFuncSpaceInclusion (E₂ := E_G ∪ E_H) Finset.subset_union_left)).det ≠ 0 := by
  let E := E_G ∪ E_H
  have hE : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦ (Finset.mem_union.mp he).elim (hG e) (hH e)
  let b := conicNaturalBasis hd hE
  let idxH : E.powerset := ⟨E_H, Finset.mem_powerset.mpr Finset.subset_union_right⟩
  let coordH := b.coord idxH
  have hcoord_self : coordH (b idxH) = 1 := by
    rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same]
  have hcoord_ne : ∀ {F : E.powerset}, F ≠ idxH → coordH (b F) = 0 := fun {F} hne ↦ by
    rw [Module.Basis.coord_apply, b.repr_self]; simp [hne]
  let B : Matrix E_H E_H (conicFuncSpace d E) :=
    Matrix.diagonal (fun e : E_H ↦ distFuncElem d (Finset.mem_union_right E_G e.2)) +
      A.map (conicFuncSpaceInclusion Finset.subset_union_left)
  suffices coordH B.det = 1 from fun h0 ↦
    zero_ne_one ((map_zero coordH).symm.trans ((congrArg coordH h0).symm.trans this))
  rw [Matrix.det_apply, map_sum, Finset.sum_eq_single (1 : Equiv.Perm E_H)]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    let g : Sym2 V → conicFuncSpace d E := fun s ↦
      if hs : s ∈ E_H then B ⟨s, hs⟩ ⟨s, hs⟩ else 0
    have hprod_eq : (∏ e : E_H, B e e) = ∏ s ∈ E_H, g s := by
      rw [← Finset.prod_attach E_H]; exact Finset.prod_congr rfl fun ⟨s, hs⟩ _ ↦ by simp [g, hs]
    have hg : ∀ s (hs : s ∈ E_H),
        (g s - distFuncElem d (Finset.mem_union_right E_G hs)).1 ∈ conicFuncSpace d E_G := by
      intro s hs
      simp only [g, hs, ↓reduceDIte, B, Matrix.add_apply, Matrix.diagonal_apply_eq,
        Matrix.map_apply, add_sub_cancel_left, coe_conicFuncSpaceInclusion_apply]
      exact (A ⟨s, hs⟩ ⟨s, hs⟩).2
    have hmem := prod_sub_basis_mem_span_not_subset hd hE Finset.subset_union_left
      Finset.subset_union_right hdisj g hg
    have hcoord_diff : coordH ((∏ s ∈ E_H, g s) - b idxH) = 0 := by
      refine Submodule.span_induction (fun a ha ↦ ?_) (map_zero _)
        (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
        (fun c _ _ hu ↦ by rw [map_smul, hu, smul_zero]) hmem
      obtain ⟨F, ⟨_, hnot⟩, rfl⟩ := ha
      exact hcoord_ne fun h ↦ hnot (h ▸ Finset.Subset.refl E_H)
    rw [← hprod_eq, map_sub, hcoord_self, sub_eq_zero] at hcoord_diff; exact hcoord_diff
  · intro σ _ hσ
    have hex : ∃ e₀ : E_H, σ e₀ ≠ e₀ := by
      by_contra hall; simp only [not_exists, not_not] at hall; exact hσ (Equiv.ext hall)
    obtain ⟨e₀, he₀_ne⟩ := hex
    have hsub_erase : E_G ⊆ E.erase e₀.1 := fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ Finset.disjoint_left.mp hdisj (h ▸ e₀.2) hx, Finset.mem_union_left E_H hx⟩
    have hprod_erase : (∏ e : E_H, B (σ e) e).1 ∈ conicFuncSpace d (E.erase e₀.1) := by
      change (conicFuncSpace d E).val (∏ e : E_H, B (σ e) e) ∈ _; rw [map_prod]
      refine prod_mem fun e _ ↦ ?_
      have hA_mem : (A (σ e) e).1 ∈ conicFuncSpace d (E.erase e₀.1) :=
        conicFuncSpace_mono hsub_erase (A (σ e) e).2
      have hA_inc : (conicFuncSpaceInclusion (E₂ := E) Finset.subset_union_left
          (A (σ e) e)).1 ∈ conicFuncSpace d (E.erase e₀.1) := by
        rw [coe_conicFuncSpaceInclusion_apply]; exact hA_mem
      by_cases hσe : σ e = e
      · have he_ne : e ≠ e₀ := fun h ↦ he₀_ne (h ▸ hσe)
        have he_mem : e.1 ∈ E.erase e₀.1 := Finset.mem_erase.mpr
          ⟨fun h ↦ he_ne (Subtype.ext h), Finset.mem_union_right E_G e.2⟩
        rw [hσe]
        have hB : B e e = distFuncElem d (Finset.mem_union_right E_G e.2) +
            conicFuncSpaceInclusion Finset.subset_union_left (A e e) := by simp [B]
        have hA_ee : (conicFuncSpaceInclusion (E₂ := E) Finset.subset_union_left (A e e)).1 ∈
            conicFuncSpace d (E.erase e₀.1) := by
          rw [coe_conicFuncSpaceInclusion_apply]
          exact conicFuncSpace_mono hsub_erase (A e e).2
        have hd_mem : (distFuncElem d (Finset.mem_union_right E_G e.2)).1 ∈
            conicFuncSpace d (E.erase e₀.1) := by
          rw [coe_distFuncElem]; exact distFunc_mem_conicFuncSpace he_mem
        have hsum_coe : (B e e).1 = (distFuncElem d (Finset.mem_union_right E_G e.2)).1 +
            (conicFuncSpaceInclusion (E₂ := E) Finset.subset_union_left (A e e)).1 := by
          rw [hB, coe_conicFuncSpace_add]
        change (B e e).1 ∈ _
        rw [hsum_coe]
        exact Subalgebra.add_mem _ hd_mem hA_ee
      · have hB : B (σ e) e = conicFuncSpaceInclusion Finset.subset_union_left (A (σ e) e) := by
          simp [B, Matrix.diagonal_apply_ne _ hσe]
        rw [hB]; exact hA_inc
    have hspan_erase := mem_span_conicNaturalBasis_of_coe_mem hd hE (Finset.erase_subset e₀.1 E)
      hprod_erase (fun F ↦ F ≠ idxH) fun F hF hEq ↦
        (Finset.mem_erase.mp (hF ((congrArg Subtype.val hEq).symm ▸ e₀.2))).1 rfl
    have hcoord0 : coordH (∏ e : E_H, B (σ e) e) = 0 := by
      refine Submodule.span_induction (fun a ha ↦ ?_) (map_zero _)
        (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
        (fun c _ _ hu ↦ by rw [map_smul, hu, smul_zero]) hspan_erase
      obtain ⟨F, hne, rfl⟩ := ha; exact hcoord_ne hne
    change coordH (((Equiv.Perm.sign σ : ℤ) • (∏ e : E_H, B (σ e) e))) = 0
    rw [map_zsmul, hcoord0]; exact zsmul_zero (Equiv.Perm.sign σ : ℤ)
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Lemma 4.9, determinant form (`\label{lem: Inversibility algebric}`, L548–552): for $d \ge 2$,
disjoint loopless edge sets $E_H, E_G$, any matrix $A$ over $\mathbb{L}(E_G)$, and any generic conic
configuration $p$, $\det(D(H, p) + A(p)) \neq 0$. -/
theorem det_diag_dist_add_ne_zero_of_disjoint {V : Type*} [Finite V] [DecidableEq V] {d : ℕ}
    (hd : 2 ≤ d) {E_H E_G : Finset (Sym2 V)} (hH : ∀ e ∈ E_H, ¬ e.IsDiag)
    (hG : ∀ e ∈ E_G, ¬ e.IsDiag) (hdisj : Disjoint E_H E_G)
    (A : Matrix E_H E_H (conicFuncSpace d E_G))
    {p : V → EuclideanSpace ℝ (Fin d) × ℝ} (hp : IsGenericConicConfig p) :
    (Matrix.diagonal (fun e : E_H ↦
        distFunc d e.1 ⟨spatialPos p, isGenericConicConfig_iff.mp hp⟩) +
      A.map (fun f ↦ f.1 ⟨spatialPos p, isGenericConicConfig_iff.mp hp⟩)).det ≠ 0 := by
  have hE : ∀ e ∈ E_G ∪ E_H, ¬ e.IsDiag := fun e he ↦ (Finset.mem_union.mp he).elim (hG e) (hH e)
  let xp : GenSpatialConfig V d := ⟨spatialPos p, isGenericConicConfig_iff.mp hp⟩
  let Bsym : Matrix E_H E_H (conicFuncSpace d (E_G ∪ E_H)) :=
    Matrix.diagonal (fun e : E_H ↦ distFuncElem d (Finset.mem_union_right E_G e.2)) +
      A.map (conicFuncSpaceInclusion Finset.subset_union_left)
  have hmap : Bsym.map (evalConicFuncSpace xp) =
      Matrix.diagonal (fun e : E_H ↦ distFunc d e.1 xp) + A.map (fun f ↦ f.1 xp) := by
    refine Matrix.ext fun e₁ e₂ ↦ ?_
    simp only [Bsym, Matrix.map_apply, Matrix.add_apply, evalConicFuncSpace_apply,
      coe_conicFuncSpace_add, Pi.add_apply, coe_conicFuncSpaceInclusion_apply]
    congr 1; by_cases h : e₁ = e₂
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [← hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero_iff _ (evalConicFuncSpace_injective hd hE xp)).mpr
    (det_diag_distElem_add_ne_zero_of_disjoint hd hH hG hdisj A)

/-- Lemma 4.9 (`\label{lem: Inversibility algebric}`, L548–552 & Appendix A.2 L927–941): for
$d \ge 2$, disjoint loopless edge sets $E_H, E_G$, any matrix $A$ with entries in $\mathbb{L}(E_G)$,
and any generic conic configuration $p$, the real matrix $D(H, p) + A(p)$ is invertible. -/
theorem isUnit_diag_dist_add_of_disjoint {V : Type*} [Finite V] [DecidableEq V] {d : ℕ}
    (hd : 2 ≤ d) {E_H E_G : Finset (Sym2 V)} (hH : ∀ e ∈ E_H, ¬ e.IsDiag)
    (hG : ∀ e ∈ E_G, ¬ e.IsDiag) (hdisj : Disjoint E_H E_G)
    (A : Matrix E_H E_H (conicFuncSpace d E_G))
    {p : V → EuclideanSpace ℝ (Fin d) × ℝ} (hp : IsGenericConicConfig p) :
    IsUnit (Matrix.diagonal (fun e : E_H ↦
        distFunc d e.1 ⟨spatialPos p, isGenericConicConfig_iff.mp hp⟩) +
      A.map (fun f ↦ f.1 ⟨spatialPos p, isGenericConicConfig_iff.mp hp⟩)) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_diag_dist_add_ne_zero_of_disjoint hd hH hG hdisj A hp))

end AlgebraicInvertibility

end Papers.arxiv_2207_03310
