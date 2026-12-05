module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Harrathi, S. Mabrouk, O. Ncib, S.
   Silvestrov, "Dendrification of Hom-Malcev algebras", arXiv:2205.11002,
   https://arxiv.org/abs/2205.11002. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11002.MDendriformOOp
public import Papers.arxiv_2205_11002.HomPreAltOOp

/-!
# Connecting Hom-Alternative Quadri-Algebras and Hom-M-Dendriform Algebras

Formalization of the bridges from Hom-pre-alternative representations, $\mathcal{O}$-operators,
Rota-Baxter operators, and Hom-alternative quadri-algebras to Hom-pre-Malcev representations,
Hom-M-dendriform algebras, and all five commutative squares of Diagram `(5.14)` from Section 5
(Theorem 5.1, Corollary 5.3, and `\label{diagramhommalcev}`) of Harrathi, Mabrouk, Ncib, and
Silvestrov, *Dendrification of Hom-Malcev algebras* (`arXiv:2205.11002v1`), together with a
non-associative, non-Lie split-octonion witness on `TauCeti.Octonion ℚ` and matrix counterexamples
for the shorthand arrow labels in Diagram `(5.14)`, under standard Lean axioms.

## Main declarations

- `HomPreAlternativeRep.toHomPreMalcevRep`,
  `HomPreAlternativeOOperator.toHomPreMalcevOOperator`,
  `HomPreAlternativeOOperator.toHomPreMalcevOOperator_toHomMDendriform_rt_apply`,
  `HomPreAlternativeOOperator.toHomPreMalcevOOperator_toHomMDendriform_lt_apply`,
  `HomPreAlternativeOOperator.toHomPreMalcevOOperator_toHomMDendriform_twist`,
  `homAlternativeRotaBaxter_oOperator_toHomMDendriform`: characteristic-free Theorem 5.1 and its
  Corollary 5.1 specialization.
- `HomPreAlternativeRotaBaxter.toHomPreMalcevRotaBaxter`,
  `HomPreAlternativeRotaBaxter.toHomPreMalcevRotaBaxter_toHomMDendriform_rt_apply`,
  `HomPreAlternativeRotaBaxter.toHomPreMalcevRotaBaxter_toHomMDendriform_lt_apply`,
  `HomPreAlternativeRotaBaxter.toHomPreMalcevRotaBaxter_toHomMDendriform_twist`,
  `homAlternativeRotaBaxter_rb_toHomMDendriform`: characteristic-free Corollary 5.3 and its
  Corollary 5.1 specialization.
- `HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra`,
  `HomAlternativeQuadriAlgebra.isMultiplicative_toHomMDendriformAlgebra`,
  `HomAlternativeQuadriHom.toHomMDendriformHom`,
  `HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra_horizontalPreMalcev_eq`,
  `HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra_verticalPreMalcev_eq`,
  `HomPreAlternativeAlgebra.toHomPreMalcevAlgebra_subAdjacent_eq`,
  `HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra_subAdjacent_eq`,
  `HomPreAlternativeRotaBaxter.toHomAlternativeQuadriAlgebra_toHomMDendriform_eq`,
  `HomAlternativeRotaBaxter.diagram_bottom_rb_comm`,
  `HomAlternativeRotaBaxter.commutingToQuadri_toHomMDendriform_eq`: direct Hom-M-dendriform
  construction on any Hom-alternative quadri-algebra, vertical compatibility, and all five
  commutative squares of Diagram `(5.14)`.
- `octonionBaseHomAlg`, `octonionSplitNull`, `octonionSplitNullRB`,
  `octonionDoubleSplitNull`, `octonionDoubleRB₁`, `octonionDoubleRB₂`,
  `octonionDoubleQuadri`, `octonionDoubleMDendriform`, `octonionDoubleWitness_nontrivial`:
  genuine non-associative, non-Lie split-octonion witness on `TauCeti.Octonion ℚ` inhabiting
  Proposition 5.6, Corollary 5.3, and Diagram `(5.14)`.
- `matSuccOnlyPreAlt`, `matSWOnlyQuadri`, `printedDiagramDotShorthand_not_commute`,
  `printedDiagramDendShorthand_not_commute`: $2 \times 2$ rational matrix counterexamples for the
  shorthand arrow labels in Diagram `(5.14)`.

## Source correspondence

- `main.tex` (`arXiv:2205.11002v1`, Section 5, lines 1377–1428):
  - Theorem 5.1 (lines 1377–1402) — `HomPreAlternativeRep.toHomPreMalcevRep`,
    `HomPreAlternativeOOperator.toHomPreMalcevOOperator`,
    `HomPreAlternativeOOperator.toHomPreMalcevOOperator_toHomMDendriform_rt_apply`,
    `HomPreAlternativeOOperator.toHomPreMalcevOOperator_toHomMDendriform_lt_apply`,
    `homAlternativeRotaBaxter_oOperator_toHomMDendriform`
  - Corollary 5.3 (lines 1403–1410) — `HomPreAlternativeRotaBaxter.toHomPreMalcevRotaBaxter`,
    `HomPreAlternativeRotaBaxter.toHomPreMalcevRotaBaxter_toHomMDendriform_rt_apply`,
    `HomPreAlternativeRotaBaxter.toHomPreMalcevRotaBaxter_toHomMDendriform_lt_apply`,
    `homAlternativeRotaBaxter_rb_toHomMDendriform`
  - Diagram `(5.14)` (`\label{diagramhommalcev}`, lines 1414–1428) —
    `HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra`,
    `HomAlternativeQuadriAlgebra.isMultiplicative_toHomMDendriformAlgebra`,
    `HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra_horizontalPreMalcev_eq`,
    `HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra_verticalPreMalcev_eq`,
    `HomPreAlternativeAlgebra.toHomPreMalcevAlgebra_subAdjacent_eq`,
    `HomPreAlternativeRotaBaxter.toHomAlternativeQuadriAlgebra_toHomMDendriform_eq`,
    `HomAlternativeRotaBaxter.diagram_bottom_rb_comm`,
    `HomAlternativeRotaBaxter.commutingToQuadri_toHomMDendriform_eq`

## Formalization Notes

1. **Shorthand arrow labels in Diagram `(5.14)` (`\label{diagramhommalcev}`, lines 1419–1421)**:
   The middle horizontal arrow writes `\cdot = \prec - \succ` as shorthand for Proposition 5.2's
   `x \cdot y = x \succ y - y \prec x`, and the top horizontal arrow writes
   `\blacktriangleright = \nearrow - \swarrow`, `\blacktriangleleft = \searrow - \nwarrow` as
   shorthand for Theorem 5.1's `x \blacktriangleright y = x \nearrow y - y \swarrow x` and
   `x \blacktriangleleft y = x \searrow y - y \nwarrow x`. Taking the unflipped literal
   differences `x \prec y - x \succ y` or `(x \nearrow y - x \swarrow y, x \searrow y -
   x \nwarrow y)` fails to make Diagram `(5.14)` commute even over `M_2(\mathbb{Q})`
   (`printedDiagramDotShorthand_not_commute`, `printedDiagramDendShorthand_not_commute`).
-/

public section

namespace Papers.arxiv_2205_11002

universe u v w

/-! ### 1. Theorem 5.1: Representations, $\mathcal{O}$-Operators, and Hom-M-Dendriform Algebras -/

section Theorem51

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {V : Type w} [AddCommGroup V] [Module R V]

/-- **Representation passage (Theorem 5.1, part 1)**: every representation
`(V, L_≻, R_≻, L_≺, R_≺, β)` of a Hom-pre-alternative algebra `P = (A, ≺, ≻, α)` induces a
`HomPreMalcevRep` `(V, L_≻ - R_≺, R_≻ - L_≺, β)` of `P.toHomPreMalcevAlgebra` (characteristic-
free). -/
def HomPreAlternativeRep.toHomPreMalcevRep {P : HomPreAlternativeAlgebra R A}
    (rep : HomPreAlternativeRep P V) : HomPreMalcevRep P.toHomPreMalcevAlgebra V :=
  let ℓ' : A →ₗ[R] Module.End R V := rep.L_succ - rep.R_prec
  let r' : A →ₗ[R] Module.End R V := rep.R_succ - rep.L_prec
  have hL : ∀ x : A, (ℓ' (P.toHomPreMalcevAlgebra.twist x)).comp rep.β = rep.β.comp (ℓ' x) := by
    intro x
    ext v
    simp only [ℓ', LinearMap.comp_apply, LinearMap.sub_apply,
      HomPreAlternativeAlgebra.toHomPreMalcevAlgebra_twist, map_sub, rep.comm_L_succ_apply,
      rep.comm_R_prec_apply]
  have hR : ∀ x : A, rep.β.comp (r' x) = (r' (P.toHomPreMalcevAlgebra.twist x)).comp rep.β := by
    intro x
    ext v
    simp only [r', LinearMap.comp_apply, LinearMap.sub_apply,
      HomPreAlternativeAlgebra.toHomPreMalcevAlgebra_twist, map_sub, rep.comm_R_succ_apply,
      rep.comm_L_prec_apply]
  HomPreMalcevRep.ofSemidirect P.toHomPreMalcevAlgebra ℓ' r' rep.β hL hR fun p q r_el s ↦ by
    let E := rep.semidirectHomPreAlternativeAlgebra.toHomPreMalcevAlgebra
    have hmul : semidirectMul P.toHomPreMalcevAlgebra ℓ' r' = E.mul := by
      apply LinearMap.ext; intro u; apply LinearMap.ext; intro w; apply Prod.ext
      · rfl
      · simp only [E, semidirectMul_apply,
          HomPreAlternativeAlgebra.toHomPreMalcevAlgebra_mul_apply]
        change ℓ' u.1 w.2 + r' w.1 u.2 =
          (semidirectPreAltOp P.succ rep.L_succ rep.R_succ u w -
            semidirectPreAltOp P.prec rep.L_prec rep.R_prec w u).2
        rw [Prod.snd_sub, semidirectPreAltOp_snd, semidirectPreAltOp_snd]
        simp only [ℓ', r', LinearMap.sub_apply]
        abel
    have htw : semidirectTwist P.toHomPreMalcevAlgebra rep.β = E.twist := by
      apply LinearMap.ext; intro u; rfl
    simpa only [hmul, htw] using E.hom_pre_malcev p q r_el s

/-- Left action of `rep.toHomPreMalcevRep`: `ℓ x v = L_≻(x) v - R_≺(x) v`. -/
@[simp, grind =]
theorem HomPreAlternativeRep.toHomPreMalcevRep_ℓ_apply {P : HomPreAlternativeAlgebra R A}
    (rep : HomPreAlternativeRep P V) (x : A) (v : V) :
    rep.toHomPreMalcevRep.ℓ x v = rep.L_succ x v - rep.R_prec x v := by rfl

/-- Right action of `rep.toHomPreMalcevRep`: `r x v = R_≻(x) v - L_≺(x) v`. -/
@[simp, grind =]
theorem HomPreAlternativeRep.toHomPreMalcevRep_r_apply {P : HomPreAlternativeAlgebra R A}
    (rep : HomPreAlternativeRep P V) (x : A) (v : V) :
    rep.toHomPreMalcevRep.r x v = rep.R_succ x v - rep.L_prec x v := by rfl

/-- Twisting endomorphism `β` of `rep.toHomPreMalcevRep`. -/
@[simp, grind =]
theorem HomPreAlternativeRep.toHomPreMalcevRep_β {P : HomPreAlternativeAlgebra R A}
    (rep : HomPreAlternativeRep P V) : rep.toHomPreMalcevRep.β = rep.β := by rfl

/-- Difference action `(rep.toHomPreMalcevRep).ρ = L - R` matches the total Hom-alternative
representation difference `𝔩 - 𝔯`. -/
@[grind =]
theorem HomPreAlternativeRep.toHomPreMalcevRep_ρ_apply {P : HomPreAlternativeAlgebra R A}
    (rep : HomPreAlternativeRep P V) (x : A) (v : V) :
    rep.toHomPreMalcevRep.ρ x v =
      (rep.L_prec x v + rep.L_succ x v) - (rep.R_prec x v + rep.R_succ x v) := by
  rw [HomPreMalcevRep.ρ_apply, toHomPreMalcevRep_ℓ_apply, toHomPreMalcevRep_r_apply]
  abel

/-- **$\mathcal{O}$-operator passage (Theorem 5.1, part 2)**: every $\mathcal{O}$-operator `T`
of a `HomPreAlternativeAlgebra` `P` associated to `rep` is a `HomPreMalcevOOperator` of
`P.toHomPreMalcevAlgebra` associated to `rep.toHomPreMalcevRep`. -/
def HomPreAlternativeOOperator.toHomPreMalcevOOperator {P : HomPreAlternativeAlgebra R A}
    {rep : HomPreAlternativeRep P V} (T : HomPreAlternativeOOperator rep) :
    HomPreMalcevOOperator rep.toHomPreMalcevRep where
  toLinearMap := T.toLinearMap
  comm_twist := by
    rw [HomPreAlternativeAlgebra.toHomPreMalcevAlgebra_twist,
      HomPreAlternativeRep.toHomPreMalcevRep_β]
    exact T.comm_twist
  map_mul_eq a b := by
    rw [HomPreAlternativeAlgebra.toHomPreMalcevAlgebra_mul_apply, T.map_succ_eq a b,
      T.map_prec_eq b a, ← map_sub]
    congr 1
    simp only [HomPreAlternativeOOperator.toLinearMap_apply,
      HomPreAlternativeRep.toHomPreMalcevRep_ℓ_apply,
      HomPreAlternativeRep.toHomPreMalcevRep_r_apply]
    abel

/-- Pointwise evaluation of `T.toHomPreMalcevOOperator`. -/
@[simp, grind =]
theorem HomPreAlternativeOOperator.toHomPreMalcevOOperator_apply
    {P : HomPreAlternativeAlgebra R A} {rep : HomPreAlternativeRep P V}
    (T : HomPreAlternativeOOperator rep) (a : V) :
    T.toHomPreMalcevOOperator a = T a := by rfl

/-- Underlying linear map of `T.toHomPreMalcevOOperator`. -/
theorem HomPreAlternativeOOperator.toHomPreMalcevOOperator_toLinearMap
    {P : HomPreAlternativeAlgebra R A} {rep : HomPreAlternativeRep P V}
    (T : HomPreAlternativeOOperator rep) :
    T.toHomPreMalcevOOperator.toLinearMap = T.toLinearMap := by rfl

/-- **Theorem 5.1 (right-pointing dendriform product)**:
`a ▶ b = a ↗ b - b ↙ a` relating `T.toHomPreMalcevOOperator.toHomMDendriformAlgebra` to
`T.toHomAlternativeQuadriAlgebra`. -/
theorem HomPreAlternativeOOperator.toHomPreMalcevOOperator_toHomMDendriform_rt_apply
    {P : HomPreAlternativeAlgebra R A} {rep : HomPreAlternativeRep P V}
    (T : HomPreAlternativeOOperator rep) (a b : V) :
    T.toHomPreMalcevOOperator.toHomMDendriformAlgebra.rt a b =
      T.toHomAlternativeQuadriAlgebra.ne a b - T.toHomAlternativeQuadriAlgebra.sw b a := by
  rw [HomPreMalcevOOperator.toHomMDendriformAlgebra_rt_apply,
    T.toHomPreMalcevOOperator_apply, HomPreAlternativeRep.toHomPreMalcevRep_r_apply,
    T.toHomAlternativeQuadriAlgebra_ne_apply, T.toHomAlternativeQuadriAlgebra_sw_apply]

/-- **Theorem 5.1 (left-pointing dendriform product)**:
`a ◀ b = a ↘ b - b ↖ a` relating `T.toHomPreMalcevOOperator.toHomMDendriformAlgebra` to
`T.toHomAlternativeQuadriAlgebra`. -/
theorem HomPreAlternativeOOperator.toHomPreMalcevOOperator_toHomMDendriform_lt_apply
    {P : HomPreAlternativeAlgebra R A} {rep : HomPreAlternativeRep P V}
    (T : HomPreAlternativeOOperator rep) (a b : V) :
    T.toHomPreMalcevOOperator.toHomMDendriformAlgebra.lt a b =
      T.toHomAlternativeQuadriAlgebra.se a b - T.toHomAlternativeQuadriAlgebra.nw b a := by
  rw [HomPreMalcevOOperator.toHomMDendriformAlgebra_lt_apply,
    T.toHomPreMalcevOOperator_apply, HomPreAlternativeRep.toHomPreMalcevRep_ℓ_apply,
    T.toHomAlternativeQuadriAlgebra_se_apply, T.toHomAlternativeQuadriAlgebra_nw_apply]

/-- **Theorem 5.1 (twisting map)**:
`T.toHomPreMalcevOOperator.toHomMDendriformAlgebra.twist =
T.toHomAlternativeQuadriAlgebra.twist`. -/
theorem HomPreAlternativeOOperator.toHomPreMalcevOOperator_toHomMDendriform_twist
    {P : HomPreAlternativeAlgebra R A} {rep : HomPreAlternativeRep P V}
    (T : HomPreAlternativeOOperator rep) :
    T.toHomPreMalcevOOperator.toHomMDendriformAlgebra.twist =
      T.toHomAlternativeQuadriAlgebra.twist := by
  rw [HomPreMalcevOOperator.toHomMDendriformAlgebra_twist,
    HomPreAlternativeRep.toHomPreMalcevRep_β, T.toHomAlternativeQuadriAlgebra_twist]

/-- **Theorem 5.1 (Corollary 5.1 specialization)**: assuming the hypotheses of Corollary 5.1
(`H : HomAlgebra R A` Hom-alternative with weight-zero Rota-Baxter operator
`R₀ : HomAlternativeRotaBaxter H` inducing `P := R₀.toHomPreAlternativeAlgebra`), for any
representation `rep : HomPreAlternativeRep P V` and $\mathcal{O}$-operator
`T : HomPreAlternativeOOperator rep`, `(V, L_≻ - R_≺, R_≻ - L_≺, β)` is a `HomPreMalcevRep`
of `P.toHomPreMalcevAlgebra`, `T` is a `HomPreMalcevOOperator` of it, and the induced
`HomMDendriformAlgebra` satisfies `a ▶ b = a ↗ b - b ↙ a`, `a ◀ b = a ↘ b - b ↖ a`, and
`D.twist = Q.twist`. -/
theorem homAlternativeRotaBaxter_oOperator_toHomMDendriform
    {H : HomAlgebra R A} [H.IsHomAlternative] (R₀ : HomAlternativeRotaBaxter H)
    {rep : HomPreAlternativeRep R₀.toHomPreAlternativeAlgebra V}
    (T : HomPreAlternativeOOperator rep) :
    let D := T.toHomPreMalcevOOperator.toHomMDendriformAlgebra
    let Q := T.toHomAlternativeQuadriAlgebra
    (∀ x v, rep.toHomPreMalcevRep.ℓ x v = rep.L_succ x v - rep.R_prec x v) ∧
      (∀ x v, rep.toHomPreMalcevRep.r x v = rep.R_succ x v - rep.L_prec x v) ∧
      (∀ a b : V, D.rt a b = Q.ne a b - Q.sw b a) ∧
      (∀ a b : V, D.lt a b = Q.se a b - Q.nw b a) ∧
      D.twist = Q.twist :=
  ⟨rep.toHomPreMalcevRep_ℓ_apply, rep.toHomPreMalcevRep_r_apply,
    T.toHomPreMalcevOOperator_toHomMDendriform_rt_apply,
    T.toHomPreMalcevOOperator_toHomMDendriform_lt_apply,
    T.toHomPreMalcevOOperator_toHomMDendriform_twist⟩

end Theorem51

/-! ### 2. Corollary 5.3: Rota-Baxter Operators on Hom-Pre-Alternative Algebras -/

section Corollary53

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]

/-- **Rota-Baxter passage (Corollary 5.3, part 1)**: every weight-zero Rota-Baxter operator
`R_op` on a Hom-pre-alternative algebra `P = (A, ≺, ≻, α)` is a `HomPreMalcevRotaBaxter` on
`P.toHomPreMalcevAlgebra`. -/
def HomPreAlternativeRotaBaxter.toHomPreMalcevRotaBaxter {P : HomPreAlternativeAlgebra R A}
    (R_op : HomPreAlternativeRotaBaxter P) :
    HomPreMalcevRotaBaxter P.toHomPreMalcevAlgebra where
  toLinearMap := R_op.toLinearMap
  comm_twist := R_op.comm_twist
  rota_baxter x y := by
    rw [HomPreAlternativeAlgebra.toHomPreMalcevAlgebra_mul_apply,
      HomPreAlternativeAlgebra.toHomPreMalcevAlgebra_mul_apply,
      HomPreAlternativeAlgebra.toHomPreMalcevAlgebra_mul_apply,
      R_op.rota_baxter_succ x y, R_op.rota_baxter_prec y x, ← map_sub]
    congr 1
    abel

/-- Pointwise evaluation of `R_op.toHomPreMalcevRotaBaxter`. -/
@[simp, grind =]
theorem HomPreAlternativeRotaBaxter.toHomPreMalcevRotaBaxter_apply
    {P : HomPreAlternativeAlgebra R A} (R_op : HomPreAlternativeRotaBaxter P) (x : A) :
    R_op.toHomPreMalcevRotaBaxter x = R_op x := by rfl

/-- Underlying linear map of `R_op.toHomPreMalcevRotaBaxter`. -/
theorem HomPreAlternativeRotaBaxter.toHomPreMalcevRotaBaxter_toLinearMap
    {P : HomPreAlternativeAlgebra R A} (R_op : HomPreAlternativeRotaBaxter P) :
    R_op.toHomPreMalcevRotaBaxter.toLinearMap = R_op.toLinearMap := by rfl

/-- **Corollary 5.3 (right-pointing dendriform product)**:
`x ▶ y = x ↗ y - y ↙ x` relating `R_op.toHomPreMalcevRotaBaxter.toHomMDendriformAlgebra` to
`R_op.toHomAlternativeQuadriAlgebra`. -/
theorem HomPreAlternativeRotaBaxter.toHomPreMalcevRotaBaxter_toHomMDendriform_rt_apply
    {P : HomPreAlternativeAlgebra R A} (R_op : HomPreAlternativeRotaBaxter P) (x y : A) :
    R_op.toHomPreMalcevRotaBaxter.toHomMDendriformAlgebra.rt x y =
      R_op.toHomAlternativeQuadriAlgebra.ne x y - R_op.toHomAlternativeQuadriAlgebra.sw y x := by
  rw [HomPreMalcevRotaBaxter.toHomMDendriformAlgebra_rt_apply,
    R_op.toHomPreMalcevRotaBaxter_apply,
    HomPreAlternativeAlgebra.toHomPreMalcevAlgebra_mul_apply,
    R_op.toHomAlternativeQuadriAlgebra_ne_apply, R_op.toHomAlternativeQuadriAlgebra_sw_apply]

/-- **Corollary 5.3 (left-pointing dendriform product)**:
`x ◀ y = x ↘ y - y ↖ x` relating `R_op.toHomPreMalcevRotaBaxter.toHomMDendriformAlgebra` to
`R_op.toHomAlternativeQuadriAlgebra`. -/
theorem HomPreAlternativeRotaBaxter.toHomPreMalcevRotaBaxter_toHomMDendriform_lt_apply
    {P : HomPreAlternativeAlgebra R A} (R_op : HomPreAlternativeRotaBaxter P) (x y : A) :
    R_op.toHomPreMalcevRotaBaxter.toHomMDendriformAlgebra.lt x y =
      R_op.toHomAlternativeQuadriAlgebra.se x y - R_op.toHomAlternativeQuadriAlgebra.nw y x := by
  rw [HomPreMalcevRotaBaxter.toHomMDendriformAlgebra_lt_apply,
    R_op.toHomPreMalcevRotaBaxter_apply,
    HomPreAlternativeAlgebra.toHomPreMalcevAlgebra_mul_apply,
    R_op.toHomAlternativeQuadriAlgebra_se_apply, R_op.toHomAlternativeQuadriAlgebra_nw_apply]

/-- **Corollary 5.3 (twisting map)**:
`R_op.toHomPreMalcevRotaBaxter.toHomMDendriformAlgebra.twist =
R_op.toHomAlternativeQuadriAlgebra.twist`. -/
theorem HomPreAlternativeRotaBaxter.toHomPreMalcevRotaBaxter_toHomMDendriform_twist
    {P : HomPreAlternativeAlgebra R A} (R_op : HomPreAlternativeRotaBaxter P) :
    R_op.toHomPreMalcevRotaBaxter.toHomMDendriformAlgebra.twist =
      R_op.toHomAlternativeQuadriAlgebra.twist := by
  rw [HomPreMalcevRotaBaxter.toHomMDendriformAlgebra_twist,
    HomPreAlternativeAlgebra.toHomPreMalcevAlgebra_twist,
    R_op.toHomAlternativeQuadriAlgebra_twist]

/-- **Corollary 5.3 (Corollary 5.1 specialization)**: for a weight-zero Rota-Baxter operator
`R₀ : HomAlternativeRotaBaxter H` on a Hom-alternative algebra `H` and a Rota-Baxter operator
`R_op` on `R₀.toHomPreAlternativeAlgebra`, the induced Hom-M-dendriform algebra on
`R₀.toHomPreAlternativeAlgebra.toHomPreMalcevAlgebra` satisfies `x ▶ y = x ↗ y - y ↙ x`,
`x ◀ y = x ↘ y - y ↖ x`, and `D.twist = Q.twist`. -/
theorem homAlternativeRotaBaxter_rb_toHomMDendriform
    {H : HomAlgebra R A} [H.IsHomAlternative] (R₀ : HomAlternativeRotaBaxter H)
    (R_op : HomPreAlternativeRotaBaxter R₀.toHomPreAlternativeAlgebra) :
    let D := R_op.toHomPreMalcevRotaBaxter.toHomMDendriformAlgebra
    let Q := R_op.toHomAlternativeQuadriAlgebra
    (∀ x y : A, D.rt x y = Q.ne x y - Q.sw y x) ∧
      (∀ x y : A, D.lt x y = Q.se x y - Q.nw y x) ∧
      D.twist = Q.twist :=
  ⟨R_op.toHomPreMalcevRotaBaxter_toHomMDendriform_rt_apply,
    R_op.toHomPreMalcevRotaBaxter_toHomMDendriform_lt_apply,
    R_op.toHomPreMalcevRotaBaxter_toHomMDendriform_twist⟩

end Corollary53

/-! ### 3. Direct Top Arrow and All Commutative Squares of Diagram `(5.14)` -/

section Diagram514

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]

/-- **Top horizontal arrow of Diagram `(5.14)`**: every `HomAlternativeQuadriAlgebra`
`Q = (A, ↖, ↙, ↗, ↘, α)` induces a `HomMDendriformAlgebra R A` with `x ▶ y = x ↗ y - y ↙ x`,
`x ◀ y = x ↘ y - y ↖ x`, and `twist = α` (characteristic-free). -/
def HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra (Q : HomAlternativeQuadriAlgebra R A) :
    HomMDendriformAlgebra R A :=
  let D := Q.idOOperator.toHomPreMalcevOOperator.toHomMDendriformAlgebra
  let lt : A →ₗ[R] A →ₗ[R] A := Q.se - Q.nw.flip
  let rt : A →ₗ[R] A →ₗ[R] A := Q.ne - Q.sw.flip
  have hlt : D.lt = lt := LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ by
    rw [Q.idOOperator.toHomPreMalcevOOperator_toHomMDendriform_lt_apply,
      Q.idOOperator_toHomAlternativeQuadriAlgebra]; rfl
  have hrt : D.rt = rt := LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ by
    rw [Q.idOOperator.toHomPreMalcevOOperator_toHomMDendriform_rt_apply,
      Q.idOOperator_toHomAlternativeQuadriAlgebra]; rfl
  have htw : D.twist = Q.twist := by
    rw [Q.idOOperator.toHomPreMalcevOOperator_toHomMDendriform_twist,
      Q.idOOperator_toHomAlternativeQuadriAlgebra]
  { lt := lt
    rt := rt
    twist := Q.twist
    dend1 x y z t := by rw [← hlt, ← hrt, ← htw]; exact D.dend1 x y z t
    dend2 x y z t := by rw [← hlt, ← hrt, ← htw]; exact D.dend2 x y z t
    dend3 x y z t := by rw [← hlt, ← hrt, ← htw]; exact D.dend3 x y z t
    dend4 x y z t := by rw [← hlt, ← hrt, ← htw]; exact D.dend4 x y z t }

/-- Left-pointing product on `Q.toHomMDendriformAlgebra`: `x ◀ y = x ↘ y - y ↖ x`. -/
@[simp, grind =]
theorem HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra_lt_apply
    (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.toHomMDendriformAlgebra.lt x y = Q.se x y - Q.nw y x := by rfl

/-- Right-pointing product on `Q.toHomMDendriformAlgebra`: `x ▶ y = x ↗ y - y ↙ x`. -/
@[simp, grind =]
theorem HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra_rt_apply
    (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.toHomMDendriformAlgebra.rt x y = Q.ne x y - Q.sw y x := by rfl

/-- Twisting map of `Q.toHomMDendriformAlgebra` is `Q.twist`. -/
@[simp, grind =]
theorem HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra_twist
    (Q : HomAlternativeQuadriAlgebra R A) :
    Q.toHomMDendriformAlgebra.twist = Q.twist := by rfl

/-- Every `HomMDendriformAlgebra` induced by a `HomAlternativeQuadriAlgebra` is multiplicative. -/
theorem HomAlternativeQuadriAlgebra.isMultiplicative_toHomMDendriformAlgebra
    (Q : HomAlternativeQuadriAlgebra R A) :
    Q.toHomMDendriformAlgebra.IsMultiplicative := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [toHomMDendriformAlgebra_twist, toHomMDendriformAlgebra_lt_apply, map_sub,
      Q.map_se, Q.map_nw]
  · simp only [toHomMDendriformAlgebra_twist, toHomMDendriformAlgebra_rt_apply, map_sub,
      Q.map_ne, Q.map_sw]

/-- Every morphism of `HomAlternativeQuadriAlgebra`s induces a morphism of the associated
`HomMDendriformAlgebra`s. -/
def HomAlternativeQuadriHom.toHomMDendriformHom {B : Type w} [AddCommGroup B] [Module R B]
    {Q₁ : HomAlternativeQuadriAlgebra R A} {Q₂ : HomAlternativeQuadriAlgebra R B}
    (f : HomAlternativeQuadriHom Q₁ Q₂) :
    HomMDendriformHom Q₁.toHomMDendriformAlgebra Q₂.toHomMDendriformAlgebra where
  toLinearMap := f.toLinearMap
  map_lt' x y := by
    simp only [HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra_lt_apply,
      HomAlternativeQuadriHom.toLinearMap_apply, map_sub, f.map_se, f.map_nw]
  map_rt' x y := by
    simp only [HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra_rt_apply,
      HomAlternativeQuadriHom.toLinearMap_apply, map_sub, f.map_ne, f.map_sw]
  map_twist' := f.map_twist

/-- Pointwise evaluation of `f.toHomMDendriformHom`. -/
@[simp, grind =]
theorem HomAlternativeQuadriHom.toHomMDendriformHom_apply {B : Type w} [AddCommGroup B]
    [Module R B] {Q₁ : HomAlternativeQuadriAlgebra R A} {Q₂ : HomAlternativeQuadriAlgebra R B}
    (f : HomAlternativeQuadriHom Q₁ Q₂) (x : A) : f.toHomMDendriformHom x = f x := by rfl

/-- Factorization of Theorem 5.1 through `HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra`:
for any Hom-pre-alternative $\mathcal{O}$-operator `T`, the two routes from `T` to
`HomMDendriformAlgebra` coincide identically. -/
theorem HomPreAlternativeOOperator.toHomPreMalcevOOperator_toHomMDendriform_eq
    {V : Type w} [AddCommGroup V] [Module R V] {P : HomPreAlternativeAlgebra R A}
    {rep : HomPreAlternativeRep P V} (T : HomPreAlternativeOOperator rep) :
    T.toHomPreMalcevOOperator.toHomMDendriformAlgebra =
      T.toHomAlternativeQuadriAlgebra.toHomMDendriformAlgebra := by
  ext x y
  · exact T.toHomPreMalcevOOperator_toHomMDendriform_lt_apply x y
  · exact T.toHomPreMalcevOOperator_toHomMDendriform_rt_apply x y
  · exact LinearMap.congr_fun T.toHomPreMalcevOOperator_toHomMDendriform_twist x

/-- **Diagram `(5.14)`, Square 1 (top downward square, characteristic-free)**:
`Q.toHomMDendriformAlgebra.horizontalPreMalcev = Q.horizontalPreAlt.toHomPreMalcevAlgebra`. -/
theorem HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra_horizontalPreMalcev_eq
    (Q : HomAlternativeQuadriAlgebra R A) :
    Q.toHomMDendriformAlgebra.horizontalPreMalcev = Q.horizontalPreAlt.toHomPreMalcevAlgebra := by
  ext x y
  · simp only [HomMDendriformAlgebra.horizontalPreMalcev_mul, HomMDendriformAlgebra.dotMul_apply,
      toHomMDendriformAlgebra_lt_apply, toHomMDendriformAlgebra_rt_apply,
      HomPreAlternativeAlgebra.toHomPreMalcevAlgebra_mul_apply, Q.horizontalPreAlt_succ_apply,
      Q.horizontalPreAlt_prec_apply]
    abel
  · rfl

/-- **Vertical compatibility of `Q.toHomMDendriformAlgebra`**:
`Q.toHomMDendriformAlgebra.verticalPreMalcev = Q.verticalPreAlt.toHomPreMalcevAlgebra`. -/
theorem HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra_verticalPreMalcev_eq
    (Q : HomAlternativeQuadriAlgebra R A) :
    Q.toHomMDendriformAlgebra.verticalPreMalcev = Q.verticalPreAlt.toHomPreMalcevAlgebra := by
  ext x y
  · simp only [HomMDendriformAlgebra.verticalPreMalcev_mul, HomMDendriformAlgebra.diaMul_apply,
      toHomMDendriformAlgebra_lt_apply, toHomMDendriformAlgebra_rt_apply,
      HomPreAlternativeAlgebra.toHomPreMalcevAlgebra_mul_apply, Q.verticalPreAlt_succ_apply,
      Q.verticalPreAlt_prec_apply]
    abel
  · rfl

/-- **Diagram `(5.14)`, Square 2 (bottom downward square, `Invertible (2 : R)`)**:
`P.toHomPreMalcevAlgebra.subAdjacent = HomAlgebra.IsHomAlternative.toHomMalcevAlgebra
P.toHomAlgebra`. -/
theorem HomPreAlternativeAlgebra.toHomPreMalcevAlgebra_subAdjacent_eq
    (P : HomPreAlternativeAlgebra R A) [Invertible (2 : R)] :
    P.toHomPreMalcevAlgebra.subAdjacent =
      HomAlgebra.IsHomAlternative.toHomMalcevAlgebra P.toHomAlgebra := by
  ext x y
  · rfl
  · simp only [HomPreMalcevAlgebra.subAdjacent_bracket_apply,
      toHomPreMalcevAlgebra_mul_apply,
      HomAlgebra.IsHomAlternative.toHomMalcevAlgebra_bracket_apply, toHomAlgebra_mul_apply]
    abel

/-- Outer downward compatibility of `Q.toHomMDendriformAlgebra` with the commutator Hom-Malcev
algebra of `Q.totalHomAlgebra` when `2` is invertible in `R`. -/
theorem HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra_subAdjacent_eq
    (Q : HomAlternativeQuadriAlgebra R A) [Invertible (2 : R)] :
    Q.toHomMDendriformAlgebra.subAdjacent =
      HomAlgebra.IsHomAlternative.toHomMalcevAlgebra Q.totalHomAlgebra := by
  ext x y
  · simp only [HomMDendriformAlgebra.subAdjacent_twist, toHomMDendriformAlgebra_twist,
      HomAlgebra.IsHomAlternative.toHomMalcevAlgebra_twist, totalHomAlgebra_twist]
  · simp only [HomMDendriformAlgebra.subAdjacent_bracket, HomMDendriformAlgebra.commutator_apply,
      HomMDendriformAlgebra.dotMul_apply, toHomMDendriformAlgebra_lt_apply,
      toHomMDendriformAlgebra_rt_apply,
      HomAlgebra.IsHomAlternative.toHomMalcevAlgebra_bracket_apply, totalHomAlgebra_mul_apply]
    abel

/-- **Diagram `(5.14)`, Square 3 (top upward Rota-Baxter square, characteristic-free)**:
`R_op.toHomAlternativeQuadriAlgebra.toHomMDendriformAlgebra =
R_op.toHomPreMalcevRotaBaxter.toHomMDendriformAlgebra`. -/
theorem HomPreAlternativeRotaBaxter.toHomAlternativeQuadriAlgebra_toHomMDendriform_eq
    {P : HomPreAlternativeAlgebra R A} (R_op : HomPreAlternativeRotaBaxter P) :
    R_op.toHomAlternativeQuadriAlgebra.toHomMDendriformAlgebra =
      R_op.toHomPreMalcevRotaBaxter.toHomMDendriformAlgebra := by
  ext x y
  · exact (R_op.toHomPreMalcevRotaBaxter_toHomMDendriform_lt_apply x y).symm
  · exact (R_op.toHomPreMalcevRotaBaxter_toHomMDendriform_rt_apply x y).symm
  · exact (LinearMap.congr_fun R_op.toHomPreMalcevRotaBaxter_toHomMDendriform_twist x).symm

/-- **Diagram `(5.14)`, Square 4 (bottom upward Rota-Baxter square, `Invertible (2 : R)`)**:
`R_op.toHomPreAlternativeAlgebra.toHomPreMalcevAlgebra =
R_op.toHomMalcevRotaBaxter.toHomPreMalcevAlgebra`. -/
theorem HomAlternativeRotaBaxter.diagram_bottom_rb_comm {H : HomAlgebra R A} [H.IsHomAlternative]
    [Invertible (2 : R)] (R_op : HomAlternativeRotaBaxter H) :
    R_op.toHomPreAlternativeAlgebra.toHomPreMalcevAlgebra =
      R_op.toHomMalcevRotaBaxter.toHomPreMalcevAlgebra :=
  R_op.toHomPreAlternativeAlgebra_toHomPreMalcevAlgebra_eq

/-- **Diagram `(5.14)`, Square 5 (outer commuting-Rota-Baxter rectangle, `Invertible (2 : R)`)**:
for any two commuting weight-zero Rota-Baxter operators `R₁, R₂` on a Hom-alternative algebra `H`,
converting `commutingToQuadri R₁ R₂ hcomm` via `toHomMDendriformAlgebra` coincides identically
with `HomMalcevRotaBaxter.commutingToHomMDendriform R₁.toHomMalcevRotaBaxter
R₂.toHomMalcevRotaBaxter hcomm`. -/
theorem HomAlternativeRotaBaxter.commutingToQuadri_toHomMDendriform_eq
    {H : HomAlgebra R A} [H.IsHomAlternative] [Invertible (2 : R)]
    (R₁ R₂ : HomAlternativeRotaBaxter H)
    (hcomm : R₁.toLinearMap.comp R₂.toLinearMap = R₂.toLinearMap.comp R₁.toLinearMap) :
    (HomAlternativeRotaBaxter.commutingToQuadri R₁ R₂ hcomm).toHomMDendriformAlgebra =
      HomMalcevRotaBaxter.commutingToHomMDendriform R₁.toHomMalcevRotaBaxter
        R₂.toHomMalcevRotaBaxter hcomm := by
  ext x y
  · refine Eq.trans ?_ (HomMalcevRotaBaxter.commutingToHomMDendriform_lt_apply
      R₁.toHomMalcevRotaBaxter R₂.toHomMalcevRotaBaxter hcomm x y).symm
    rw [HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra_lt_apply,
      commutingToQuadri_se_apply, commutingToQuadri_nw_apply,
      HomAlgebra.IsHomAlternative.toHomMalcevAlgebra_bracket_apply]
    rfl
  · refine Eq.trans ?_ (HomMalcevRotaBaxter.commutingToHomMDendriform_rt_apply
      R₁.toHomMalcevRotaBaxter R₂.toHomMalcevRotaBaxter hcomm x y).symm
    rw [HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra_rt_apply,
      commutingToQuadri_ne_apply, commutingToQuadri_sw_apply,
      HomAlgebra.IsHomAlternative.toHomMalcevAlgebra_bracket_apply]
    rfl
  · refine Eq.trans ?_ (LinearMap.congr_fun
      (HomMalcevRotaBaxter.commutingToHomMDendriform_twist
        R₁.toHomMalcevRotaBaxter R₂.toHomMalcevRotaBaxter hcomm) x).symm
    rw [HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra_twist,
      commutingToQuadri_twist, HomAlgebra.IsHomAlternative.toHomMalcevAlgebra_twist]

end Diagram514

/-! ### 4. Non-Associative, Non-Lie Split-Octonion Witness on `TauCeti.Octonion ℚ` -/

section OctonionWitness

/-- Untwisted multiplicative Hom-alternative algebra `HomAlgebra.ofNonUnitalAlg ℚ (Octonion ℚ)`
on Zorn's split octonions over `ℚ`. -/
def octonionBaseHomAlg : HomAlgebra ℚ (TauCeti.Octonion ℚ) :=
  HomAlgebra.ofNonUnitalAlg ℚ (TauCeti.Octonion ℚ)

private lemma octonionBaseHomAlg_mul_apply (x y : TauCeti.Octonion ℚ) :
    octonionBaseHomAlg.mul x y = x * y :=
  HomAlgebra.ofNonUnitalAlg_mul ℚ (TauCeti.Octonion ℚ) x y

private lemma octonionBaseHomAlg_twist_apply (x : TauCeti.Octonion ℚ) :
    octonionBaseHomAlg.twist x = x :=
  HomAlgebra.ofNonUnitalAlg_twist ℚ (TauCeti.Octonion ℚ) x

/-- `octonionBaseHomAlg` is Hom-alternative (`IsHomAlternative`). -/
instance instIsHomAlternativeOctonionBaseHomAlg : octonionBaseHomAlg.IsHomAlternative :=
  HomAlgebra.isHomAlternative_ofNonUnitalAlg ℚ (TauCeti.Octonion ℚ)

/-- Split null extension `O ⋉ O` of Zorn's split octonions over `ℚ` by their regular bimodule,
with `(x, u) * (y, v) = (x * y, x * v + u * y)` and `twist = id`. -/
def octonionSplitNull : HomAlgebra ℚ (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) :=
  (HomAlgebra.regularHomAlternativeRep octonionBaseHomAlg).semidirectHomAlgebra

private lemma octonionSplitNull_mul_apply (p q : TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) :
    octonionSplitNull.mul p q = (p.1 * q.1, p.1 * q.2 + p.2 * q.1) := by
  refine Prod.ext ?_ ?_
  · rw [octonionSplitNull, HomAlternativeRep.semidirectHomAlgebra_mul_fst,
      octonionBaseHomAlg_mul_apply]
  · rw [octonionSplitNull, HomAlternativeRep.semidirectHomAlgebra_mul_snd]
    change octonionBaseHomAlg.mul p.1 q.2 + octonionBaseHomAlg.mul p.2 q.1 = _
    rw [octonionBaseHomAlg_mul_apply, octonionBaseHomAlg_mul_apply]

private lemma octonionSplitNull_twist_apply (p : TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) :
    octonionSplitNull.twist p = p := by
  refine Prod.ext ?_ ?_
  · rw [octonionSplitNull, HomAlternativeRep.semidirectHomAlgebra_twist_apply,
      octonionBaseHomAlg_twist_apply]
  · rw [octonionSplitNull, HomAlternativeRep.semidirectHomAlgebra_twist_apply]
    exact octonionBaseHomAlg_twist_apply p.2

/-- `octonionSplitNull` is Hom-alternative (`IsHomAlternative`). -/
instance instIsHomAlternativeOctonionSplitNull : octonionSplitNull.IsHomAlternative :=
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  HomAlternativeRep.isHomAlternative_semidirectHomAlgebra
    (HomAlgebra.regularHomAlternativeRep octonionBaseHomAlg)

private lemma octonionSplitNull_not_isHomLie_and_not_isHomAssociative :
    ¬ (commutatorHomBracket octonionSplitNull).IsHomLie ∧
      ¬ octonionSplitNull.IsHomAssociative := by
  let OctPair := TauCeti.Octonion ℚ × TauCeti.Octonion ℚ
  obtain ⟨x, y, z, hne⟩ := TauCeti.Octonion.exists_malcevJacobian_ne_zero_rat
  let a : OctPair := (AltMalcev.toRing x, 0)
  let b : OctPair := (AltMalcev.toRing y, 0)
  let c : OctPair := (AltMalcev.toRing z, 0)
  have hjac : homJacobian (commutatorHomBracket octonionSplitNull) a b c ≠ 0 := by
    intro hj
    apply hne
    have h1 : (homJacobian (commutatorHomBracket octonionSplitNull) a b c).1 =
        AltMalcev.toRing (malcevJacobian x y z) := by
      simp only [homJacobian_def, commutatorHomBracket_bracket_apply, commutatorHomBracket_twist,
        octonionSplitNull_twist_apply, octonionSplitNull_mul_apply, a, b, c]
      rfl
    have hj1 := congrArg Prod.fst hj
    rw [h1] at hj1
    exact hj1
  have hnotLie : ¬ (commutatorHomBracket octonionSplitNull).IsHomLie := by
    intro hL
    have hj0 := (HomBracketAlgebra.isHomLie_iff _).mp hL a b c
    have hneg := homJacobian_eq_neg_homJacobiator (commutatorHomBracket octonionSplitNull) a b c
    rw [hj0, neg_zero] at hneg
    exact hjac hneg
  have hnotAssoc : ¬ octonionSplitNull.IsHomAssociative := by
    intro hA
    have ha0 := (HomAlgebra.isHomAssociative_iff _).mp hA a b c
    have hsix := HomAlgebra.IsHomAlternative.commutator_homJacobian_eq_six_nsmul
      octonionSplitNull a b c
    rw [ha0, smul_zero] at hsix
    exact hjac hsix
  exact ⟨hnotLie, hnotAssoc⟩

/-- `octonionSplitNull` is not Hom-associative. -/
theorem octonionSplitNull_not_isHomAssociative : ¬ octonionSplitNull.IsHomAssociative :=
  octonionSplitNull_not_isHomLie_and_not_isHomAssociative.2

/-- The commutator algebra of `octonionSplitNull` is not Hom-Lie (confirming it is a genuine
non-Lie Hom-Malcev algebra). -/
theorem octonionSplitNull_not_isHomLie :
    ¬ (commutatorHomBracket octonionSplitNull).IsHomLie :=
  octonionSplitNull_not_isHomLie_and_not_isHomAssociative.1

/-- Weight-zero Rota-Baxter operator `R₁(x, u) = (0, x)` on `octonionSplitNull`. -/
def octonionSplitNullRB : HomAlternativeRotaBaxter octonionSplitNull where
  toLinearMap :=
    (LinearMap.inr ℚ (TauCeti.Octonion ℚ) (TauCeti.Octonion ℚ)).comp
      (LinearMap.fst ℚ (TauCeti.Octonion ℚ) (TauCeti.Octonion ℚ))
  comm_twist := LinearMap.ext fun p ↦ by
    simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.fst_apply,
      octonionSplitNull_twist_apply]
  rota_baxter p q := by
    simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.fst_apply,
      octonionSplitNull_mul_apply, Prod.mk_add_mk, zero_mul, mul_zero, add_zero]

private lemma octonionSplitNullRB_toLinearMap_apply
    (p : TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) :
    octonionSplitNullRB.toLinearMap p = (0, p.1) := rfl

private lemma octonionSplitNullRB_apply (p : TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) :
    octonionSplitNullRB p = (0, p.1) := rfl

/-- On `octonionSplitNull`, `octonionSplitNullRB` induces nonzero octonionic Hom-pre-alternative
and Hom-pre-Malcev products `succ`, `prec`, and `toHomPreMalcevAlgebra.mul`. -/
theorem octonionSplitNull_preAlt_nontrivial :
    let P := octonionSplitNullRB.toHomPreAlternativeAlgebra
    ∃ a b : TauCeti.Octonion ℚ × TauCeti.Octonion ℚ,
      P.succ a b ≠ 0 ∧ P.prec a b ≠ 0 ∧ P.toHomPreMalcevAlgebra.mul a b ≠ 0 := by
  let ox : TauCeti.Octonion ℚ := ⟨0, 0, ![1, 0, 0], 0⟩
  let oy : TauCeti.Octonion ℚ := ⟨0, 0, 0, ![1, 0, 0]⟩
  have hxy : (ox * oy).a = 1 := by
    rw [TauCeti.Octonion.mul_a]
    simp [ox, oy, dotProduct, Fin.sum_univ_three]
  have hyx : (oy * ox).a = 0 := by
    rw [TauCeti.Octonion.mul_a]
    simp [ox, oy, dotProduct]
  refine ⟨(ox, 0), (oy, 0), ?_, ?_, ?_⟩
  · intro h
    have ha := congrArg (fun p : TauCeti.Octonion ℚ × TauCeti.Octonion ℚ ↦ p.2.a) h
    have hsucc : octonionSplitNullRB.toHomPreAlternativeAlgebra.succ (ox, 0) (oy, 0) =
        (0, ox * oy) := by
      rw [HomAlternativeRotaBaxter.toHomPreAlternativeAlgebra_succ_apply,
        octonionSplitNullRB_apply, octonionSplitNull_mul_apply]
      simp only [zero_mul, mul_zero, zero_add]
    rw [hsucc, Prod.snd_zero, TauCeti.Octonion.zero_a, hxy] at ha
    norm_num at ha
  · intro h
    have ha := congrArg (fun p : TauCeti.Octonion ℚ × TauCeti.Octonion ℚ ↦ p.2.a) h
    have hprec : octonionSplitNullRB.toHomPreAlternativeAlgebra.prec (ox, 0) (oy, 0) =
        (0, ox * oy) := by
      rw [HomAlternativeRotaBaxter.toHomPreAlternativeAlgebra_prec_apply,
        octonionSplitNullRB_apply, octonionSplitNull_mul_apply]
      simp only [mul_zero, add_zero]
    rw [hprec, Prod.snd_zero, TauCeti.Octonion.zero_a, hxy] at ha
    norm_num at ha
  · intro h
    have ha := congrArg (fun p : TauCeti.Octonion ℚ × TauCeti.Octonion ℚ ↦ p.2.a) h
    have hmul :
        octonionSplitNullRB.toHomPreAlternativeAlgebra.toHomPreMalcevAlgebra.mul (ox, 0) (oy, 0) =
          (0, ox * oy - oy * ox) := by
      rw [HomPreAlternativeAlgebra.toHomPreMalcevAlgebra_mul_apply,
        HomAlternativeRotaBaxter.toHomPreAlternativeAlgebra_succ_apply,
        HomAlternativeRotaBaxter.toHomPreAlternativeAlgebra_prec_apply,
        octonionSplitNullRB_apply, octonionSplitNull_mul_apply, octonionSplitNull_mul_apply]
      simp only [zero_mul, mul_zero, zero_add, add_zero, Prod.mk_sub_mk, sub_self]
    rw [hmul, Prod.snd_zero, TauCeti.Octonion.zero_a, TauCeti.Octonion.sub_a, hxy, hyx] at ha
    norm_num at ha

/-- Iterated split null extension `(O ⋉ O) ⋉ (O ⋉ O)` over `ℚ`, supporting two commuting
weight-zero Rota-Baxter operators with nonzero octonionic quadri-algebra and Hom-M-dendriform
products. -/
def octonionDoubleSplitNull :
    HomAlgebra ℚ
      ((TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
        (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ)) :=
  (HomAlgebra.regularHomAlternativeRep octonionSplitNull).semidirectHomAlgebra

private lemma octonionDoubleSplitNull_mul_apply
    (p q : (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
      (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ)) :
    octonionDoubleSplitNull.mul p q =
      ((p.1.1 * q.1.1, p.1.1 * q.1.2 + p.1.2 * q.1.1),
        (p.1.1 * q.2.1 + p.2.1 * q.1.1,
          (p.1.1 * q.2.2 + p.1.2 * q.2.1) + (p.2.1 * q.1.2 + p.2.2 * q.1.1))) := by
  refine Prod.ext ?_ ?_
  · rw [octonionDoubleSplitNull, HomAlternativeRep.semidirectHomAlgebra_mul_fst,
      octonionSplitNull_mul_apply]
  · rw [octonionDoubleSplitNull, HomAlternativeRep.semidirectHomAlgebra_mul_snd]
    change octonionSplitNull.mul p.1 q.2 + octonionSplitNull.mul p.2 q.1 = _
    simp only [octonionSplitNull_mul_apply, Prod.mk_add_mk]

private lemma octonionDoubleSplitNull_twist_apply
    (p : (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
      (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ)) :
    octonionDoubleSplitNull.twist p = p := by
  refine Prod.ext ?_ ?_
  · rw [octonionDoubleSplitNull, HomAlternativeRep.semidirectHomAlgebra_twist_apply,
      octonionSplitNull_twist_apply]
  · rw [octonionDoubleSplitNull, HomAlternativeRep.semidirectHomAlgebra_twist_apply]
    exact octonionSplitNull_twist_apply p.2

/-- `octonionDoubleSplitNull` is Hom-alternative (`IsHomAlternative`). -/
instance instIsHomAlternativeOctonionDoubleSplitNull :
    octonionDoubleSplitNull.IsHomAlternative :=
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  HomAlternativeRep.isHomAlternative_semidirectHomAlgebra
    (HomAlgebra.regularHomAlternativeRep octonionSplitNull)

private lemma octonionDoubleSplitNull_not_isHomLie_and_not_isHomAssociative :
    ¬ (commutatorHomBracket octonionDoubleSplitNull).IsHomLie ∧
      ¬ octonionDoubleSplitNull.IsHomAssociative := by
  let OctQuad :=
    (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) × (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ)
  obtain ⟨x, y, z, hne⟩ := TauCeti.Octonion.exists_malcevJacobian_ne_zero_rat
  let a : OctQuad := ((AltMalcev.toRing x, 0), (0, 0))
  let b : OctQuad := ((AltMalcev.toRing y, 0), (0, 0))
  let c : OctQuad := ((AltMalcev.toRing z, 0), (0, 0))
  have hjac : homJacobian (commutatorHomBracket octonionDoubleSplitNull) a b c ≠ 0 := by
    intro hj
    apply hne
    have h1 : (homJacobian (commutatorHomBracket octonionDoubleSplitNull) a b c).1.1 =
        AltMalcev.toRing (malcevJacobian x y z) := by
      simp only [homJacobian_def, commutatorHomBracket_bracket_apply, commutatorHomBracket_twist,
        octonionDoubleSplitNull_twist_apply, octonionDoubleSplitNull_mul_apply, a, b, c]
      rfl
    have hj1 := congrArg (fun p : OctQuad ↦ p.1.1) hj
    rw [h1] at hj1
    exact hj1
  have hnotLie : ¬ (commutatorHomBracket octonionDoubleSplitNull).IsHomLie := by
    intro hL
    have hj0 := (HomBracketAlgebra.isHomLie_iff _).mp hL a b c
    have hneg := homJacobian_eq_neg_homJacobiator
      (commutatorHomBracket octonionDoubleSplitNull) a b c
    rw [hj0, neg_zero] at hneg
    exact hjac hneg
  have hnotAssoc : ¬ octonionDoubleSplitNull.IsHomAssociative := by
    intro hA
    have ha0 := (HomAlgebra.isHomAssociative_iff _).mp hA a b c
    have hsix := HomAlgebra.IsHomAlternative.commutator_homJacobian_eq_six_nsmul
      octonionDoubleSplitNull a b c
    rw [ha0, smul_zero] at hsix
    exact hjac hsix
  exact ⟨hnotLie, hnotAssoc⟩

/-- `octonionDoubleSplitNull` is not Hom-associative. -/
theorem octonionDoubleSplitNull_not_isHomAssociative :
    ¬ octonionDoubleSplitNull.IsHomAssociative :=
  octonionDoubleSplitNull_not_isHomLie_and_not_isHomAssociative.2

/-- The commutator algebra of `octonionDoubleSplitNull` is not Hom-Lie. -/
theorem octonionDoubleSplitNull_not_isHomLie :
    ¬ (commutatorHomBracket octonionDoubleSplitNull).IsHomLie :=
  octonionDoubleSplitNull_not_isHomLie_and_not_isHomAssociative.1

/-- First weight-zero Rota-Baxter operator `R₁((x, u), (y, v)) = ((0, x), (0, 2 • y))` on
`octonionDoubleSplitNull`. -/
def octonionDoubleRB₁ : HomAlternativeRotaBaxter octonionDoubleSplitNull where
  toLinearMap :=
    octonionSplitNullRB.toLinearMap.prodMap ((2 : ℚ) • octonionSplitNullRB.toLinearMap)
  comm_twist := LinearMap.ext fun p ↦ by
    simp only [LinearMap.comp_apply, octonionDoubleSplitNull_twist_apply]
  rota_baxter p q := by
    have hmap : ∀ r : (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
        (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ),
        (octonionSplitNullRB.toLinearMap.prodMap
          ((2 : ℚ) • octonionSplitNullRB.toLinearMap)) r =
          ((0, r.1.1), (0, (2 : ℚ) • r.2.1)) := fun r ↦ by
      simp only [LinearMap.prodMap_apply, LinearMap.smul_apply,
        octonionSplitNullRB_toLinearMap_apply, Prod.smul_mk, smul_zero]
    rw [hmap p, hmap q, hmap _, octonionDoubleSplitNull_mul_apply,
      octonionDoubleSplitNull_mul_apply, octonionDoubleSplitNull_mul_apply]
    simp only [zero_mul, mul_zero, add_zero, Prod.mk_add_mk, smul_zero]

private lemma octonionDoubleRB₁_toLinearMap_apply
    (p : (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
      (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ)) :
    octonionDoubleRB₁.toLinearMap p = ((0, p.1.1), (0, (2 : ℚ) • p.2.1)) :=
  Prod.ext rfl (Prod.ext (smul_zero _) rfl)

private lemma octonionDoubleRB₁_apply
    (p : (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
      (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ)) :
    octonionDoubleRB₁ p = ((0, p.1.1), (0, (2 : ℚ) • p.2.1)) :=
  octonionDoubleRB₁_toLinearMap_apply p

/-- Second weight-zero Rota-Baxter operator `R₂((x, u), (y, v)) = ((0, 0), (x, 2 • u))` on
`octonionDoubleSplitNull`. -/
def octonionDoubleRB₂ : HomAlternativeRotaBaxter octonionDoubleSplitNull where
  toLinearMap :=
    (LinearMap.inr ℚ (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ)
        (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ)).comp
      ((LinearMap.id.prodMap ((2 : ℚ) • LinearMap.id)).comp
        (LinearMap.fst ℚ (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ)
          (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ)))
  comm_twist := LinearMap.ext fun p ↦ by
    simp only [LinearMap.comp_apply, octonionDoubleSplitNull_twist_apply]
  rota_baxter p q := by
    simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.prodMap_apply,
      LinearMap.id_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      octonionDoubleSplitNull_mul_apply, Prod.mk_add_mk, Prod.fst_zero, Prod.snd_zero, zero_mul,
      mul_zero, add_zero, smul_zero]
    exact Prod.ext rfl rfl

private lemma octonionDoubleRB₂_toLinearMap_apply
    (p : (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
      (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ)) :
    octonionDoubleRB₂.toLinearMap p = ((0, 0), (p.1.1, (2 : ℚ) • p.1.2)) := rfl

private lemma octonionDoubleRB₂_apply
    (p : (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
      (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ)) :
    octonionDoubleRB₂ p = ((0, 0), (p.1.1, (2 : ℚ) • p.1.2)) := rfl

/-- `octonionDoubleRB₁` and `octonionDoubleRB₂` commute identically. -/
theorem octonionDoubleRB_commute :
    octonionDoubleRB₁.toLinearMap.comp octonionDoubleRB₂.toLinearMap =
      octonionDoubleRB₂.toLinearMap.comp octonionDoubleRB₁.toLinearMap :=
  LinearMap.ext fun p ↦ by
    simp only [LinearMap.comp_apply, octonionDoubleRB₁_toLinearMap_apply,
      octonionDoubleRB₂_toLinearMap_apply]

/-- Genuine non-trivial Hom-alternative quadri-algebra on `(O ⋉ O) ⋉ (O ⋉ O)` induced by the
commuting octonionic Rota-Baxter pair `(octonionDoubleRB₁, octonionDoubleRB₂)` via
Proposition 5.6. -/
def octonionDoubleQuadri :
    HomAlternativeQuadriAlgebra ℚ
      ((TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
        (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ)) :=
  HomAlternativeRotaBaxter.commutingToQuadri octonionDoubleRB₁ octonionDoubleRB₂
    octonionDoubleRB_commute

/-- Induced Hom-M-dendriform algebra `octonionDoubleQuadri.toHomMDendriformAlgebra` on
`(O ⋉ O) ⋉ (O ⋉ O)`. -/
def octonionDoubleMDendriform :
    HomMDendriformAlgebra ℚ
      ((TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
        (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ)) :=
  octonionDoubleQuadri.toHomMDendriformAlgebra

/-- **Non-triviality of the split-octonion witness**: `octonionDoubleQuadri` has all four compass
products `se, ne, sw, nw` nonzero (with `se ≠ sw`), `octonionDoubleMDendriform` has both `lt` and
`rt` nonzero (with `lt ≠ rt`), and `octonionDoubleMDendriform` matches the commuting Hom-Malcev
Rota-Baxter construction `HomMalcevRotaBaxter.commutingToHomMDendriform`. -/
theorem octonionDoubleWitness_nontrivial :
    let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
    (∃ a b : (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
        (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ),
      octonionDoubleQuadri.se a b ≠ 0 ∧ octonionDoubleQuadri.ne a b ≠ 0 ∧
      octonionDoubleQuadri.sw a b ≠ 0 ∧ octonionDoubleQuadri.nw a b ≠ 0 ∧
      octonionDoubleMDendriform.lt a b ≠ 0 ∧ octonionDoubleMDendriform.rt a b ≠ 0 ∧
      octonionDoubleQuadri.se a b ≠ octonionDoubleQuadri.sw a b ∧
      octonionDoubleMDendriform.lt a b ≠ octonionDoubleMDendriform.rt a b) ∧
    octonionDoubleMDendriform =
      HomMalcevRotaBaxter.commutingToHomMDendriform
        octonionDoubleRB₁.toHomMalcevRotaBaxter octonionDoubleRB₂.toHomMalcevRotaBaxter
        octonionDoubleRB_commute := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  let ox : TauCeti.Octonion ℚ := ⟨0, 0, ![1, 0, 0], 0⟩
  let oy : TauCeti.Octonion ℚ := ⟨0, 0, 0, ![1, 0, 0]⟩
  have hxy : (ox * oy).a = 1 := by
    rw [TauCeti.Octonion.mul_a]
    simp [ox, oy, dotProduct, Fin.sum_univ_three]
  have hyx : (oy * ox).a = 0 := by
    rw [TauCeti.Octonion.mul_a]
    simp [ox, oy, dotProduct]
  let a : (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
      (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) := ((ox, 0), (0, 0))
  let b : (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
      (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) := ((oy, 0), (0, 0))
  have hse : octonionDoubleQuadri.se a b = ((0, 0), (0, ox * oy + ox * oy)) := by
    rw [octonionDoubleQuadri, HomAlternativeRotaBaxter.commutingToQuadri_se_apply]
    simp only [octonionDoubleRB₂_apply, octonionDoubleRB₁_apply,
      octonionDoubleSplitNull_mul_apply, zero_mul, mul_zero, add_zero, zero_add, smul_zero,
      two_smul, add_mul, a, b]
  have hne : octonionDoubleQuadri.ne a b = ((0, 0), (0, ox * oy)) := by
    rw [octonionDoubleQuadri, HomAlternativeRotaBaxter.commutingToQuadri_ne_apply]
    simp only [octonionDoubleRB₁_apply, octonionDoubleRB₂_apply,
      octonionDoubleSplitNull_mul_apply, zero_mul, mul_zero, add_zero, zero_add, smul_zero, a, b]
  have hsw : octonionDoubleQuadri.sw a b = ((0, 0), (0, ox * oy)) := by
    rw [octonionDoubleQuadri, HomAlternativeRotaBaxter.commutingToQuadri_sw_apply]
    simp only [octonionDoubleRB₁_apply, octonionDoubleRB₂_apply,
      octonionDoubleSplitNull_mul_apply, zero_mul, mul_zero, add_zero, zero_add, smul_zero, a, b]
  have hnw : octonionDoubleQuadri.nw a b = ((0, 0), (0, ox * oy + ox * oy)) := by
    rw [octonionDoubleQuadri, HomAlternativeRotaBaxter.commutingToQuadri_nw_apply]
    simp only [octonionDoubleRB₂_apply, octonionDoubleRB₁_apply,
      octonionDoubleSplitNull_mul_apply, mul_zero, add_zero, smul_zero, two_smul, mul_add, a, b]
  have hnw_ba : octonionDoubleQuadri.nw b a = ((0, 0), (0, oy * ox + oy * ox)) := by
    rw [octonionDoubleQuadri, HomAlternativeRotaBaxter.commutingToQuadri_nw_apply]
    simp only [octonionDoubleRB₂_apply, octonionDoubleRB₁_apply,
      octonionDoubleSplitNull_mul_apply, mul_zero, add_zero, smul_zero, two_smul, mul_add, a, b]
  have hsw_ba : octonionDoubleQuadri.sw b a = ((0, 0), (0, oy * ox)) := by
    rw [octonionDoubleQuadri, HomAlternativeRotaBaxter.commutingToQuadri_sw_apply]
    simp only [octonionDoubleRB₁_apply, octonionDoubleRB₂_apply,
      octonionDoubleSplitNull_mul_apply, zero_mul, mul_zero, add_zero, zero_add, smul_zero, a, b]
  have hlt :
      octonionDoubleMDendriform.lt a b =
        ((0, 0), (0, (ox * oy + ox * oy) - (oy * ox + oy * ox))) := by
    rw [octonionDoubleMDendriform, HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra_lt_apply,
      hse, hnw_ba]
    simp only [Prod.mk_sub_mk, sub_zero]
  have hrt : octonionDoubleMDendriform.rt a b = ((0, 0), (0, ox * oy - oy * ox)) := by
    rw [octonionDoubleMDendriform, HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra_rt_apply,
      hne, hsw_ba]
    simp only [Prod.mk_sub_mk, sub_zero]
  refine ⟨⟨a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h
    have h0 := congrArg (fun p : (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
        (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ↦ p.2.2.a) h
    simp only [hse, Prod.snd_zero, TauCeti.Octonion.zero_a, TauCeti.Octonion.add_a, hxy] at h0
    norm_num at h0
  · intro h
    have h0 := congrArg (fun p : (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
        (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ↦ p.2.2.a) h
    simp only [hne, Prod.snd_zero, TauCeti.Octonion.zero_a, hxy] at h0
    norm_num at h0
  · intro h
    have h0 := congrArg (fun p : (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
        (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ↦ p.2.2.a) h
    simp only [hsw, Prod.snd_zero, TauCeti.Octonion.zero_a, hxy] at h0
    norm_num at h0
  · intro h
    have h0 := congrArg (fun p : (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
        (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ↦ p.2.2.a) h
    simp only [hnw, Prod.snd_zero, TauCeti.Octonion.zero_a, TauCeti.Octonion.add_a, hxy] at h0
    norm_num at h0
  · intro h
    have h0 := congrArg (fun p : (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
        (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ↦ p.2.2.a) h
    simp only [hlt, Prod.snd_zero, TauCeti.Octonion.zero_a, TauCeti.Octonion.sub_a,
      TauCeti.Octonion.add_a, hxy, hyx] at h0
    norm_num at h0
  · intro h
    have h0 := congrArg (fun p : (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
        (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ↦ p.2.2.a) h
    simp only [hrt, Prod.snd_zero, TauCeti.Octonion.zero_a, TauCeti.Octonion.sub_a,
      hxy, hyx] at h0
    norm_num at h0
  · intro h
    have h0 := congrArg (fun p : (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
        (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ↦ p.2.2.a) h
    simp only [hse, hsw, TauCeti.Octonion.add_a, hxy] at h0
    norm_num at h0
  · intro h
    have h0 := congrArg (fun p : (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ×
        (TauCeti.Octonion ℚ × TauCeti.Octonion ℚ) ↦ p.2.2.a) h
    simp only [hlt, hrt, TauCeti.Octonion.sub_a, TauCeti.Octonion.add_a, hxy, hyx] at h0
    norm_num at h0
  · exact HomAlternativeRotaBaxter.commutingToQuadri_toHomMDendriform_eq
      octonionDoubleRB₁ octonionDoubleRB₂ octonionDoubleRB_commute

end OctonionWitness

/-! ### 5. Matrix Counterexamples for Diagram `(5.14)` Shorthand Labels -/

section ShorthandCounterexamples

/-- Untwisted `HomPreAlternativeAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)` with `A ≺ B = 0`,
`A ≻ B = A * B`, and `twist = id`. -/
def matSuccOnlyPreAlt : HomPreAlternativeAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  prec := 0
  succ := LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)
  twist := LinearMap.id
  map_prec' _ _ := rfl
  map_succ' _ _ := rfl
  ax1 _ y _ := by
    change ((0 : Matrix (Fin 2) (Fin 2) ℚ) - 0) + (0 - y * 0) = 0
    simp only [mul_zero, sub_self, add_zero]
  ax2 _ _ _ := by
    change ((0 : Matrix (Fin 2) (Fin 2) ℚ) - 0) + (0 - 0) = 0
    simp only [sub_self, add_zero]
  ax3 A B C := by
    change ((0 + A * B) * C - A * (B * C)) + (0 - A * 0) = 0
    simp only [zero_add, mul_zero, mul_assoc, sub_self, add_zero]
  ax4 A B C := by
    change ((0 + A * B) * C - A * (B * C)) + ((0 + B * A) * C - B * (A * C)) = 0
    simp only [zero_add, mul_assoc, sub_self, add_zero]

/-- Untwisted `HomAlternativeQuadriAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)` with `A ↙ B = A * B`,
`A ↖ B = A ↗ B = A ↘ B = 0`, and `twist = id`. -/
def matSWOnlyQuadri : HomAlternativeQuadriAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  nw := 0
  sw := LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)
  ne := 0
  se := 0
  twist := LinearMap.id
  map_nw' _ _ := rfl
  map_sw' _ _ := rfl
  map_ne' _ _ := rfl
  map_se' _ _ := rfl
  ax_rm _ _ _ := by
    change ((0 : Matrix (Fin 2) (Fin 2) ℚ) - 0) + (0 - 0) = 0
    simp only [sub_self, add_zero]
  ax_rr _ _ _ := by
    change ((0 : Matrix (Fin 2) (Fin 2) ℚ) - 0) + (0 - 0) = 0
    simp only [sub_self, add_zero]
  ax_nw _ y z := by
    change ((0 : Matrix (Fin 2) (Fin 2) ℚ) - 0) + (0 - y * (0 + 0)) = 0
    simp only [add_zero, mul_zero, sub_self]
  ax_nne _ _ _ := by
    change ((0 : Matrix (Fin 2) (Fin 2) ℚ) - 0) + (0 - 0) = 0
    simp only [sub_self, add_zero]
  ax_nee _ _ _ := by
    change ((0 : Matrix (Fin 2) (Fin 2) ℚ) - 0) + (0 - 0) = 0
    simp only [sub_self, add_zero]
  ax_wsw x y z := by
    change (0 - x * ((0 : Matrix (Fin 2) (Fin 2) ℚ) + 0)) +
      ((0 + x * z) * y - x * (0 + z * y)) = 0
    simp only [add_zero, zero_add, mul_zero, sub_self, mul_assoc]
  ax_sws x y z := by
    change ((0 + x * y) * z - x * (0 + y * z)) +
      (((0 : Matrix (Fin 2) (Fin 2) ℚ) + 0) * z - 0) = 0
    simp only [zero_add, add_zero, zero_mul, mul_assoc, sub_self]
  ax_ml _ _ _ := by
    change ((0 : Matrix (Fin 2) (Fin 2) ℚ) - 0) + (0 - 0) = 0
    simp only [sub_self, add_zero]
  ax_ll _ _ _ := by
    change ((0 : Matrix (Fin 2) (Fin 2) ℚ) - 0) + (0 - 0) = 0
    simp only [sub_self, add_zero]

/-- **Shorthand erratum for the middle horizontal arrow of Diagram `(5.14)` (`· = ≺ - ≻`)**:
on `matSuccOnlyPreAlt` (`A ≺ B = 0`, `A ≻ B = A * B`), the unflipped literal difference
`A ·_{print} B := A ≺ B - A ≻ B = -A * B` produces the negated commutator
`[E₀₁, E₁₀]_{print} = -(E₀₀ - E₁₁) ≠ E₀₀ - E₁₁ = [E₀₁, E₁₀]_{total}`, whereas Proposition 5.2's
`A · B = A ≻ B - B ≺ A` makes Diagram `(5.14)` commute. -/
theorem printedDiagramDotShorthand_not_commute :
    let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
    let P := matSuccOnlyPreAlt
    let e01 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let e10 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let printDot :
        Matrix (Fin 2) (Fin 2) ℚ → Matrix (Fin 2) (Fin 2) ℚ → Matrix (Fin 2) (Fin 2) ℚ :=
      fun X Y ↦ P.prec X Y - P.succ X Y
    (printDot e01 e10 - printDot e10 e01) ≠
      (HomAlgebra.IsHomAlternative.toHomMalcevAlgebra P.toHomAlgebra).bracket e01 e10 ∧
      P.toHomPreMalcevAlgebra.subAdjacent =
        HomAlgebra.IsHomAlternative.toHomMalcevAlgebra P.toHomAlgebra := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  let P := matSuccOnlyPreAlt
  let Mat2 := Matrix (Fin 2) (Fin 2) ℚ
  let e01 : Mat2 := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let e10 : Mat2 := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨fun h ↦ ?_, P.toHomPreMalcevAlgebra_subAdjacent_eq⟩
  have h00 := congrArg (fun M : Mat2 ↦ M 0 0) h
  simp only [matSuccOnlyPreAlt, LinearMap.zero_apply, LinearMap.mul_apply', zero_sub,
    HomAlgebra.IsHomAlternative.toHomMalcevAlgebra_bracket_apply,
    HomPreAlternativeAlgebra.toHomAlgebra_mul_apply, zero_add, Matrix.sub_apply,
    Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] at h00
  norm_num at h00

/-- **Shorthand erratum for the top horizontal arrow of Diagram `(5.14)` (`▶ = ↗ - ↙`,
`◀ = ↘ - ↖`)**: on `matSWOnlyQuadri` (`A ↙ B = A * B`, rest `0`), the unflipped literal
operations `A ▶_{print} B := A ↗ B - A ↙ B` and `A ◀_{print} B := A ↘ B - A ↖ B` yield
`A ▶_{print} B + A ◀_{print} B = -A * B`, whose commutator fails to match `matSWOnlyQuadri`'s
total commutator at `(E₀₁, E₁₀)`, whereas Theorem 5.1's `A ▶ B = A ↗ B - B ↙ A`,
`A ◀ B = A ↘ B - B ↖ A` makes Diagram `(5.14)` commute. -/
theorem printedDiagramDendShorthand_not_commute :
    let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
    let Q := matSWOnlyQuadri
    let e01 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let e10 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let printRt :
        Matrix (Fin 2) (Fin 2) ℚ → Matrix (Fin 2) (Fin 2) ℚ → Matrix (Fin 2) (Fin 2) ℚ :=
      fun X Y ↦ Q.ne X Y - Q.sw X Y
    let printLt :
        Matrix (Fin 2) (Fin 2) ℚ → Matrix (Fin 2) (Fin 2) ℚ → Matrix (Fin 2) (Fin 2) ℚ :=
      fun X Y ↦ Q.se X Y - Q.nw X Y
    let printDot :
        Matrix (Fin 2) (Fin 2) ℚ → Matrix (Fin 2) (Fin 2) ℚ → Matrix (Fin 2) (Fin 2) ℚ :=
      fun X Y ↦ printLt X Y + printRt X Y
    (printDot e01 e10 - printDot e10 e01) ≠
      (HomAlgebra.IsHomAlternative.toHomMalcevAlgebra Q.totalHomAlgebra).bracket e01 e10 ∧
      Q.toHomMDendriformAlgebra.subAdjacent =
        HomAlgebra.IsHomAlternative.toHomMalcevAlgebra Q.totalHomAlgebra := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  let Q := matSWOnlyQuadri
  let Mat2 := Matrix (Fin 2) (Fin 2) ℚ
  let e01 : Mat2 := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let e10 : Mat2 := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨fun h ↦ ?_, Q.toHomMDendriformAlgebra_subAdjacent_eq⟩
  have h00 := congrArg (fun M : Mat2 ↦ M 0 0) h
  simp only [matSWOnlyQuadri, LinearMap.zero_apply, LinearMap.mul_apply', sub_self,
    zero_sub, zero_add, HomAlgebra.IsHomAlternative.toHomMalcevAlgebra_bracket_apply,
    HomAlternativeQuadriAlgebra.totalHomAlgebra_mul_apply, add_zero, Matrix.sub_apply,
    Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] at h00
  norm_num at h00

end ShorthandCounterexamples

end Papers.arxiv_2205_11002
