module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olesia Zavarzina, "On expand-contract
   plasticity in quasi-metric spaces", arXiv:2207.11513, https://arxiv.org/abs/2207.11513.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11513.Defs

/-!
# Sufficient Conditions for Expand-Contract Plasticity in Quasi-Metric Spaces

This module formalizes the positive plasticity theorems from Section 2 (Main results) of
Olesia Zavarzina, *"On expand-contract plasticity in quasi-metric spaces"* (`arXiv:2207.11513`,
`Zavarzina_changed.tex`, lines 180--212):

* Main Theorem 2: if both $(X, d)$ and $(X, d^{-1})$ are hereditarily precompact quasi-metric
  spaces and $F : X \to X$ satisfies $d(F(p), F(q)) > d(p, q)$ for some $p, q \in X$, then there
  exist $r, s \in X$ such that $d(F(r), F(s)) < d(r, s)$ (and in particular $(X, d)$ is
  expand-contract plastic).
* Corollary 1: if $(X, d)$ is hereditarily precompact and small forward
  balls uniformly control small conjugate balls ($\forall \varepsilon > 0, \exists \delta > 0,
  d(x, y) < \delta \implies d(y, x) < \varepsilon$), then the same expand-contract property holds.
* Corollary 2: if $(X, d)$ is hereditarily precompact and $d(x, y) \le C\, d(y, x)$ for some
  constant $C > 0$, then the same expand-contract property holds.

## Main declarations

* `Papers.arxiv_2207_11513.symmetrizedMetric`: the auxiliary metric
  $d_s(x, y) = d(x, y) + d(y, x)$.
* `Papers.arxiv_2207_11513.exists_dist_lt_of_isHereditarilyPrecompact_dual`: Main Theorem 2
  (lines 180--182).
* `Papers.arxiv_2207_11513.isECSpace_of_isHereditarilyPrecompact_dual`: expand-contract
  plasticity when both $(X, d)$ and $(X, d^{-1})$ are hereditarily precompact.
* `Papers.arxiv_2207_11513.exists_dist_lt_of_smallBallSymmetry`,
  `Papers.arxiv_2207_11513.isECSpace_of_smallBallSymmetry`: Corollary 1 (,
  lines 190--196).
* `Papers.arxiv_2207_11513.exists_dist_lt_of_linearSymmetry`,
  `Papers.arxiv_2207_11513.isECSpace_of_linearSymmetry`: Corollary 2 (lines 201--203).
* `Papers.arxiv_2207_11513.OpenBijectivePlasticityQuestion`: open question on bijective
  non-contractive maps in precompact quasi-metric spaces (line 212).

## Source correspondence

* `Zavarzina_changed.tex`:
  - Section 2, Theorem (lines 180--188): `symmetrizedMetric`,
    `exists_dist_lt_of_isHereditarilyPrecompact_dual`,
    `isECSpace_of_isHereditarilyPrecompact_dual`.
  - Section 2, Corollary (, lines 190--199):
    `exists_dist_lt_of_smallBallSymmetry`, `isECSpace_of_smallBallSymmetry`.
  - Section 2, Corollary (lines 201--207):
    `exists_dist_lt_of_linearSymmetry`, `isECSpace_of_linearSymmetry`.
  - Section 2, Question (lines 210--212): `OpenBijectivePlasticityQuestion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_11513

section MainPlasticityTheorems

variable {X : Type*}

/-- The auxiliary symmetrized metric $d_s(x, y) = d(x, y) + d(y, x)$ introduced in the proof of
Main Theorem 2 (`Zavarzina_changed.tex`, line 185). -/
def symmetrizedMetric (d : X → X → ℝ) (x y : X) : ℝ :=
  Metric.symmetrizeSumDist d x y

/-- Pointwise evaluation of `symmetrizedMetric`: $d_s(x, y) = d(x, y) + d(y, x)$. -/
@[simp, grind =]
lemma symmetrizedMetric_apply (d : X → X → ℝ) (x y : X) :
    symmetrizedMetric d x y = d x y + d y x := rfl

/-- **Main Theorem 2** (`Zavarzina_changed.tex`, lines 180--182): Let $(X, d)$ and $(X, d^{-1})$
be hereditarily precompact quasi-metric spaces, and let $F : X \to X$ be a function. If there
exist points $p, q \in X$ such that $d(F(p), F(q)) > d(p, q)$, then there exist points $r, s \in X$
such that $d(F(r), F(s)) < d(r, s)$. -/
theorem exists_dist_lt_of_isHereditarilyPrecompact_dual {d : X → X → ℝ}
    (hd : IsQuasiMetric d) (hhp : IsHereditarilyPrecompact d)
    (hhp_conj : IsHereditarilyPrecompact (conjugateQuasiMetric d))
    (F : X → X) (hex : ∃ p q : X, d p q < d (F p) (F q)) :
    ∃ r s : X, d (F r) (F s) < d r s := by
  by_contra! hnc
  let _ : MetricSpace X := Metric.symmetrizeSumMetricSpace hd
  have htb : TotallyBounded (Set.univ : Set X) :=
    Metric.totallyBounded_symmetrizeSumMetricSpace hd hhp hhp_conj
  have hnc_symm : ∀ x y : X, dist x y ≤ dist (F x) (F y) := by
    intro x y
    change symmetrizedMetric d x y ≤ symmetrizedMetric d (F x) (F y)
    simp only [symmetrizedMetric_apply]
    linarith [hnc x y, hnc y x]
  have hiso : Isometry F := naimpally_piotrowski_wingler_corollary_1_2 htb F hnc_symm
  obtain ⟨p, q, hpq⟩ := hex
  have heq : symmetrizedMetric d (F p) (F q) = symmetrizedMetric d p q := hiso.dist_eq p q
  simp only [symmetrizedMetric_apply] at heq
  have hqp : d q p ≤ d (F q) (F p) := hnc q p
  linarith

/-- If both $(X, d)$ and $(X, d^{-1})$ are hereditarily precompact quasi-metric spaces, then
$(X, d)$ is expand-contract plastic (every bijective non-expansive self-map is an isometry). -/
theorem isECSpace_of_isHereditarilyPrecompact_dual {d : X → X → ℝ}
    (hd : IsQuasiMetric d) (hhp : IsHereditarilyPrecompact d)
    (hhp_conj : IsHereditarilyPrecompact (conjugateQuasiMetric d)) :
    IsECSpace d := by
  rw [isECSpace_iff_bijective_noncontractive]
  intro F _ hnc x y
  refine le_antisymm ?_ (hnc x y)
  by_contra! hgt
  obtain ⟨r, s, hrs⟩ :=
    exists_dist_lt_of_isHereditarilyPrecompact_dual hd hhp hhp_conj F ⟨x, y, hgt⟩
  exact not_lt_of_ge (hnc r s) hrs

/-- **Corollary 1** (, `Zavarzina_changed.tex`, lines 190--196): Let $(X, d)$ be
a hereditarily precompact quasi-metric space such that for every $\varepsilon > 0$ there exists
$\delta > 0$ with $d(x, y) < \delta \implies d(y, x) < \varepsilon$ for all $x, y \in X$. For any
function $F : X \to X$, if there exist $p, q \in X$ with $d(F(p), F(q)) > d(p, q)$, then there
exist $r, s \in X$ with $d(F(r), F(s)) < d(r, s)$. -/
theorem exists_dist_lt_of_smallBallSymmetry {d : X → X → ℝ}
    (hd : IsQuasiMetric d) (hhp : IsHereditarilyPrecompact d)
    (hsymm : ∀ ε > 0, ∃ δ > 0, ∀ x y : X, d x y < δ → d y x < ε)
    (F : X → X) (hex : ∃ p q : X, d p q < d (F p) (F q)) :
    ∃ r s : X, d (F r) (F s) < d r s :=
  exists_dist_lt_of_isHereditarilyPrecompact_dual hd hhp (hhp.dual_of_forall_lt_imp_lt hsymm) F hex

/-- Under the hypotheses of Corollary 1, $(X, d)$ is expand-contract plastic. -/
theorem isECSpace_of_smallBallSymmetry {d : X → X → ℝ}
    (hd : IsQuasiMetric d) (hhp : IsHereditarilyPrecompact d)
    (hsymm : ∀ ε > 0, ∃ δ > 0, ∀ x y : X, d x y < δ → d y x < ε) :
    IsECSpace d :=
  isECSpace_of_isHereditarilyPrecompact_dual hd hhp (hhp.dual_of_forall_lt_imp_lt hsymm)

/-- **Corollary 2** (`Zavarzina_changed.tex`, lines 201--203): Let $(X, d)$ be a hereditarily
precompact quasi-metric space for which there exists $C > 0$ with $d(x, y) \le C\, d(y, x)$ for
all $x, y \in X$. For any function $f : X \to X$, if there exist $p, q \in X$ with
$d(f(p), f(q)) > d(p, q)$, then there exist $r, s \in X$ with $d(f(r), f(s)) < d(r, s)$. -/
theorem exists_dist_lt_of_linearSymmetry {d : X → X → ℝ}
    (hd : IsQuasiMetric d) (hhp : IsHereditarilyPrecompact d)
    {C : ℝ} (hC : 0 < C) (hmul : ∀ x y : X, d x y ≤ C * d y x)
    (f : X → X) (hex : ∃ p q : X, d p q < d (f p) (f q)) :
    ∃ r s : X, d (f r) (f s) < d r s :=
  exists_dist_lt_of_isHereditarilyPrecompact_dual hd hhp (hhp.dual_of_le_mul hC hmul) f hex

/-- Under the hypotheses of Corollary 2, $(X, d)$ is expand-contract plastic. -/
theorem isECSpace_of_linearSymmetry {d : X → X → ℝ}
    (hd : IsQuasiMetric d) (hhp : IsHereditarilyPrecompact d)
    {C : ℝ} (hC : 0 < C) (hmul : ∀ x y : X, d x y ≤ C * d y x) :
    IsECSpace d :=
  isECSpace_of_isHereditarilyPrecompact_dual hd hhp (hhp.dual_of_le_mul hC hmul)

/-- **Open Question** (`Zavarzina_changed.tex`, line 212): Is it true that for every precompact
quasi-metric space $(X, d)$, every bijective non-contractive mapping $F : X \to X$ is an
isometry? -/
def OpenBijectivePlasticityQuestion : Prop :=
  ∀ (Y : Type) (d : Y → Y → ℝ), IsQuasiMetric d → IsPrecompact d →
    ∀ F : Y → Y, Function.Bijective F → IsNoncontractive d F → IsQuasiIsometry d F

end MainPlasticityTheorems

end Papers.arxiv_2207_11513
