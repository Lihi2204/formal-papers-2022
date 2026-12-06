module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhora Nikoghosyan, "A Note on Large Cycles
   in Graphs Around Conjectures of Bondy and Jung", arXiv:2211.16446,
   https://arxiv.org/abs/2211.16446. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDomination
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Tactic.Linarith

/-!
# Duality Equivalences and Theorems 1–8 of `arXiv:2211.16446v1`

This module formalizes all theorems and Section 4 proofs of Zhora Nikoghosyan,
*A Note on Large Cycles in Graphs Around Conjectures of Bondy and Jung* (`arXiv:2211.16446v1`):

1. **Floor-bound and duality equivalences (Section 4, Equations (1)–(9))**:
   - `min_add_one_eq_left_iff`, `min_add_one_eq_right_of_lt`, and `min_add_one_eq_right_iff`:
     characterization of $\min\{\lambda, \delta - \lambda + 1\}$ via
     $\lfloor (\delta + 1) / 2 \rfloor$ and $\lfloor (\delta + 2) / 2 \rfloor$;
   - `min_add_two_eq_left_iff`, `min_add_two_eq_right_of_lt`, and `min_add_two_eq_right_iff`:
     characterization of $\min\{\lambda, \delta - \lambda + 2\}$ via
     $\lfloor (\delta + 2) / 2 \rfloor$ and $\lfloor (\delta + 3) / 2 \rfloor$;
   - `equation1_iff_equation2`, `equation2_iff_equation3`, and `equation3_holds`: exact
     equivalences `(1) ≡ (2) ≡ (3) ⇐ Theorem 1` in the proof of Theorem 7;
   - `equation5_holds` and `equation4_holds`: steps `(5)` and `(4)` in the proof of Theorem 5;
   - `equation6_iff_equation7` and `equation7_holds`: exact equivalence `(6) ≡ (7) ⇐ Theorem 2`
     in the proof of Theorem 8;
   - `equation9_holds` and `equation8_holds`: steps `(9)` and `(8)` in the proof of Theorem 6.
2. **Theorems 1–8 (Sections 1, 2, and 4)**:
   - `theorem1_nikoghosyan` and `theorem2_nikoghosyan`: paper-level statements of Nikoghosyan
     (2009) Theorems 1 and 2;
   - `theorem7_cbar_kappa_improvement` and `theorem7_vertexConnectivity`: Theorem 7, the
     $(\overline{c}, \kappa)$-improvement of Theorem 1;
   - `theorem5_kappa_improvement` and `theorem5_vertexConnectivity`: Theorem 5, the
     $\kappa$-improvement of Theorem 1;
   - `theorem8_reverse_cbar_kappa_improvement` and `theorem8_vertexConnectivity`: Theorem 8, the
     reverse $(\overline{c}, \kappa)$-improvement of Theorem 2;
   - `theorem6_reverse_kappa_improvement` and `theorem6_vertexConnectivity`: Theorem 6, the
     reverse $\kappa$-improvement of Theorem 2;
   - `theorem3_cbar_improvement` and `theorem4_reverse_cbar_improvement`: Theorems 3 and 4 of
     Section 1, deduced directly from Theorems 7 and 8 since $\kappa \ge \lambda$ implies the
     weakened connectivity bounds.
3. **Strict $\kappa < \lambda$ improvement witnesses (under standard Lean axioms)**:
   - `strictImprovementWitnessThm5And7` (`Fin 8`: universal $K_2$ joined to two disjoint $K_3$'s,
     with $n = 8$, $\delta = 4$, $\kappa = 2 < 3 = \lambda$, satisfying every hypothesis of
     Theorems 5 and 7 while failing $\kappa \ge \lambda$);
   - `strictImprovementWitnessThm6And8` (`Fin 8`: universal $K_2$ joined to three disjoint
     $K_2$'s, with $n = 8$, $\delta = 3$, $\kappa = 2 < 3 = \lambda$, and longest cycle $C$ of
     order $6$ leaving a $K_2$ in $G - C$, satisfying every hypothesis of Theorems 6 and 8 while
     failing $\kappa \ge \lambda$).
-/

public section

namespace Papers.arxiv_2211_16446

open SimpleGraph

/-! ### 1. Floor and minimum arithmetic equivalences (Section 4) -/

section ArithmeticDuality

/-- Section 4: for $\lambda \le \delta$, $\min\{\lambda, \delta - \lambda + 1\} = \lambda$ holds
if and only if $\lambda \le \lfloor (\delta + 1) / 2 \rfloor$. -/
theorem min_add_one_eq_left_iff {lam δ : ℕ} (hlamδ : lam ≤ δ) :
    min lam (δ - lam + 1) = lam ↔ lam ≤ (δ + 1) / 2 := by
  rw [min_eq_left_iff]
  omega

/-- Section 4: in the complementary regime $\delta - \lambda + 1 < \lambda$, one has
$\min\{\lambda, \delta - \lambda + 1\} = \delta - \lambda + 1$,
$\delta - \lambda \le \lambda - 1$, and $\lfloor (\delta + 2) / 2 \rfloor \le \lambda$. -/
theorem min_add_one_eq_right_of_lt {lam δ : ℕ} (hlt : δ - lam + 1 < lam) :
    (δ + 2) / 2 ≤ lam ∧ δ - lam ≤ lam - 1 ∧ min lam (δ - lam + 1) = δ - lam + 1 :=
  ⟨by omega, by omega, Nat.min_eq_right (Nat.le_of_lt hlt)⟩

/-- Section 4: $\lfloor (\delta + 2) / 2 \rfloor \le \lambda$ holds if and only if
$\delta - \lambda \le \lambda - 1$ and
$\min\{\lambda, \delta - \lambda + 1\} = \delta - \lambda + 1$. -/
theorem min_add_one_eq_right_iff {lam δ : ℕ} :
    (δ + 2) / 2 ≤ lam ↔
      δ - lam ≤ lam - 1 ∧ min lam (δ - lam + 1) = δ - lam + 1 := by
  constructor
  · intro hdiv
    have hle : δ - lam + 1 ≤ lam := by omega
    exact ⟨by omega, Nat.min_eq_right hle⟩
  · intro h
    have hle : δ - lam + 1 ≤ lam := min_eq_right_iff.mp h.2
    omega

/-- Section 4: for $\lambda \le \delta$, $\min\{\lambda, \delta - \lambda + 2\} = \lambda$ holds
if and only if $\lambda \le \lfloor (\delta + 2) / 2 \rfloor$. -/
theorem min_add_two_eq_left_iff {lam δ : ℕ} (hlamδ : lam ≤ δ) :
    min lam (δ - lam + 2) = lam ↔ lam ≤ (δ + 2) / 2 := by
  rw [min_eq_left_iff]
  omega

/-- Section 4: in the complementary regime $\delta - \lambda + 2 < \lambda$, one has
$\min\{\lambda, \delta - \lambda + 2\} = \delta - \lambda + 2$,
$\delta - \lambda + 2 \le \lambda$, and $\lfloor (\delta + 3) / 2 \rfloor \le \lambda$. -/
theorem min_add_two_eq_right_of_lt {lam δ : ℕ} (hlt : δ - lam + 2 < lam) :
    (δ + 3) / 2 ≤ lam ∧ δ - lam + 2 ≤ lam ∧ min lam (δ - lam + 2) = δ - lam + 2 :=
  ⟨by omega, by omega, Nat.min_eq_right (Nat.le_of_lt hlt)⟩

/-- Section 4: for $\lambda \le \delta$, $\lfloor (\delta + 3) / 2 \rfloor \le \lambda$ holds
if and only if $\delta - \lambda + 2 \le \lambda$ and
$\min\{\lambda, \delta - \lambda + 2\} = \delta - \lambda + 2$. -/
theorem min_add_two_eq_right_iff {lam δ : ℕ} (hlamδ : lam ≤ δ) :
    (δ + 3) / 2 ≤ lam ↔
      δ - lam + 2 ≤ lam ∧ min lam (δ - lam + 2) = δ - lam + 2 := by
  constructor
  · intro hdiv
    have hle : δ - lam + 2 ≤ lam := by omega
    exact ⟨hle, Nat.min_eq_right hle⟩
  · intro h
    have hle : δ - lam + 2 ≤ lam := h.1
    have hmin : δ - lam + 2 ≤ lam := min_eq_right_iff.mp h.2
    omega

/-- Under the duality substitution $\mu = \delta - \lambda + 1$ for $1 \le \lambda \le \delta$,
the degree inequality $\delta \ge \frac{n + 2}{\delta - \mu + 2} + \delta - \mu - 1$ in Equation (2)
is identically $\delta \ge \frac{n + 2}{\lambda + 1} + \lambda - 2$ and is equivalent to
$\delta \ge \frac{n + 2}{\mu + 1} + \mu - 2$ in Equation (3). -/
theorem degree_bound_equation2_iff_equation3 {n δ lam : ℕ} (hlam1 : 1 ≤ lam) (hlamδ : lam ≤ δ) :
    let mu := δ - lam + 1
    ((n : ℝ) + 2) / (((δ - mu + 2 : ℕ) : ℝ)) + ((δ - mu : ℕ) : ℝ) - 1 ≤ (δ : ℝ) ↔
      ((n : ℝ) + 2) / ((mu : ℝ) + 1) + (mu : ℝ) - 2 ≤ (δ : ℝ) := by
  intro mu
  have h1 : δ - mu + 2 = lam + 1 := by omega
  have hsub : δ - mu = lam - 1 := by omega
  have hcast1 : (((δ - mu + 2 : ℕ) : ℝ)) = (lam : ℝ) + 1 := by
    rw [h1, Nat.cast_add, Nat.cast_one]
  have hlhs : ((n : ℝ) + 2) / (((δ - mu + 2 : ℕ) : ℝ)) + ((δ - mu : ℕ) : ℝ) - 1 =
      ((n : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 := by
    rw [hcast1, hsub, Nat.cast_sub hlam1]
    ring
  rw [hlhs]
  exact PaperLib.SimpleGraph.minDegree_duality_iff hlam1 hlamδ

end ArithmeticDuality

/-! ### 2. Cited Nikoghosyan (2009) Theorems 1 and 2 (Section 1) -/

section CitedTheorems1And2

universe u

/-- **Theorem 1** (Nikoghosyan 2009, $(\delta, \overline{c})$-version): let $C$ be a longest
extended cycle in a $\lambda$-connected ($1 \le \lambda \le \delta$) finite simple graph $G$ of
order $n$. If $\delta \ge \frac{n + 2}{\lambda + 1} + \lambda - 2$, then
$\overline{c} \le \lambda - 1$. -/
theorem theorem1_nikoghosyan
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected lam)
    (hδ : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).extCircumference ≤ lam - 1 :=
  PaperLib.SimpleGraph.ExtCycle.IsLongest.extCircumference_delete_le_of_isVertexConnected
    hlam hlam_le hconn hδ hC

/-- **Theorem 2** (Nikoghosyan 2009, reverse $(\delta, \overline{c})$-version): let $C$ be a
longest extended cycle in a $\lambda$-connected ($1 \le \lambda \le \delta$) finite simple graph
$G$. If $\overline{c} \ge \lambda - 1$, then $c \ge \lambda(\delta - \lambda + 2)$. -/
theorem theorem2_nikoghosyan
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected lam)
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hcbar : lam - 1 ≤ (G.induce C.vertsᶜ).extCircumference) :
    lam * (G.minDegree - lam + 2) ≤ C.order :=
  PaperLib.SimpleGraph.ExtCycle.IsLongest.mul_le_order_of_isVertexConnected
    hlam hlam_le hconn hC hcbar

end CitedTheorems1And2

/-! ### 3. Section 4 Equations (1)–(9) and Proofs of Theorems 7, 5, 8, 6, 3, 4 -/

section MainTheorems

universe u

/-- Statement of **Equation (1)** in the proof of Theorem 7 (for fixed graph $G$ and
$\lambda \in \{\lfloor (\delta + 2) / 2 \rfloor, \dots, \delta\}$). -/
def Equation1Prop {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℕ) : Prop :=
  G.IsVertexConnected ((G.minDegree - lam + 1 : ℕ) : ℕ∞) →
    ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ) →
    ∀ C : G.ExtCycle, C.IsLongest →
      (G.induce C.vertsᶜ).extCircumference ≤ G.minDegree - lam

/-- Statement of **Equation (2)** in the proof of Theorem 7 under $\mu = \delta - \lambda + 1$. -/
def Equation2Prop {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (mu : ℕ) : Prop :=
  G.IsVertexConnected (mu : ℕ∞) →
    ((Fintype.card V : ℝ) + 2) / (((G.minDegree - mu + 2 : ℕ) : ℝ)) +
      ((G.minDegree - mu : ℕ) : ℝ) - 1 ≤ (G.minDegree : ℝ) →
    ∀ C : G.ExtCycle, C.IsLongest →
      (G.induce C.vertsᶜ).extCircumference ≤ mu - 1

/-- Statement of **Equation (3)** in the proof of Theorem 7. -/
def Equation3Prop {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (mu : ℕ) : Prop :=
  G.IsVertexConnected (mu : ℕ∞) →
    ((Fintype.card V : ℝ) + 2) / ((mu : ℝ) + 1) + (mu : ℝ) - 2 ≤ (G.minDegree : ℝ) →
    ∀ C : G.ExtCycle, C.IsLongest →
      (G.induce C.vertsᶜ).extCircumference ≤ mu - 1

/-- **Section 4, `(1) ≡ (2)`**: under $\mu = \delta - \lambda + 1$ with $1 \le \lambda \le \delta$,
Equation (1) at $\lambda$ is equivalent to Equation (2) at $\mu$. -/
theorem equation1_iff_equation2
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℕ} (hlam1 : 1 ≤ lam) (hlamδ : lam ≤ G.minDegree) :
    Equation1Prop G lam ↔ Equation2Prop G (G.minDegree - lam + 1) := by
  unfold Equation1Prop Equation2Prop
  set δ := G.minDegree
  set mu := δ - lam + 1
  have h1 : δ - mu + 2 = lam + 1 := by omega
  have hsub : δ - mu = lam - 1 := by omega
  have hcast1 : (((δ - mu + 2 : ℕ) : ℝ)) = (lam : ℝ) + 1 := by
    rw [h1, Nat.cast_add, Nat.cast_one]
  have hlhs : ((Fintype.card V : ℝ) + 2) / (((δ - mu + 2 : ℕ) : ℝ)) +
      ((δ - mu : ℕ) : ℝ) - 1 =
      ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 := by
    rw [hcast1, hsub, Nat.cast_sub hlam1]
    ring
  have h3 : mu - 1 = δ - lam := by omega
  rw [hlhs, h3]

/-- **Section 4, `(2) ≡ (3)`**: for $1 \le \mu \le \delta$, Equation (2) at $\mu$ is equivalent to
Equation (3) at $\mu$. -/
theorem equation2_iff_equation3
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {mu : ℕ} (hmu1 : 1 ≤ mu) (hmuδ : mu ≤ G.minDegree) :
    Equation2Prop G mu ↔ Equation3Prop G mu := by
  unfold Equation2Prop Equation3Prop
  set δ := G.minDegree
  set lam := δ - mu + 1
  have hlam1 : 1 ≤ lam := by omega
  have hlamδ : lam ≤ δ := by omega
  have hmu_eq : mu = δ - lam + 1 := by omega
  rw [hmu_eq]
  have hdeg := degree_bound_equation2_iff_equation3 (n := Fintype.card V) hlam1 hlamδ
  dsimp only at hdeg
  rw [hdeg]

/-- **Section 4, `(3) ⇐ Theorem 1`**: Equation (3) holds for every $1 \le \mu \le \delta$ by
Theorem 1. -/
theorem equation3_holds
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {mu : ℕ} (hmu1 : 1 ≤ mu) (hmuδ : mu ≤ G.minDegree) :
    Equation3Prop G mu :=
  fun hconn hδ _ hC ↦ theorem1_nikoghosyan hmu1 hmuδ hconn hδ hC

/-- **Section 4, Equation (1)** holds for every $1 \le \lambda \le \delta$ via the chain
`(1) ≡ (2) ≡ (3) ⇐ Theorem 1`. -/
theorem equation1_holds
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℕ} (hlam1 : 1 ≤ lam) (hlamδ : lam ≤ G.minDegree) :
    Equation1Prop G lam := by
  have hmu1 : 1 ≤ G.minDegree - lam + 1 := by omega
  have hmuδ : G.minDegree - lam + 1 ≤ G.minDegree := by omega
  exact (equation1_iff_equation2 G hlam1 hlamδ).mpr
    ((equation2_iff_equation3 G hmu1 hmuδ).mpr (equation3_holds G hmu1 hmuδ))

/-- **Theorem 7** ($(\delta, \overline{c})$-version, $(\overline{c}, \kappa)$-improvement): let $C$
be a longest extended cycle in a finite simple graph $G$ of order $n$, and let $\lambda$ be a
positive integer with $1 \le \lambda \le \delta$. If $G$ is
$\min\{\lambda, \delta - \lambda + 1\}$-connected and
$\delta \ge \frac{n + 2}{\lambda + 1} + \lambda - 2$, then
$\overline{c} \le \min\{\lambda - 1, \delta - \lambda\}$. -/
theorem theorem7_cbar_kappa_improvement
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞))
    (hδ : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).extCircumference ≤ min (lam - 1) (G.minDegree - lam) := by
  by_cases hle : lam ≤ G.minDegree - lam + 1
  · have hmin_conn : min lam (G.minDegree - lam + 1) = lam := Nat.min_eq_left hle
    have hmin_out : min (lam - 1) (G.minDegree - lam) = lam - 1 := by omega
    rw [hmin_conn] at hconn
    rw [hmin_out]
    exact theorem1_nikoghosyan hlam hlam_le hconn hδ hC
  · have hmin_conn : min lam (G.minDegree - lam + 1) = G.minDegree - lam + 1 :=
      Nat.min_eq_right (by omega)
    have hmin_out : min (lam - 1) (G.minDegree - lam) = G.minDegree - lam := by omega
    rw [hmin_conn] at hconn
    rw [hmin_out]
    exact equation1_holds G hlam hlam_le hconn hδ C hC

/-- Numerical vertex-connectivity (`κ ≥ min{λ, δ - λ + 1}`) form of **Theorem 7**. -/
theorem theorem7_vertexConnectivity
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hκ : ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞) ≤ G.vertexConnectivity)
    (hδ : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).extCircumference ≤ min (lam - 1) (G.minDegree - lam) := by
  have : Nonempty V := (nontrivial_of_one_le_minDegree (hlam.trans hlam_le)).to_nonempty
  have hconn : G.IsVertexConnected ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞) :=
    (isVertexConnected_iff_le_vertexConnectivity _).mpr hκ
  exact theorem7_cbar_kappa_improvement hlam hlam_le hconn hδ hC

/-- **Section 4, Equation (5)** in the proof of Theorem 5: deduced from Theorem 7 when
$\lambda \ge \lfloor (\delta + 2) / 2 \rfloor$ ($\delta - \lambda \le \lambda - 1$). -/
theorem equation5_holds
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hhigh : G.minDegree - lam ≤ lam - 1)
    (hconn : G.IsVertexConnected ((G.minDegree - lam + 1 : ℕ) : ℕ∞))
    (hδ : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).extCircumference ≤ G.minDegree - lam := by
  have hmin_conn : min lam (G.minDegree - lam + 1) = G.minDegree - lam + 1 :=
    Nat.min_eq_right (by omega)
  have hconn' : G.IsVertexConnected ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞) := by
    rwa [hmin_conn]
  have h7 := theorem7_cbar_kappa_improvement hlam hlam_le hconn' hδ hC
  have hmin_out : min (lam - 1) (G.minDegree - lam) = G.minDegree - lam := Nat.min_eq_right hhigh
  rwa [hmin_out] at h7

/-- **Section 4, Equation (4)** in the proof of Theorem 5: weakening
$\overline{c} \le \delta - \lambda$ in Equation (5) using $\delta - \lambda \le \lambda - 1$. -/
theorem equation4_holds
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hhigh : G.minDegree - lam ≤ lam - 1)
    (hconn : G.IsVertexConnected ((G.minDegree - lam + 1 : ℕ) : ℕ∞))
    (hδ : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).extCircumference ≤ lam - 1 :=
  (equation5_holds hlam hlam_le hhigh hconn hδ hC).trans hhigh

/-- **Theorem 5** ($(\delta, \overline{c})$-version, $\kappa$-improvement): let $C$ be a longest
extended cycle in a finite simple graph $G$ of order $n$, and let $\lambda$ be a positive integer
with $1 \le \lambda \le \delta$. If $G$ is $\min\{\lambda, \delta - \lambda + 1\}$-connected and
$\delta \ge \frac{n + 2}{\lambda + 1} + \lambda - 2$, then $\overline{c} \le \lambda - 1$ (so $C$
is a $\mathrm{CD}_\lambda$-cycle). -/
theorem theorem5_kappa_improvement
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞))
    (hδ : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).extCircumference ≤ lam - 1 := by
  by_cases hle : lam ≤ G.minDegree - lam + 1
  · have hmin_conn : min lam (G.minDegree - lam + 1) = lam := Nat.min_eq_left hle
    rw [hmin_conn] at hconn
    exact theorem1_nikoghosyan hlam hlam_le hconn hδ hC
  · have hmin_conn : min lam (G.minDegree - lam + 1) = G.minDegree - lam + 1 :=
      Nat.min_eq_right (by omega)
    have hhigh : G.minDegree - lam ≤ lam - 1 := by omega
    rw [hmin_conn] at hconn
    exact equation4_holds hlam hlam_le hhigh hconn hδ hC

/-- Numerical vertex-connectivity (`κ ≥ min{λ, δ - λ + 1}`) form of **Theorem 5**. -/
theorem theorem5_vertexConnectivity
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hκ : ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞) ≤ G.vertexConnectivity)
    (hδ : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).extCircumference ≤ lam - 1 := by
  have : Nonempty V := (nontrivial_of_one_le_minDegree (hlam.trans hlam_le)).to_nonempty
  have hconn : G.IsVertexConnected ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞) :=
    (isVertexConnected_iff_le_vertexConnectivity _).mpr hκ
  exact theorem5_kappa_improvement hlam hlam_le hconn hδ hC

/-- $\mathrm{CD}_\lambda$-cycle corollary of **Theorem 5**. -/
theorem theorem5_isCDCycle
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞))
    (hδ : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    C.IsCDCycle lam :=
  (C.isCDCycle_iff_extCircumference_delete_le hlam).mpr
    (theorem5_kappa_improvement hlam hlam_le hconn hδ hC)

/-- Statement of **Equation (6)** in the proof of Theorem 8 (for fixed graph $G$ and
$\lambda \in \{\lfloor (\delta + 3) / 2 \rfloor, \dots, \delta\}$). -/
def Equation6Prop {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℕ) : Prop :=
  G.IsVertexConnected ((G.minDegree - lam + 2 : ℕ) : ℕ∞) →
    ∀ C : G.ExtCycle, C.IsLongest →
      G.minDegree - lam + 1 ≤ (G.induce C.vertsᶜ).extCircumference →
      lam * (G.minDegree - lam + 2) ≤ C.order

/-- Statement of **Equation (7)** in the proof of Theorem 8 under $\mu = \delta - \lambda + 2$. -/
def Equation7Prop {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (mu : ℕ) : Prop :=
  G.IsVertexConnected (mu : ℕ∞) →
    ∀ C : G.ExtCycle, C.IsLongest →
      mu - 1 ≤ (G.induce C.vertsᶜ).extCircumference →
      mu * (G.minDegree - mu + 2) ≤ C.order

/-- **Section 4, `(6) ≡ (7)`**: under $\mu = \delta - \lambda + 2$ with $2 \le \lambda \le \delta$,
Equation (6) at $\lambda$ is equivalent to Equation (7) at $\mu$. -/
theorem equation6_iff_equation7
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℕ} (hlam2 : 2 ≤ lam) (hlamδ : lam ≤ G.minDegree) :
    Equation6Prop G lam ↔ Equation7Prop G (G.minDegree - lam + 2) := by
  unfold Equation6Prop Equation7Prop
  set δ := G.minDegree
  set mu := δ - lam + 2
  have h1 : mu - 1 = δ - lam + 1 := by omega
  have h2 : δ - mu + 2 = lam := by omega
  rw [h1, h2, mul_comm lam mu]

/-- **Section 4, `(7) ⇐ Theorem 2`**: Equation (7) holds for every $1 \le \mu \le \delta$ by
Theorem 2. -/
theorem equation7_holds
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {mu : ℕ} (hmu1 : 1 ≤ mu) (hmuδ : mu ≤ G.minDegree) :
    Equation7Prop G mu :=
  fun hconn _ hC hcbar ↦ theorem2_nikoghosyan hmu1 hmuδ hconn hC hcbar

/-- **Section 4, Equation (6)** holds for every $2 \le \lambda \le \delta$ via the chain
`(6) ≡ (7) ⇐ Theorem 2`. -/
theorem equation6_holds
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℕ} (hlam2 : 2 ≤ lam) (hlamδ : lam ≤ G.minDegree) :
    Equation6Prop G lam := by
  have hmu1 : 1 ≤ G.minDegree - lam + 2 := by omega
  have hmuδ : G.minDegree - lam + 2 ≤ G.minDegree := by omega
  exact (equation6_iff_equation7 G hlam2 hlamδ).mpr (equation7_holds G hmu1 hmuδ)

/-- **Theorem 8** (reverse $(\delta, \overline{c})$-version, $(\overline{c}, \kappa)$-improvement):
let $C$ be a longest extended cycle in a finite simple graph $G$, and let $\lambda$ be a positive
integer with $1 \le \lambda \le \delta$. If $G$ is
$\min\{\lambda, \delta - \lambda + 2\}$-connected and
$\overline{c} \ge \min\{\lambda - 1, \delta - \lambda + 1\}$, then
$c \ge \lambda(\delta - \lambda + 2)$. -/
theorem theorem8_reverse_cbar_kappa_improvement
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected ((min lam (G.minDegree - lam + 2) : ℕ) : ℕ∞))
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hcbar : min (lam - 1) (G.minDegree - lam + 1) ≤ (G.induce C.vertsᶜ).extCircumference) :
    lam * (G.minDegree - lam + 2) ≤ C.order := by
  rcases eq_or_lt_of_le hlam with rfl | hlam2
  · exact PaperLib.SimpleGraph.ExtCycle.IsLongest.minDegree_add_one_le_order_of_one hlam_le hC
  · by_cases hle : lam ≤ G.minDegree - lam + 2
    · have hmin_conn : min lam (G.minDegree - lam + 2) = lam := Nat.min_eq_left hle
      have hmin_cbar : min (lam - 1) (G.minDegree - lam + 1) = lam - 1 := by omega
      rw [hmin_conn] at hconn
      rw [hmin_cbar] at hcbar
      exact theorem2_nikoghosyan (by omega) hlam_le hconn hC hcbar
    · have hmin_conn : min lam (G.minDegree - lam + 2) = G.minDegree - lam + 2 :=
        Nat.min_eq_right (by omega)
      have hmin_cbar : min (lam - 1) (G.minDegree - lam + 1) = G.minDegree - lam + 1 := by omega
      rw [hmin_conn] at hconn
      rw [hmin_cbar] at hcbar
      exact equation6_holds G hlam2 hlam_le hconn C hC hcbar

/-- Numerical vertex-connectivity (`κ ≥ min{λ, δ - λ + 2}`) form of **Theorem 8**. -/
theorem theorem8_vertexConnectivity
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hκ : ((min lam (G.minDegree - lam + 2) : ℕ) : ℕ∞) ≤ G.vertexConnectivity)
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hcbar : min (lam - 1) (G.minDegree - lam + 1) ≤ (G.induce C.vertsᶜ).extCircumference) :
    lam * (G.minDegree - lam + 2) ≤ C.order := by
  have : Nonempty V := (nontrivial_of_one_le_minDegree (hlam.trans hlam_le)).to_nonempty
  have hconn : G.IsVertexConnected ((min lam (G.minDegree - lam + 2) : ℕ) : ℕ∞) :=
    (isVertexConnected_iff_le_vertexConnectivity _).mpr hκ
  exact theorem8_reverse_cbar_kappa_improvement hlam hlam_le hconn hC hcbar

/-- **Section 4, Equation (9)** in the proof of Theorem 6: deduced from Theorem 8 when
$\lambda \ge \delta - \lambda + 2$. -/
theorem equation9_holds
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam2 : 2 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hhigh : G.minDegree - lam + 2 ≤ lam)
    (hconn : G.IsVertexConnected ((G.minDegree - lam + 2 : ℕ) : ℕ∞))
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hcbar : G.minDegree - lam + 1 ≤ (G.induce C.vertsᶜ).extCircumference) :
    lam * (G.minDegree - lam + 2) ≤ C.order := by
  have hmin_conn : min lam (G.minDegree - lam + 2) = G.minDegree - lam + 2 :=
    Nat.min_eq_right hhigh
  have hmin_cbar : min (lam - 1) (G.minDegree - lam + 1) = G.minDegree - lam + 1 := by omega
  have hconn' : G.IsVertexConnected ((min lam (G.minDegree - lam + 2) : ℕ) : ℕ∞) := by
    rwa [hmin_conn]
  have hcbar' : min (lam - 1) (G.minDegree - lam + 1) ≤
      (G.induce C.vertsᶜ).extCircumference := by
    rwa [hmin_cbar]
  exact theorem8_reverse_cbar_kappa_improvement (by omega) hlam_le hconn' hC hcbar'

/-- **Section 4, Equation (8)** in the proof of Theorem 6: strengthening the hypothesis
$\overline{c} \ge \delta - \lambda + 1$ in Equation (9) to $\overline{c} \ge \lambda - 1$ using
$\lambda \ge \delta - \lambda + 2$. -/
theorem equation8_holds
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam2 : 2 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hhigh : G.minDegree - lam + 2 ≤ lam)
    (hconn : G.IsVertexConnected ((G.minDegree - lam + 2 : ℕ) : ℕ∞))
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hcbar : lam - 1 ≤ (G.induce C.vertsᶜ).extCircumference) :
    lam * (G.minDegree - lam + 2) ≤ C.order := by
  have hcbar' : G.minDegree - lam + 1 ≤ (G.induce C.vertsᶜ).extCircumference := by omega
  exact equation9_holds hlam2 hlam_le hhigh hconn hC hcbar'

/-- **Theorem 6** (reverse $(\delta, \overline{c})$-version, $\kappa$-improvement): let $C$ be a
longest extended cycle in a finite simple graph $G$, and let $\lambda$ be a positive integer with
$1 \le \lambda \le \delta$. If $G$ is $\min\{\lambda, \delta - \lambda + 2\}$-connected and
$\overline{c} \ge \lambda - 1$, then $c \ge \lambda(\delta - \lambda + 2)$. -/
theorem theorem6_reverse_kappa_improvement
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected ((min lam (G.minDegree - lam + 2) : ℕ) : ℕ∞))
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hcbar : lam - 1 ≤ (G.induce C.vertsᶜ).extCircumference) :
    lam * (G.minDegree - lam + 2) ≤ C.order := by
  rcases eq_or_lt_of_le hlam with rfl | hlam2
  · exact PaperLib.SimpleGraph.ExtCycle.IsLongest.minDegree_add_one_le_order_of_one hlam_le hC
  · by_cases hle : lam ≤ G.minDegree - lam + 2
    · have hmin_conn : min lam (G.minDegree - lam + 2) = lam := Nat.min_eq_left hle
      rw [hmin_conn] at hconn
      exact theorem2_nikoghosyan (by omega) hlam_le hconn hC hcbar
    · have hmin_conn : min lam (G.minDegree - lam + 2) = G.minDegree - lam + 2 :=
        Nat.min_eq_right (by omega)
      have hhigh : G.minDegree - lam + 2 ≤ lam := by omega
      rw [hmin_conn] at hconn
      exact equation8_holds hlam2 hlam_le hhigh hconn hC hcbar

/-- Numerical vertex-connectivity (`κ ≥ min{λ, δ - λ + 2}`) form of **Theorem 6**. -/
theorem theorem6_vertexConnectivity
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hκ : ((min lam (G.minDegree - lam + 2) : ℕ) : ℕ∞) ≤ G.vertexConnectivity)
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hcbar : lam - 1 ≤ (G.induce C.vertsᶜ).extCircumference) :
    lam * (G.minDegree - lam + 2) ≤ C.order := by
  have : Nonempty V := (nontrivial_of_one_le_minDegree (hlam.trans hlam_le)).to_nonempty
  have hconn : G.IsVertexConnected ((min lam (G.minDegree - lam + 2) : ℕ) : ℕ∞) :=
    (isVertexConnected_iff_le_vertexConnectivity _).mpr hκ
  exact theorem6_reverse_kappa_improvement hlam hlam_le hconn hC hcbar

private lemma isVertexConnected_of_le
    {V : Type u} {G : SimpleGraph V} {k m : ℕ∞} (hkm : k ≤ m)
    (hconn : G.IsVertexConnected m) : G.IsVertexConnected k := by
  rw [isVertexConnected_iff] at hconn ⊢
  exact ⟨(add_le_add_left hkm 1).trans hconn.1, fun {s} hs ↦ hconn.2 (hs.trans_le hkm)⟩

/-- **Theorem 3** (Nikoghosyan 2009, $(\delta, \overline{c})$-version, $\overline{c}$-improvement):
let $C$ be a longest extended cycle in a $\lambda$-connected ($1 \le \lambda \le \delta$) finite
simple graph $G$ of order $n$. If $\delta \ge \frac{n + 2}{\lambda + 1} + \lambda - 2$, then
$\overline{c} \le \min\{\lambda - 1, \delta - \lambda\}$.

Proved as an immediate specialization of Theorem 7 since $\lambda$-connectivity implies
$\min\{\lambda, \delta - \lambda + 1\}$-connectivity. -/
theorem theorem3_cbar_improvement
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected (lam : ℕ∞))
    (hδ : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).extCircumference ≤ min (lam - 1) (G.minDegree - lam) :=
  theorem7_cbar_kappa_improvement hlam hlam_le
    (isVertexConnected_of_le (Nat.cast_le.mpr (Nat.min_le_left _ _)) hconn) hδ hC

/-- **Theorem 4** (Nikoghosyan 2009, reverse $(\delta, \overline{c})$-version,
$\overline{c}$-improvement): let $C$ be a longest extended cycle in a $\lambda$-connected
($1 \le \lambda \le \delta$) finite simple graph $G$. If
$\overline{c} \ge \min\{\lambda - 1, \delta - \lambda + 1\}$, then
$c \ge \lambda(\delta - \lambda + 2)$.

Proved as an immediate specialization of Theorem 8 since $\lambda$-connectivity implies
$\min\{\lambda, \delta - \lambda + 2\}$-connectivity. -/
theorem theorem4_reverse_cbar_improvement
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected (lam : ℕ∞))
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hcbar : min (lam - 1) (G.minDegree - lam + 1) ≤ (G.induce C.vertsᶜ).extCircumference) :
    lam * (G.minDegree - lam + 2) ≤ C.order :=
  theorem8_reverse_cbar_kappa_improvement hlam hlam_le
    (isVertexConnected_of_le (Nat.cast_le.mpr (Nat.min_le_left _ _)) hconn) hC hcbar

end MainTheorems

/-! ### 4. Genuine strict-improvement witnesses (`κ < λ`) under standard Lean axioms -/

section StrictImprovementWitnesses

/-- `Fin 8` graph obtained by joining a universal $K_2 = \{0, 1\}$ to two disjoint triangles
$\{2, 3, 4\}$ and $\{5, 6, 7\}$: $n = 8$, $\delta = 4$, $\kappa = 2$. -/
def twoTrianglesOverK2 : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧
    (u.val < 2 ∨ v.val < 2 ∨
      (2 ≤ u.val ∧ u.val ≤ 4 ∧ 2 ≤ v.val ∧ v.val ≤ 4) ∨
      (5 ≤ u.val ∧ 5 ≤ v.val))
  symm.symm _ _ h := ⟨h.1.symm, by
    rcases h.2 with h1 | h2 | ⟨a, b, c, d⟩ | ⟨a, b⟩
    · exact .inr (.inl h1)
    · exact .inl h2
    · exact .inr (.inr (.inl ⟨c, d, a, b⟩))
    · exact .inr (.inr (.inr ⟨b, a⟩))⟩
  loopless.irrefl _ h := h.1 rfl

/-- Decidable adjacency instance for `twoTrianglesOverK2`. -/
scoped instance instDecidableRelTwoTrianglesOverK2 : DecidableRel twoTrianglesOverK2.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧
    (u.val < 2 ∨ v.val < 2 ∨
      (2 ≤ u.val ∧ u.val ≤ 4 ∧ 2 ≤ v.val ∧ v.val ≤ 4) ∨
      (5 ≤ u.val ∧ 5 ≤ v.val))))

private lemma twoTrianglesOverK2_minDegree : twoTrianglesOverK2.minDegree = 4 := by
  have hle : 4 ≤ twoTrianglesOverK2.minDegree := by decide
  have hdeg2 : twoTrianglesOverK2.degree 2 = 4 := by decide
  exact le_antisymm (hdeg2 ▸ twoTrianglesOverK2.minDegree_le_degree 2) hle

private lemma twoTrianglesOverK2_isVertexConnected_two :
    twoTrianglesOverK2.IsVertexConnected 2 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun {s} hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  · have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hs)
    have ⟨hub, hhub_lt, hhub_not⟩ : ∃ u : Fin 8, u.val < 2 ∧ u ∉ s := by
      by_cases h0 : (0 : Fin 8) ∉ s
      · exact ⟨0, by decide, h0⟩
      · push Not at h0
        exact ⟨1, by decide, fun h1 ↦ absurd (hsub h0 h1) (by decide)⟩
    have hreach : ∀ (x : ↑(sᶜ : Set (Fin 8))),
        (twoTrianglesOverK2.induce sᶜ).Reachable x ⟨hub, hhub_not⟩ := by
      rintro ⟨x, hx⟩
      by_cases hxh : x = hub
      · subst hxh; exact .refl _
      · have hadj : (twoTrianglesOverK2.induce sᶜ).Adj ⟨x, hx⟩ ⟨hub, hhub_not⟩ :=
          induce_adj.mpr ⟨hxh, Or.inr (Or.inl hhub_lt)⟩
        exact hadj.reachable
    exact fun x y ↦ (hreach x).trans (hreach y).symm

private lemma twoTrianglesOverK2_not_isVertexConnected_three :
    ¬ twoTrianglesOverK2.IsVertexConnected 3 := by
  intro hconn
  let s : Set (Fin 8) := {0, 1}
  have hs : s.encard < 3 := by
    have hfin : s = (({0, 1} : Finset (Fin 8)) : Set (Fin 8)) := by simp [s]
    rw [hfin, Set.encard_coe_eq_coe_finsetCard]
    decide
  have hpre := (isVertexConnected_iff.mp hconn).2 hs
  have h2 : (2 : Fin 8) ∈ sᶜ := by simp [s]
  have h5 : (5 : Fin 8) ∈ sᶜ := by simp [s]
  obtain ⟨w⟩ := hpre ⟨2, h2⟩ ⟨5, h5⟩
  have hwalk : ∀ {a b : ↑sᶜ} (_ : (twoTrianglesOverK2.induce sᶜ).Walk a b),
      a.1.val ≤ 4 → b.1.val ≤ 4 := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      apply ih
      have hxy' : twoTrianglesOverK2.Adj x.1 y.1 := induce_adj.mp hxy
      have hx_mem : x.1 ∉ s := x.2
      have hy_mem : y.1 ∉ s := y.2
      have hx0 : x.1.val ≠ 0 := Fin.val_ne_of_ne (fun h : x.1 = 0 ↦ hx_mem (by simp [s, h]))
      have hx1 : x.1.val ≠ 1 := Fin.val_ne_of_ne (fun h : x.1 = 1 ↦ hx_mem (by simp [s, h]))
      have hy0 : y.1.val ≠ 0 := Fin.val_ne_of_ne (fun h : y.1 = 0 ↦ hy_mem (by simp [s, h]))
      have hy1 : y.1.val ≠ 1 := Fin.val_ne_of_ne (fun h : y.1 = 1 ↦ hy_mem (by simp [s, h]))
      rcases hxy'.2 with h1 | h2 | ⟨_, _, _, hy4⟩ | ⟨hx5, _⟩ <;> omega
  have h2_le : (⟨2, h2⟩ : ↑sᶜ).1.val ≤ 4 := by change (2 : ℕ) ≤ 4; omega
  have h5_le := hwalk w h2_le
  change (5 : ℕ) ≤ 4 at h5_le
  omega

/-- **Non-vacuity and strict-improvement witness for Theorems 5 and 7 (under standard Lean
axioms)**: at $\lambda = 3$, `twoTrianglesOverK2` ($n = 8$, $\delta = 4$, $\kappa = 2$) satisfies
$1 \le \lambda \le \delta$, $\kappa \ge \min\{\lambda, \delta - \lambda + 1\} = 2$, and
$\delta = 4 \ge \frac{8 + 2}{3 + 1} + 3 - 2 = 3.5$, while strictly failing $\kappa \ge \lambda$
(so Nikoghosyan's 2009 Theorems 1 and 3 do not apply directly). -/
theorem strictImprovementWitnessThm5And7 :
    1 ≤ (3 : ℕ) ∧
      3 ≤ twoTrianglesOverK2.minDegree ∧
      twoTrianglesOverK2.IsVertexConnected
        ((min 3 (twoTrianglesOverK2.minDegree - 3 + 1) : ℕ) : ℕ∞) ∧
      ((Fintype.card (Fin 8) : ℝ) + 2) / ((3 : ℝ) + 1) + (3 : ℝ) - 2 ≤
        (twoTrianglesOverK2.minDegree : ℝ) ∧
      ¬ twoTrianglesOverK2.IsVertexConnected 3 := by
  refine ⟨by omega, ?_, ?_, ?_, twoTrianglesOverK2_not_isVertexConnected_three⟩
  · rw [twoTrianglesOverK2_minDegree]; omega
  · rw [twoTrianglesOverK2_minDegree]
    exact twoTrianglesOverK2_isVertexConnected_two
  · rw [twoTrianglesOverK2_minDegree, Fintype.card_fin]
    norm_num

/-- `Fin 8` witness for Theorems 6 and 8: join of universal $K_2 = \{0, 1\}$ with three disjoint
$K_2$'s $\{2, 3\}, \{4, 5\}, \{6, 7\}$ ($n = 8$, $\delta = 3$, $\kappa = 2$). At $\lambda = 3$,
$1 \le 3 \le \delta$, $\min\{3, 3 - 3 + 2\} = 2 \le \kappa$, strictly $\kappa = 2 < 3 = \lambda$,
and every longest cycle $C$ has order $6 \ge 3(3 - 3 + 2) = 6$ with
$\overline{c} = 2 \ge 3 - 1 \ge \min\{2, 1\}$. -/
def k2JoinThreeEdges : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ (u.val < 2 ∨ v.val < 2 ∨ u.val / 2 = v.val / 2)
  symm.symm _ _ h := ⟨h.1.symm, by rcases h.2 with h1 | h2 | h3 <;> tauto⟩
  loopless.irrefl _ h := h.1 rfl

/-- Decidable adjacency instance for `k2JoinThreeEdges`. -/
scoped instance instDecidableRelK2JoinThreeEdges : DecidableRel k2JoinThreeEdges.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ (u.val < 2 ∨ v.val < 2 ∨ u.val / 2 = v.val / 2)))

private lemma k2JoinThreeEdges_minDegree : k2JoinThreeEdges.minDegree = 3 := by
  have hle : 3 ≤ k2JoinThreeEdges.minDegree := by decide
  have hdeg2 : k2JoinThreeEdges.degree 2 = 3 := by decide
  exact le_antisymm (hdeg2 ▸ k2JoinThreeEdges.minDegree_le_degree 2) hle

private lemma k2JoinThreeEdges_isVertexConnected_two :
    k2JoinThreeEdges.IsVertexConnected 2 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun {s} hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  · have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hs)
    have ⟨hub, hhub_lt, hhub_not⟩ : ∃ u : Fin 8, u.val < 2 ∧ u ∉ s := by
      by_cases h0 : (0 : Fin 8) ∉ s
      · exact ⟨0, by decide, h0⟩
      · push Not at h0
        exact ⟨1, by decide, fun h1 ↦ absurd (hsub h0 h1) (by decide)⟩
    have hreach : ∀ (x : ↑(sᶜ : Set (Fin 8))),
        (k2JoinThreeEdges.induce sᶜ).Reachable x ⟨hub, hhub_not⟩ := by
      rintro ⟨x, hx⟩
      by_cases hxh : x = hub
      · subst hxh; exact .refl _
      · have hadj : (k2JoinThreeEdges.induce sᶜ).Adj ⟨x, hx⟩ ⟨hub, hhub_not⟩ :=
          induce_adj.mpr ⟨hxh, Or.inr (Or.inl hhub_lt)⟩
        exact hadj.reachable
    exact fun x y ↦ (hreach x).trans (hreach y).symm

private lemma k2JoinThreeEdges_not_isVertexConnected_three :
    ¬ k2JoinThreeEdges.IsVertexConnected 3 := by
  intro hconn
  let s : Set (Fin 8) := {0, 1}
  have hs : s.encard < 3 := by
    have hfin : s = (({0, 1} : Finset (Fin 8)) : Set (Fin 8)) := by simp [s]
    rw [hfin, Set.encard_coe_eq_coe_finsetCard]
    decide
  have hpre := (isVertexConnected_iff.mp hconn).2 hs
  have h2 : (2 : Fin 8) ∈ sᶜ := by simp [s]
  have h4 : (4 : Fin 8) ∈ sᶜ := by simp [s]
  obtain ⟨w⟩ := hpre ⟨2, h2⟩ ⟨4, h4⟩
  have hwalk : ∀ {a b : ↑sᶜ} (_ : (k2JoinThreeEdges.induce sᶜ).Walk a b),
      a.1.val / 2 = 1 → b.1.val / 2 = 1 := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons x y _ hxy _ ih =>
      intro hx
      apply ih
      have hxy' : k2JoinThreeEdges.Adj x.1 y.1 := induce_adj.mp hxy
      have hx_mem : x.1 ∉ s := x.2
      have hy_mem : y.1 ∉ s := y.2
      have hx0 : x.1.val ≠ 0 := Fin.val_ne_of_ne (fun h : x.1 = 0 ↦ hx_mem (by simp [s, h]))
      have hx1 : x.1.val ≠ 1 := Fin.val_ne_of_ne (fun h : x.1 = 1 ↦ hx_mem (by simp [s, h]))
      have hy0 : y.1.val ≠ 0 := Fin.val_ne_of_ne (fun h : y.1 = 0 ↦ hy_mem (by simp [s, h]))
      have hy1 : y.1.val ≠ 1 := Fin.val_ne_of_ne (fun h : y.1 = 1 ↦ hy_mem (by simp [s, h]))
      rcases hxy'.2 with h1 | h2 | hdiv <;> omega
  have h2_eq : (⟨2, h2⟩ : ↑sᶜ).1.val / 2 = 1 := by change (2 : ℕ) / 2 = 1; omega
  have h4_eq := hwalk w h2_eq
  change (4 : ℕ) / 2 = 1 at h4_eq
  omega

private lemma k2JoinThreeEdges_walk_div_two {a b : Fin 8} (w : k2JoinThreeEdges.Walk a b)
    (hw : ∀ z ∈ w.support, 2 ≤ z.val) :
    ∀ z ∈ w.support, z.val / 2 = a.val / 2 := by
  induction w with
  | nil =>
    intro z hz
    rw [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    rfl
  | @cons x y _ hxy w' ih =>
    have hx2 : 2 ≤ x.val := hw x List.mem_cons_self
    have hy2 : 2 ≤ y.val := hw y (List.mem_cons_of_mem _ w'.start_mem_support)
    have hxy_div : x.val / 2 = y.val / 2 := by
      rcases hxy.2 with hx1 | hy1 | hdiv <;> omega
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · rfl
    · exact (ih (fun u hu ↦ hw u (List.mem_cons_of_mem _ hu)) z hz').trans hxy_div.symm

private lemma k2JoinThreeEdges_extCircumference_eq_six :
    k2JoinThreeEdges.extCircumference = 6 := by
  refine le_antisymm ?_ ?_
  · rw [extCircumference_le_iff]
    intro m hm
    rw [k2JoinThreeEdges.hasExtCycleOfLength_iff] at hm
    obtain ⟨C, rfl⟩ := hm
    cases C with
    | vertex _ => simp
    | edge _ => simp
    | cycle c hc =>
      -- Any cycle visits at most two of the three pairs {2,3}, {4,5}, {6,7}.
      have hblocks : ∃ k₁ k₂ : ℕ, ∀ z ∈ c.support, 2 ≤ z.val →
          z.val / 2 = k₁ ∨ z.val / 2 = k₂ := by
        by_cases h0 : (0 : Fin 8) ∈ c.support
        · by_cases h1 : (1 : Fin 8) ∈ c.support
          · let c0 := c.rotate 0 h0
            have hc0 : c0.IsCycle := hc.rotate h0
            have h1_c0 : (1 : Fin 8) ∈ c0.support := (c.mem_support_rotate_iff 0 h0).mpr h1
            have h1_tail : (1 : Fin 8) ∈ c0.tail.support := by
              have hsupp : c0.support = 0 :: c0.tail.support :=
                (c0.cons_support_tail hc0.not_nil).symm
              rw [hsupp, List.mem_cons] at h1_c0
              exact h1_c0.resolve_left (by decide)
            let p := c0.tail.takeUntil 1 h1_tail
            let q := c0.tail.dropUntil 1 h1_tail
            have hpq : p.append q = c0.tail := c0.tail.take_spec h1_tail
            have htail_path : c0.tail.IsPath := hc0.isPath_tail
            have hp_path : p.IsPath := htail_path.takeUntil h1_tail
            have hq_path : q.IsPath := htail_path.dropUntil h1_tail
            have hp_no0 : (0 : Fin 8) ∉ p.support := by
              intro h0p
              have hnd := htail_path.support_nodup
              have hsupp_pq : c0.tail.support = p.support ++ q.support.tail := by
                rw [← hpq, Walk.support_append]
              have h0q : (0 : Fin 8) ∈ q.support.tail := by
                have hq_nn : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by
                  by_contra hlen
                  have hq0 : q.length = 0 := by omega
                  exact absurd (Walk.eq_of_length_eq_zero hq0) (by decide))
                exact q.end_mem_tail_support hq_nn
              rw [hsupp_pq, List.nodup_append'] at hnd
              exact hnd.2.2 h0p h0q
            have hp_block : ∃ k₁ : ℕ, ∀ z ∈ p.support, 2 ≤ z.val → z.val / 2 = k₁ := by
              by_cases hlen : p.length = 0
              · refine ⟨0, fun z hz hz2 ↦ ?_⟩
                have hnil : p.Nil := Walk.length_eq_zero_iff.mp hlen
                have hsupp0 : p.support = [c0.snd] := Walk.nil_iff_support_eq.mp hnil
                have hc0_eq : c0.snd = 1 := Walk.eq_of_length_eq_zero hlen
                rw [hsupp0, hc0_eq, List.mem_singleton] at hz
                subst hz
                omega
              · have hp_nn : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
                let p' := p.dropLast
                have hp'_supp : ∀ z ∈ p'.support, 2 ≤ z.val := fun z hz ↦ by
                  have hz_p : z ∈ p.support := by
                    rw [← p.support_dropLast_concat hp_nn]
                    exact List.mem_append_left _ hz
                  have hz0 : z.val ≠ 0 := Fin.val_ne_of_ne (fun h : z = 0 ↦ hp_no0 (h ▸ hz_p))
                  have hz1 : z.val ≠ 1 := Fin.val_ne_of_ne (fun h : z = 1 ↦ by
                    have hnd := hp_path.support_nodup
                    rw [← p.support_dropLast_concat hp_nn, List.nodup_append'] at hnd
                    exact hnd.2.2 hz (by simp [h]))
                  omega
                refine ⟨c0.snd.val / 2, fun z hz hz2 ↦ ?_⟩
                have hsupp : p.support = p'.support ++ [1] :=
                  (p.support_dropLast_concat hp_nn).symm
                rw [hsupp, List.mem_append, List.mem_singleton] at hz
                rcases hz with hz' | rfl
                · exact k2JoinThreeEdges_walk_div_two p' hp'_supp z hz'
                · omega
            have hq_block : ∃ k₂ : ℕ, ∀ z ∈ q.support, 2 ≤ z.val → z.val / 2 = k₂ := by
              have hq_nn : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by
                by_contra hlen
                have hq0 : q.length = 0 := by omega
                exact absurd (Walk.eq_of_length_eq_zero hq0) (by decide))
              by_cases hlen1 : q.length ≤ 1
              · refine ⟨0, fun z hz hz2 ↦ ?_⟩
                have hqt_len : q.tail.length = 0 := by rw [Walk.length_tail]; omega
                have hqt_nil : q.tail.Nil := Walk.length_eq_zero_iff.mp hqt_len
                have hq_snd : q.snd = 0 := Walk.eq_of_length_eq_zero hqt_len
                have h10 : q.support = [1, 0] := by
                  rw [← q.cons_support_tail hq_nn, Walk.nil_iff_support_eq.mp hqt_nil, hq_snd]
                rw [h10, List.mem_cons, List.mem_singleton] at hz
                rcases hz with rfl | rfl <;> omega
              · have hqt_nn : ¬ q.tail.Nil := by
                  rw [Walk.not_nil_iff_lt_length, Walk.length_tail]; omega
                let q' := q.tail.dropLast
                have hq'_supp : ∀ z ∈ q'.support, 2 ≤ z.val := fun z hz ↦ by
                  have hz_qt : z ∈ q.tail.support := by
                    rw [← q.tail.support_dropLast_concat hqt_nn]
                    exact List.mem_append_left _ hz
                  have hz1 : z.val ≠ 1 := Fin.val_ne_of_ne (fun h : z = 1 ↦ by
                    have hnd := hq_path.support_nodup
                    rw [← q.cons_support_tail hq_nn, List.nodup_cons] at hnd
                    exact hnd.1 (h ▸ hz_qt))
                  have hz0 : z.val ≠ 0 := Fin.val_ne_of_ne (fun h : z = 0 ↦ by
                    have hnd := hq_path.tail.support_nodup
                    rw [← q.tail.support_dropLast_concat hqt_nn, List.nodup_append'] at hnd
                    exact hnd.2.2 hz (by simp [h]))
                  omega
                refine ⟨q.snd.val / 2, fun z hz hz2 ↦ ?_⟩
                have hsupp : q.support = 1 :: (q'.support ++ [0]) := by
                  rw [← q.cons_support_tail hq_nn, ← q.tail.support_dropLast_concat hqt_nn]
                rw [hsupp, List.mem_cons, List.mem_append, List.mem_singleton] at hz
                rcases hz with rfl | hz' | rfl
                · omega
                · exact k2JoinThreeEdges_walk_div_two q' hq'_supp z hz'
                · omega
            obtain ⟨k₁, hk₁⟩ := hp_block
            obtain ⟨k₂, hk₂⟩ := hq_block
            refine ⟨k₁, k₂, fun z hz hz2 ↦ ?_⟩
            have hzc0 : z ∈ c0.support := (c.mem_support_rotate_iff 0 h0).mpr hz
            have hsupp : c0.support = 0 :: c0.tail.support :=
              (c0.cons_support_tail hc0.not_nil).symm
            rw [hsupp, List.mem_cons] at hzc0
            rcases hzc0 with rfl | hz_tail
            · omega
            · rw [← hpq, Walk.support_append, List.mem_append] at hz_tail
              rcases hz_tail with hzp | hzq
              · exact .inl (hk₁ z hzp hz2)
              · exact .inr (hk₂ z (List.mem_of_mem_tail hzq) hz2)
          · have hconn2 := hc.isVertexConnected_two_toSubgraph
            have hs_lt : ({x : c.toSubgraph.verts | x.1 = 0} : Set c.toSubgraph.verts).encard <
                2 := by
              have hsub :
                  ({x : c.toSubgraph.verts | x.1 = 0} : Set c.toSubgraph.verts).Subsingleton :=
                fun _ hx _ hy ↦ Subtype.ext (hx.trans hy.symm)
              exact (Set.encard_le_one_iff_subsingleton.mpr hsub).trans_lt (by norm_num)
            have hpre := (isVertexConnected_iff.mp hconn2).2 hs_lt
            by_cases hne : ∃ a ∈ c.support, 2 ≤ a.val
            · obtain ⟨a, ha_mem, ha2⟩ := hne
              refine ⟨a.val / 2, a.val / 2, fun z hz hz2 ↦ .inl ?_⟩
              have hza : z ≠ 0 := by intro h; subst h; omega
              have ha0 : a ≠ 0 := by intro h; subst h; omega
              obtain ⟨p⟩ := hpre ⟨⟨z, c.mem_verts_toSubgraph.mpr hz⟩, by simp [hza]⟩
                ⟨⟨a, c.mem_verts_toSubgraph.mpr ha_mem⟩, by simp [ha0]⟩
              let q : k2JoinThreeEdges.Walk z a :=
                (p.map (Embedding.induce _).toHom).map c.toSubgraph.hom
              have hq2 : ∀ w ∈ q.support, 2 ≤ w.val := fun w hw ↦ by
                change w ∈ ((p.map (Embedding.induce _).toHom).map c.toSubgraph.hom).support at hw
                rw [Walk.support_map, Walk.support_map, List.mem_map] at hw
                obtain ⟨y, hy, rfl⟩ := hw
                rw [List.mem_map] at hy
                obtain ⟨x, _, rfl⟩ := hy
                have hw_c : x.1.1 ∈ c.support := c.mem_verts_toSubgraph.mp x.1.2
                have hw0 : x.1.1.val ≠ 0 := Fin.val_ne_of_ne x.2
                have hw1 : x.1.1.val ≠ 1 :=
                  Fin.val_ne_of_ne (fun h1' : x.1.1 = 1 ↦ h1 (h1' ▸ hw_c))
                change 2 ≤ x.1.1.val
                omega
              exact (k2JoinThreeEdges_walk_div_two q hq2 a q.end_mem_support).symm
            · push Not at hne
              exact ⟨0, 0, fun z hz hz2 ↦ absurd (hne z hz) (by omega)⟩
        · have hconn2 := hc.isVertexConnected_two_toSubgraph
          have hs_lt : ({x : c.toSubgraph.verts | x.1 = 1} : Set c.toSubgraph.verts).encard <
              2 := by
            have hsub :
                ({x : c.toSubgraph.verts | x.1 = 1} : Set c.toSubgraph.verts).Subsingleton :=
              fun _ hx _ hy ↦ Subtype.ext (hx.trans hy.symm)
            exact (Set.encard_le_one_iff_subsingleton.mpr hsub).trans_lt (by norm_num)
          have hpre := (isVertexConnected_iff.mp hconn2).2 hs_lt
          by_cases hne : ∃ a ∈ c.support, 2 ≤ a.val
          · obtain ⟨a, ha_mem, ha2⟩ := hne
            refine ⟨a.val / 2, a.val / 2, fun z hz hz2 ↦ .inl ?_⟩
            have hz1 : z ≠ 1 := by intro h; subst h; omega
            have ha1 : a ≠ 1 := by intro h; subst h; omega
            obtain ⟨p⟩ := hpre ⟨⟨z, c.mem_verts_toSubgraph.mpr hz⟩, by simp [hz1]⟩
              ⟨⟨a, c.mem_verts_toSubgraph.mpr ha_mem⟩, by simp [ha1]⟩
            let q : k2JoinThreeEdges.Walk z a :=
              (p.map (Embedding.induce _).toHom).map c.toSubgraph.hom
            have hq2 : ∀ w ∈ q.support, 2 ≤ w.val := fun w hw ↦ by
              change w ∈ ((p.map (Embedding.induce _).toHom).map c.toSubgraph.hom).support at hw
              rw [Walk.support_map, Walk.support_map, List.mem_map] at hw
              obtain ⟨y, hy, rfl⟩ := hw
              rw [List.mem_map] at hy
              obtain ⟨x, _, rfl⟩ := hy
              have hw_c : x.1.1 ∈ c.support := c.mem_verts_toSubgraph.mp x.1.2
              have hw1 : x.1.1.val ≠ 1 := Fin.val_ne_of_ne x.2
              have hw0 : x.1.1.val ≠ 0 :=
                Fin.val_ne_of_ne (fun h0' : x.1.1 = 0 ↦ h0 (h0' ▸ hw_c))
              change 2 ≤ x.1.1.val
              omega
            exact (k2JoinThreeEdges_walk_div_two q hq2 a q.end_mem_support).symm
          · push Not at hne
            exact ⟨0, 0, fun z hz hz2 ↦ absurd (hne z hz) (by omega)⟩
      obtain ⟨k₁, k₂, hk⟩ := hblocks
      have hex : ∃ m : ℕ, m ∈ ({1, 2, 3} : Finset ℕ) ∧ m ≠ k₁ ∧ m ≠ k₂ := by
        by_contra! hnone
        have hsub : ({1, 2, 3} : Finset ℕ) ⊆ {k₁, k₂} := fun m hm ↦ by
          rcases eq_or_ne m k₁ with rfl | hne1
          · simp
          · simp [hnone m hm hne1]
        have hcard := Finset.card_le_card hsub
        have hcard1 : ({1, 2, 3} : Finset ℕ).card = 3 := by decide
        have hcard2 : ({k₁, k₂} : Finset ℕ).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨m, hm, hm1, hm2⟩ := hex
      have hm_bounds : 2 * m < 8 ∧ 2 * m + 1 < 8 ∧ 2 ≤ 2 * m := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> omega
      let x : Fin 8 := ⟨2 * m, hm_bounds.1⟩
      let y : Fin 8 := ⟨2 * m + 1, hm_bounds.2.1⟩
      have hx_not : x ∉ (ExtCycle.cycle c hc).verts := fun hx ↦ by
        rw [ExtCycle.verts_cycle, c.mem_verts_toSubgraph] at hx
        have hdiv := hk x hx hm_bounds.2.2
        have hxm : x.val / 2 = m := by dsimp [x]; omega
        omega
      have hy_not : y ∉ (ExtCycle.cycle c hc).verts := fun hy ↦ by
        rw [ExtCycle.verts_cycle, c.mem_verts_toSubgraph] at hy
        have hdiv := hk y hy (by dsimp [y]; omega)
        have hym : y.val / 2 = m := by dsimp [y]; omega
        omega
      have hxy_ne : x ≠ y := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp [x, y] at hv
        omega
      have hncard := (ExtCycle.cycle c hc).order_eq_ncard_verts
      have hcompl : 2 ≤ (ExtCycle.cycle c hc).vertsᶜ.ncard := by
        have hpair : ({x, y} : Set (Fin 8)) ⊆ (ExtCycle.cycle c hc).vertsᶜ := by
          intro z hz
          rcases Set.mem_insert_iff.mp hz with rfl | hzy
          · exact hx_not
          · rw [Set.mem_singleton_iff.mp hzy]
            exact hy_not
        have hp2 : ({x, y} : Set (Fin 8)).ncard = 2 := Set.ncard_pair hxy_ne
        exact hp2 ▸ Set.ncard_le_ncard hpair
      have htot := Set.ncard_add_ncard_compl (ExtCycle.cycle c hc).verts
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at htot
      omega
  · let cyc : k2JoinThreeEdges.Walk 0 0 :=
      Walk.cons (v := (2 : Fin 8)) (by decide)
        (Walk.cons (v := (3 : Fin 8)) (by decide)
          (Walk.cons (v := (1 : Fin 8)) (by decide)
            (Walk.cons (v := (4 : Fin 8)) (by decide)
              (Walk.cons (v := (5 : Fin 8)) (by decide)
                (Walk.cons (v := (0 : Fin 8)) (by decide) .nil)))))
    have hcyc : cyc.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      exact ⟨by simp [Walk.isPath_def], by decide⟩
    exact HasExtCycleOfLength.le_extCircumference
      ((k2JoinThreeEdges.hasExtCycleOfLength_iff 6).mpr
        ⟨.cycle cyc hcyc, by rw [ExtCycle.order_cycle]; rfl⟩)

/-- **Non-vacuity and strict-improvement witness for Theorems 6 and 8 (under standard Lean
axioms)**: at $\lambda = 3$, `k2JoinThreeEdges` ($n = 8$, $\delta = 3$, $\kappa = 2$) has a
longest cycle $C$ of order $6$ leaving the edge $\{6, 7\}$ in $G - C$, so $\overline{c} = 2 \ge
\lambda - 1 \ge \min\{\lambda - 1, \delta - \lambda + 1\}$ and $\kappa = 2 \ge \min\{3, 2\}$,
while strictly failing $\kappa \ge \lambda$ (so Nikoghosyan's 2009 Theorems 2 and 4 do not apply
directly). -/
theorem strictImprovementWitnessThm6And8 :
    ∃ C : k2JoinThreeEdges.ExtCycle,
      C.IsLongest ∧
      1 ≤ (3 : ℕ) ∧
      3 ≤ k2JoinThreeEdges.minDegree ∧
      k2JoinThreeEdges.IsVertexConnected
        ((min 3 (k2JoinThreeEdges.minDegree - 3 + 2) : ℕ) : ℕ∞) ∧
      3 - 1 ≤ (k2JoinThreeEdges.induce C.vertsᶜ).extCircumference ∧
      min (3 - 1) (k2JoinThreeEdges.minDegree - 3 + 1) ≤
        (k2JoinThreeEdges.induce C.vertsᶜ).extCircumference ∧
      ¬ k2JoinThreeEdges.IsVertexConnected 3 := by
  let cyc : k2JoinThreeEdges.Walk 0 0 :=
    Walk.cons (v := (2 : Fin 8)) (by decide)
      (Walk.cons (v := (3 : Fin 8)) (by decide)
        (Walk.cons (v := (1 : Fin 8)) (by decide)
          (Walk.cons (v := (4 : Fin 8)) (by decide)
            (Walk.cons (v := (5 : Fin 8)) (by decide)
              (Walk.cons (v := (0 : Fin 8)) (by decide) .nil)))))
  have hcyc : cyc.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    exact ⟨by simp [Walk.isPath_def], by decide⟩
  let C : k2JoinThreeEdges.ExtCycle := .cycle cyc hcyc
  have hC_long : C.IsLongest := by
    rw [C.isLongest_iff, k2JoinThreeEdges_extCircumference_eq_six]
    dsimp [C, cyc]
    rw [ExtCycle.order_cycle]
    rfl
  have h6 : (6 : Fin 8) ∈ C.vertsᶜ := by
    change (6 : Fin 8) ∉ C.verts
    dsimp [C]
    rw [ExtCycle.verts_cycle, Walk.mem_verts_toSubgraph]
    decide
  have h7 : (7 : Fin 8) ∈ C.vertsᶜ := by
    change (7 : Fin 8) ∉ C.verts
    dsimp [C]
    rw [ExtCycle.verts_cycle, Walk.mem_verts_toSubgraph]
    decide
  have a67 : k2JoinThreeEdges.Adj 6 7 := by decide
  have hadj67 : (k2JoinThreeEdges.induce C.vertsᶜ).Adj ⟨6, h6⟩ ⟨7, h7⟩ :=
    induce_adj.mpr a67
  have hcbar2 : 2 ≤ (k2JoinThreeEdges.induce C.vertsᶜ).extCircumference :=
    HasExtCycleOfLength.le_extCircumference
      (((k2JoinThreeEdges.induce C.vertsᶜ).hasExtCycleOfLength_iff 2).mpr
        ⟨.edge hadj67, by simp⟩)
  refine ⟨C, hC_long, by omega, ?_, ?_, by omega, ?_, k2JoinThreeEdges_not_isVertexConnected_three⟩
  · rw [k2JoinThreeEdges_minDegree]
  · rw [k2JoinThreeEdges_minDegree]
    exact k2JoinThreeEdges_isVertexConnected_two
  · rw [k2JoinThreeEdges_minDegree]
    omega

end StrictImprovementWitnesses

end Papers.arxiv_2211_16446
