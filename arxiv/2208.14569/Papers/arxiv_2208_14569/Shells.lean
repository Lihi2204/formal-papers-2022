module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu Liu, Liming Ma, Ting-Yi Wu, Chaoping
   Xing, "A New Construction of Nonlinear Codes via Algebraic Function Fields",
   arXiv:2208.14569, https://arxiv.org/abs/2208.14569, DOI:
   https://doi.org/10.1109/tit.2023.3280345. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14569.Preliminaries

/-!
# Riemann--Roch Shells, Inclusion--Exclusion, and Disjointness (`arXiv:2208.14569`)

Formalization of the first half of Section 3 (`A new construction of nonlinear codes`, compiled
lines 424--466) of Shu Liu, Liming Ma, Ting-Yi Wu, and Chaoping Xing, *A new construction of
nonlinear codes via algebraic function fields* (`arXiv:2208.14569v1`). The nonlinear code
construction, Theorem 3.3, and Corollary 3.4 are formalized in
`Papers/arxiv-2208.14569/Construction.lean`.

This module develops Riemann--Roch shells inside `namespace Papers.arxiv_2208_14569`:

1. **Riemann--Roch shell (`riemannRochShell`)**:
   the set $\mathcal{L}_D(G) = \mathcal{L}(D + G) \setminus \bigcup_{Q \in \mathrm{supp}(G)}
   \mathcal{L}(D + G - Q)$ (avoiding the totalized value `ord 0 = 0`), together with its
   membership, zero-divisor, nonvanishing, valuation-order, and finiteness API.
2. **Exact shell cardinality and lower bound (`\label{prop:3.1}`)**:
   inclusion--exclusion on $\mathcal{L}(D + G)$ gives
   $|\mathcal{L}_D(G)| = q^{\deg D + \deg G - g + 1} \prod_{Q \in \mathrm{supp}(G)}
   (1 - q^{-\deg Q}) \ge q^{\deg D - g + 1} (q - 1)^{\deg G}$ whenever $\deg D \ge 2g - 1$ and
   $G \ge 0$, together with `.toNat`-free `ℕ` and `Fin t`-indexed specializations.
3. **Disjointness of shells (`\label{lem:3.2}`)**:
   for all effective divisors $G_1 \neq G_2$ (including $G_1 = 0$ or $G_2 = 0$),
   $\mathcal{L}_D(G_1)$ and $\mathcal{L}_D(G_2)$ are disjoint.

## Main declarations

* `Papers.arxiv_2208_14569.riemannRochShell`, `Papers.arxiv_2208_14569.riemannRochShell_def`,
  `Papers.arxiv_2208_14569.mem_riemannRochShell_iff`,
  `Papers.arxiv_2208_14569.riemannRochShell_zero`,
  `Papers.arxiv_2208_14569.ne_zero_of_mem_riemannRochShell`,
  `Papers.arxiv_2208_14569.ord_eq_of_mem_riemannRochShell`,
  `Papers.arxiv_2208_14569.mem_riemannRochShell_iff_ord_eq`,
  `Papers.arxiv_2208_14569.finite_riemannRochShell`,
  `Papers.arxiv_2208_14569.mem_riemannRochSpace_sub_sum_ofPoint_iff`.
* `Papers.arxiv_2208_14569.ncard_riemannRochShell_eq_and_le`,
  `Papers.arxiv_2208_14569.ncard_riemannRochShell_ge`,
  `Papers.arxiv_2208_14569.ncard_riemannRochShell_sum_ofPoint_eq_and_le`.
* `Papers.arxiv_2208_14569.disjoint_riemannRochShell_of_ne`.

## Source correspondence

Compiled Section 3 (`\section{A new construction of nonlinear codes}\label{sec:3}`, lines 424--466
of `main.tex`):

* `\label{prop:3.1}` (lines 430--454): `ncard_riemannRochShell_eq_and_le`,
  `ncard_riemannRochShell_ge`, `ncard_riemannRochShell_sum_ofPoint_eq_and_le`.
* `\label{lem:3.2}` (lines 457--466): `disjoint_riemannRochShell_of_ne`.
-/

public section

namespace Papers.arxiv_2208_14569

open scoped BigOperators
open TauCeti
open TauCeti.AlgebraicGeometry

/-! ### 1. Riemann--Roch shell `riemannRochShell` -/

section RiemannRochShell

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The Riemann--Roch shell $\mathcal{L}_D(G)$ of functions in $\mathcal{L}(D + G)$ whose pole
order at every place $Q \in \mathrm{supp}(G)$ is not improved in $\mathcal{L}(D + G - Q)$:
equivalently,
$\mathcal{L}(D + G) \setminus \bigcup_{Q \in \mathrm{supp}(G)} \mathcal{L}(D + G - Q)$.
Formulated via subspace exclusion rather than `Q.ord` so that `0` is excluded whenever `G ≠ 0`
without interference from the totalized value `Q.ord 0 = 0`. -/
noncomputable def riemannRochShell (D G : Divisor k F) : Set F :=
  {f | f ∈ riemannRochSpace (D + G) ∧
    ∀ Q ∈ G.support, f ∉ riemannRochSpace (D + G - WeilDivisor.ofPoint Q)}

/-- Definitional expansion of `riemannRochShell`. -/
theorem riemannRochShell_def (D G : Divisor k F) :
    riemannRochShell D G =
      {f | f ∈ riemannRochSpace (D + G) ∧
        ∀ Q ∈ G.support, f ∉ riemannRochSpace (D + G - WeilDivisor.ofPoint Q)} := by
  rfl

/-- Membership characterization for `riemannRochShell`. -/
@[simp, grind =]
theorem mem_riemannRochShell_iff {D G : Divisor k F} {f : F} :
    f ∈ riemannRochShell D G ↔
      f ∈ riemannRochSpace (D + G) ∧
        ∀ Q ∈ G.support, f ∉ riemannRochSpace (D + G - WeilDivisor.ofPoint Q) := by
  rfl

/-- For `G = 0`, the Riemann--Roch shell `riemannRochShell D 0` equals
`(riemannRochSpace D : Set F)`. -/
@[simp]
theorem riemannRochShell_zero (D : Divisor k F) :
    riemannRochShell D 0 = (riemannRochSpace D : Set F) := by
  ext f
  simp

/-- Every member of a Riemann--Roch shell `riemannRochShell D G` with `G ≠ 0` is nonzero. -/
theorem ne_zero_of_mem_riemannRochShell {D G : Divisor k F} (hG : G ≠ 0) {f : F}
    (hf : f ∈ riemannRochShell D G) : f ≠ 0 := by
  obtain ⟨Q, hQ⟩ := Finsupp.support_nonempty_iff.mpr hG
  rintro rfl
  exact (mem_riemannRochShell_iff.mp hf).2 Q hQ (Submodule.zero_mem _)

/-- Every member `f ∈ riemannRochShell D G` has exact order `-G.coeff Q - D.coeff Q` at every place
`Q ∈ G.support`. -/
theorem ord_eq_of_mem_riemannRochShell {D G : Divisor k F} {f : F}
    (hf : f ∈ riemannRochShell D G) {Q : Place k F} (hQ : Q ∈ G.support) :
    Q.ord f = -G.coeff Q - D.coeff Q := by
  have hord := Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint
    (mem_riemannRochShell_iff.mp hf).1 ((mem_riemannRochShell_iff.mp hf).2 Q hQ)
  rw [WeilDivisor.coeff_add] at hord
  omega

/-- Valuation-order characterization of `riemannRochShell D G` for nonzero functions `f ≠ 0`. -/
theorem mem_riemannRochShell_iff_ord_eq {D G : Divisor k F} {f : F} (hf : f ≠ 0) :
    f ∈ riemannRochShell D G ↔
      f ∈ riemannRochSpace (D + G) ∧ ∀ Q ∈ G.support, Q.ord f = -G.coeff Q - D.coeff Q := by
  refine ⟨fun hmem ↦ ⟨(mem_riemannRochShell_iff.mp hmem).1,
    fun Q hQ ↦ ord_eq_of_mem_riemannRochShell hmem hQ⟩, ?_⟩
  rintro ⟨hDG, hord⟩
  refine mem_riemannRochShell_iff.mpr ⟨hDG, fun Q hQ hsub ↦ ?_⟩
  have hle := (mem_riemannRochSpace_iff_neg_le_ord hf).mp hsub Q
  rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_self, hord Q hQ]
    at hle
  omega

/-- Over a finite constant field `k`, `riemannRochShell D G` is finite for every function field
`F / k`. -/
theorem finite_riemannRochShell [Finite k] (hF : IsFunctionField k F) (D G : Divisor k F) :
    (riemannRochShell D G).Finite :=
  (Set.finite_coe_iff.mp (finite_riemannRochSpace hF (D + G))).subset fun _ hf ↦
    (mem_riemannRochShell_iff.mp hf).1

end RiemannRochShell

/-! ### 2. Exact shell cardinality (`\label{prop:3.1}`) and disjointness (`\label{lem:3.2}`) -/

section ShellCardinalityAndDisjointness

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Intersection identity $\mathcal{L}(E - \sum_{Q \in t} Q) = \bigcap_{Q \in t} \mathcal{L}(E - Q)$
for functions $f \in \mathcal{L}(E)$ and distinct places $Q \in t$. -/
theorem mem_riemannRochSpace_sub_sum_ofPoint_iff {E : Divisor k F}
    {t : Finset (Place k F)} {f : F} (hf : f ∈ riemannRochSpace E) :
    f ∈ riemannRochSpace (E - ∑ Q ∈ t, WeilDivisor.ofPoint Q) ↔
      ∀ Q ∈ t, f ∈ riemannRochSpace (E - WeilDivisor.ofPoint Q) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [hf]
  | insert Q t hQt ih =>
    have hdiv :
        (E - WeilDivisor.ofPoint Q) ⊓ (E - ∑ R ∈ t, WeilDivisor.ofPoint R) =
          E - (WeilDivisor.ofPoint Q + ∑ R ∈ t, WeilDivisor.ofPoint R) := by
      refine WeilDivisor.ext fun P ↦ ?_
      rw [WeilDivisor.coeff_inf, WeilDivisor.coeff_sub, WeilDivisor.coeff_sub,
        WeilDivisor.coeff_sub, WeilDivisor.coeff_add]
      rcases eq_or_ne P Q with rfl | hPQ
      · have h0 : (∑ R ∈ t, WeilDivisor.ofPoint R).coeff P = 0 := by
          rw [WeilDivisor.coeff_sum_ofPoint, ite_eq_right hQt]
        rw [WeilDivisor.coeff_ofPoint_self, h0]
        omega
      · have hsum_nonneg : 0 ≤ (∑ R ∈ t, WeilDivisor.ofPoint R).coeff P :=
          WeilDivisor.coeff_nonneg
            (Finset.sum_nonneg fun R _ ↦ WeilDivisor.ofPoint_nonneg R) P
        rw [WeilDivisor.coeff_ofPoint_of_ne hPQ]
        omega
    rw [Finset.sum_insert hQt, ← hdiv, riemannRochSpace_inf, Submodule.mem_inf, ih,
      Finset.forall_mem_insert]

private lemma sum_ofPoint_le_of_subset_support {G : Divisor k F} (hG : 0 ≤ G)
    {t : Finset (Place k F)} (ht : t ⊆ G.support) :
    ∑ Q ∈ t, WeilDivisor.ofPoint Q ≤ G := by
  classical
  rw [WeilDivisor.le_iff]
  intro P
  rw [WeilDivisor.coeff_sum_ofPoint]
  split_ifs with hPt
  · have hne : G.coeff P ≠ 0 := WeilDivisor.mem_support_iff.mp (ht hPt)
    have hnonneg : 0 ≤ G.coeff P := WeilDivisor.coeff_nonneg hG P
    omega
  · exact WeilDivisor.coeff_nonneg hG P

private lemma zpow_sum_eq_prod {α : Type*} {s : Finset α} {a : ℝ} (ha : a ≠ 0) (f : α → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.prod_insert his, zpow_add₀ ha, ih]

/-- **Proposition 3.1 (`\label{prop:3.1}`, exact shell cardinality and real lower bound)**: if $k$
is finite of order $q$, $F / k$ is an algebraic function field of genus $g$ with exact constant
field $k$, $\deg D \ge 2g - 1$, and $G \ge 0$, then
$$|\mathcal{L}_D(G)| = q^{\deg D + \deg G - g + 1} \prod_{Q \in \mathrm{supp}(G)}
(1 - q^{-\deg Q}) \ge q^{\deg D - g + 1} (q - 1)^{\deg G}.$$ -/
theorem ncard_riemannRochShell_eq_and_le [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D G : Divisor k F}
    (hm : 2 * (genus k F : ℤ) - 1 ≤ Divisor.degree D) (hG : 0 ≤ G) :
    ((riemannRochShell D G).ncard : ℝ) =
        (Nat.card k : ℝ) ^ (Divisor.degree D + Divisor.degree G - (genus k F : ℤ) + 1) *
          ∏ Q ∈ G.support, (1 - (Nat.card k : ℝ) ^ (-(Q.degree : ℤ))) ∧
      (Nat.card k : ℝ) ^ (Divisor.degree D - (genus k F : ℤ) + 1) *
          ((Nat.card k : ℝ) - 1) ^ (Divisor.degree G).toNat ≤
        ((riemannRochShell D G).ncard : ℝ) := by
  classical
  have hVfin : Finite ↥(riemannRochSpace (D + G)) := finite_riemannRochSpace hF (D + G)
  let _ : Fintype ↥(riemannRochSpace (D + G)) := Fintype.ofFinite _
  let ind : ↥(riemannRochSpace (D + G)) → Place k F → ℝ := fun x Q ↦
    if (x : F) ∈ riemannRochSpace (D + G - WeilDivisor.ofPoint Q) then 1 else 0
  have hprod_ind : ∀ x : ↥(riemannRochSpace (D + G)),
      (∏ Q ∈ G.support, (1 - ind x Q)) =
        if (x : F) ∈ riemannRochShell D G then (1 : ℝ) else 0 := by
    intro x
    split_ifs with hx
    · refine Finset.prod_eq_one fun Q hQ ↦ ?_
      have hnmem := (mem_riemannRochShell_iff.mp hx).2 Q hQ
      dsimp only [ind]
      rw [ite_eq_right hnmem, sub_zero]
    · have hexQ : ∃ Q ∈ G.support,
          (x : F) ∈ riemannRochSpace (D + G - WeilDivisor.ofPoint Q) := by
        by_contra hcon
        push Not at hcon
        exact hx (mem_riemannRochShell_iff.mpr ⟨x.2, hcon⟩)
      obtain ⟨Q, hQsupp, hQmem⟩ := hexQ
      refine Finset.prod_eq_zero hQsupp ?_
      dsimp only [ind]
      rw [ite_eq_left hQmem, sub_self]
  have hncard_sum : ((riemannRochShell D G).ncard : ℝ) =
      ∑ x : ↥(riemannRochSpace (D + G)), ∏ Q ∈ G.support, (1 - ind x Q) := by
    simp_rw [hprod_ind]
    let S : Finset ↥(riemannRochSpace (D + G)) :=
      Finset.univ.filter fun x ↦ (x : F) ∈ riemannRochShell D G
    have himg : Subtype.val '' (S : Set ↥(riemannRochSpace (D + G))) = riemannRochShell D G := by
      ext f
      simp only [S, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists]
      exact ⟨fun ⟨g, _, hg, hgf⟩ ↦ hgf ▸ hg,
        fun hf ↦ ⟨f, (mem_riemannRochShell_iff.mp hf).1, hf, rfl⟩⟩
    have hcard_eq : S.card = (riemannRochShell D G).ncard := by
      rw [← Set.ncard_coe_finset, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    rw [← hcard_eq]
    simp [S, Finset.sum_boole]
  have hqpos : (0 : ℝ) < (Nat.card k : ℝ) := Nat.cast_pos.mpr Finite.card_pos
  have hq0 : (Nat.card k : ℝ) ≠ 0 := hqpos.ne'
  have hsubset_sum : ∀ t ∈ G.support.powerset,
      (∑ x : ↥(riemannRochSpace (D + G)), ∏ Q ∈ t, ind x Q) =
        (Nat.card k : ℝ) ^ (Divisor.degree D + Divisor.degree G - (genus k F : ℤ) + 1) *
          ∏ Q ∈ t, (Nat.card k : ℝ) ^ (-(Q.degree : ℤ)) := by
    intro t ht
    have ht_sub : t ⊆ G.support := Finset.mem_powerset.mp ht
    let E : Divisor k F := D + G - ∑ Q ∈ t, WeilDivisor.ofPoint Q
    have hsum_le : ∑ Q ∈ t, WeilDivisor.ofPoint Q ≤ G :=
      sum_ofPoint_le_of_subset_support hG ht_sub
    have hE_le : E ≤ D + G :=
      sub_le_self _ (Finset.sum_nonneg fun Q _ ↦ WeilDivisor.ofPoint_nonneg Q)
    have hDE : D ≤ E := by
      rw [WeilDivisor.le_iff]
      intro P
      have hle := WeilDivisor.coeff_le_coeff hsum_le P
      rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_add]
      omega
    have hprod_t : ∀ x : ↥(riemannRochSpace (D + G)),
        (∏ Q ∈ t, ind x Q) = if (x : F) ∈ riemannRochSpace E then (1 : ℝ) else 0 := by
      intro x
      split_ifs with hxE
      · refine Finset.prod_eq_one fun Q hQ ↦ ?_
        have hxQ := (mem_riemannRochSpace_sub_sum_ofPoint_iff x.2).mp hxE Q hQ
        dsimp only [ind]
        rw [ite_eq_left hxQ]
      · have hexQ : ∃ Q ∈ t, (x : F) ∉ riemannRochSpace (D + G - WeilDivisor.ofPoint Q) := by
          by_contra hcon
          push Not at hcon
          exact hxE ((mem_riemannRochSpace_sub_sum_ofPoint_iff x.2).mpr hcon)
        obtain ⟨Q, hQt, hQnmem⟩ := hexQ
        refine Finset.prod_eq_zero hQt ?_
        dsimp only [ind]
        rw [ite_eq_right hQnmem]
    simp_rw [hprod_t, Finset.sum_boole]
    have hcard_E : (Finset.univ.filter fun x : ↥(riemannRochSpace (D + G)) ↦
        (x : F) ∈ riemannRochSpace E).card = Nat.card ↥(riemannRochSpace E) := by
      let S_E : Finset ↥(riemannRochSpace (D + G)) :=
        Finset.univ.filter fun x ↦ (x : F) ∈ riemannRochSpace E
      have himgE : Subtype.val '' (S_E : Set ↥(riemannRochSpace (D + G))) =
          (riemannRochSpace E : Set F) := by
        ext f
        simp only [S_E, Set.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Subtype.exists, SetLike.mem_coe]
        exact ⟨fun ⟨g, _, hg, hgf⟩ ↦ hgf ▸ hg,
          fun hf ↦ ⟨f, riemannRochSpace_mono hE_le hf, hf, rfl⟩⟩
      change S_E.card = Nat.card ↥(riemannRochSpace E)
      rw [← Set.ncard_coe_finset]
      change (S_E : Set ↥(riemannRochSpace (D + G))).ncard = (riemannRochSpace E : Set F).ncard
      rw [← himgE, Set.ncard_image_of_injective _ Subtype.val_injective]
    rw [hcard_E]
    have hE_high : 2 * (genus k F : ℤ) - 1 ≤ Divisor.degree E :=
      hm.trans (Divisor.degree_le_of_le hDE)
    obtain ⟨_, hdimE, hcard_pow⟩ :=
      intCast_natCard_riemannRochSpace_eq_of_two_mul_genus_sub_one_le hF hex hE_high
    have hE_deg : Divisor.degree E =
        Divisor.degree D + Divisor.degree G - ∑ Q ∈ t, (Q.degree : ℤ) := by
      simp only [E, Divisor.degree_sub, Divisor.degree_add, map_sum, Divisor.degree_ofPoint]
    have hreal_pow : (Nat.card ↥(riemannRochSpace E) : ℝ) =
        (Nat.card k : ℝ) ^ (E.dim : ℤ) := by
      have hcast : ((Nat.card ↥(riemannRochSpace E) : ℕ) : ℝ) =
          ((Nat.card k : ℝ) ^ E.dim) := by
        exact_mod_cast hcard_pow
      rw [hcast, zpow_natCast]
    rw [hreal_pow, hdimE, hE_deg,
      show Divisor.degree D + Divisor.degree G - (∑ Q ∈ t, (Q.degree : ℤ)) + 1 - (genus k F : ℤ) =
        (Divisor.degree D + Divisor.degree G - (genus k F : ℤ) + 1) +
          ∑ Q ∈ t, -(Q.degree : ℤ) by simp [Finset.sum_neg_distrib]; ring,
      zpow_add₀ hq0, zpow_sum_eq_prod hq0]
  have hexact : ((riemannRochShell D G).ncard : ℝ) =
      (Nat.card k : ℝ) ^ (Divisor.degree D + Divisor.degree G - (genus k F : ℤ) + 1) *
        ∏ Q ∈ G.support, (1 - (Nat.card k : ℝ) ^ (-(Q.degree : ℤ))) := by
    rw [hncard_sum]
    simp_rw [Finset.prod_sub (fun _ ↦ (1 : ℝ)) _ G.support, Finset.prod_const_one, mul_one]
    rw [Finset.sum_comm]
    calc ∑ t ∈ G.support.powerset, ∑ x : ↥(riemannRochSpace (D + G)),
            (-1 : ℝ) ^ t.card * ∏ Q ∈ t, ind x Q
        = ∑ t ∈ G.support.powerset, (-1 : ℝ) ^ t.card *
            ∑ x : ↥(riemannRochSpace (D + G)), ∏ Q ∈ t, ind x Q := by
          refine Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ t ∈ G.support.powerset, (-1 : ℝ) ^ t.card *
            ((Nat.card k : ℝ) ^ (Divisor.degree D + Divisor.degree G - (genus k F : ℤ) + 1) *
              ∏ Q ∈ t, (Nat.card k : ℝ) ^ (-(Q.degree : ℤ))) := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [hsubset_sum t ht]
      _ = (Nat.card k : ℝ) ^ (Divisor.degree D + Divisor.degree G - (genus k F : ℤ) + 1) *
            ∑ t ∈ G.support.powerset,
              (-1 : ℝ) ^ t.card * ∏ Q ∈ t, (Nat.card k : ℝ) ^ (-(Q.degree : ℤ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ by ring
  refine ⟨hexact, ?_⟩
  rw [hexact]
  have hq_ge2 : (2 : ℝ) ≤ (Nat.card k : ℝ) := by exact_mod_cast Finite.one_lt_card (α := k)
  have hx0 : 0 ≤ (Nat.card k : ℝ)⁻¹ := by positivity
  have hx1 : (Nat.card k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h1x0 : 0 ≤ 1 - (Nat.card k : ℝ)⁻¹ := by linarith
  have h1x1 : 1 - (Nat.card k : ℝ)⁻¹ ≤ 1 := by linarith
  have hfactor : ∀ Q ∈ G.support,
      (1 - (Nat.card k : ℝ)⁻¹) ^ Q.degree ≤ 1 - (Nat.card k : ℝ) ^ (-(Q.degree : ℤ)) := by
    intro Q _
    have hdeg1 : 1 ≤ Q.degree := Q.one_le_degree_of_isFunctionField hF
    have hpow1 : (1 - (Nat.card k : ℝ)⁻¹) ^ Q.degree ≤ (1 - (Nat.card k : ℝ)⁻¹) ^ 1 :=
      pow_le_pow_of_le_one h1x0 h1x1 hdeg1
    have hpow2 : ((Nat.card k : ℝ)⁻¹) ^ Q.degree ≤ ((Nat.card k : ℝ)⁻¹) ^ 1 :=
      pow_le_pow_of_le_one hx0 hx1 hdeg1
    rw [pow_one] at hpow1 hpow2
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    linarith
  have hprod_le : (1 - (Nat.card k : ℝ)⁻¹) ^ (∑ Q ∈ G.support, Q.degree) ≤
      ∏ Q ∈ G.support, (1 - (Nat.card k : ℝ) ^ (-(Q.degree : ℤ))) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg h1x0 _) hfactor
  have hdeg_le : ∑ Q ∈ G.support, Q.degree ≤ (Divisor.degree G).toNat := by
    have hG_deg : Divisor.degree G = ∑ Q ∈ G.support, G.coeff Q * (Q.degree : ℤ) :=
      Divisor.degree_eq_sum_support G
    have hsum_Z : ((∑ Q ∈ G.support, Q.degree : ℕ) : ℤ) ≤ Divisor.degree G := by
      rw [Nat.cast_sum, hG_deg]
      refine Finset.sum_le_sum fun Q hQ ↦ ?_
      have hne : G.coeff Q ≠ 0 := WeilDivisor.mem_support_iff.mp hQ
      have hnonneg : 0 ≤ G.coeff Q := WeilDivisor.coeff_nonneg hG Q
      have h1 : 1 ≤ G.coeff Q := by omega
      exact le_mul_of_one_le_left (Int.natCast_nonneg _) h1
    have hG_nonneg : 0 ≤ Divisor.degree G := Divisor.degree_nonneg hG
    omega
  have hpow_deg : (1 - (Nat.card k : ℝ)⁻¹) ^ (Divisor.degree G).toNat ≤
      (1 - (Nat.card k : ℝ)⁻¹) ^ (∑ Q ∈ G.support, Q.degree) :=
    pow_le_pow_of_le_one h1x0 h1x1 hdeg_le
  have hG_toNat : ((Divisor.degree G).toNat : ℤ) = Divisor.degree G :=
    Int.toNat_of_nonneg (Divisor.degree_nonneg hG)
  have hid : (Nat.card k : ℝ) ^ (Divisor.degree D - (genus k F : ℤ) + 1) *
        ((Nat.card k : ℝ) - 1) ^ (Divisor.degree G).toNat =
      (Nat.card k : ℝ) ^ (Divisor.degree D + Divisor.degree G - (genus k F : ℤ) + 1) *
        (1 - (Nat.card k : ℝ)⁻¹) ^ (Divisor.degree G).toNat := by
    have hsub_mul : (Nat.card k : ℝ) - 1 = (Nat.card k : ℝ) * (1 - (Nat.card k : ℝ)⁻¹) := by
      field_simp [hq0]
    rw [hsub_mul, mul_pow, ← mul_assoc, ← zpow_natCast (Nat.card k : ℝ) (Divisor.degree G).toNat,
      ← zpow_add₀ hq0, hG_toNat,
      show Divisor.degree D - (genus k F : ℤ) + 1 + Divisor.degree G =
        Divisor.degree D + Divisor.degree G - (genus k F : ℤ) + 1 by ring]
  rw [hid]
  exact mul_le_mul_of_nonneg_left (hpow_deg.trans hprod_le) (zpow_nonneg hqpos.le _)

/-- `.toNat`-free natural-number lower bound for `riemannRochShell D G`: when `2g - 1 ≤ deg D`,
`0 ≤ G`, `(m₀ : ℤ) = deg D - g + 1`, and `(s₀ : ℤ) = deg G`, we have
`|k| ^ m₀ * (|k| - 1) ^ s₀ ≤ (riemannRochShell D G).ncard`. -/
theorem ncard_riemannRochShell_ge [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D G : Divisor k F}
    (hm : 2 * (genus k F : ℤ) - 1 ≤ Divisor.degree D) (hG : 0 ≤ G)
    {m₀ s₀ : ℕ} (hm₀ : (m₀ : ℤ) = Divisor.degree D - (genus k F : ℤ) + 1)
    (hs₀ : (s₀ : ℤ) = Divisor.degree G) :
    Nat.card k ^ m₀ * (Nat.card k - 1) ^ s₀ ≤ (riemannRochShell D G).ncard := by
  have hreal := (ncard_riemannRochShell_eq_and_le hF hex hm hG).2
  have hs₀_eq : (Divisor.degree G).toNat = s₀ := by omega
  have hq1 : 1 ≤ Nat.card k := Nat.one_le_iff_ne_zero.mpr Finite.card_pos.ne'
  rw [← hm₀, hs₀_eq, zpow_natCast] at hreal
  have hcast : ((Nat.card k ^ m₀ * (Nat.card k - 1) ^ s₀ : ℕ) : ℝ) ≤
      ((riemannRochShell D G).ncard : ℝ) := by
    push_cast [Nat.cast_sub hq1]
    exact hreal
  exact_mod_cast hcast

/-- Explicit `Fin t`-indexed shell cardinality formula and lower bound (`\label{prop:3.1}`) for
$G = \sum_{i : \mathrm{Fin}\; t} m_i Q_i$ with distinct places $Q_i$ and multiplicities
$m_i \ge 1$. -/
theorem ncard_riemannRochShell_sum_ofPoint_eq_and_le [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F}
    (hm : 2 * (genus k F : ℤ) - 1 ≤ Divisor.degree D)
    {t : ℕ} {Q : Fin t → Place k F} (hQ : Function.Injective Q)
    {m_i : Fin t → ℕ} (hm_i : ∀ i, 1 ≤ m_i i) :
    let G : Divisor k F := ∑ i : Fin t, (m_i i : ℤ) • WeilDivisor.ofPoint (Q i)
    ((riemannRochShell D G).ncard : ℝ) =
        (Nat.card k : ℝ) ^ (Divisor.degree D + (∑ i : Fin t, (m_i i : ℤ) * ((Q i).degree : ℤ)) -
          (genus k F : ℤ) + 1) *
          ∏ i : Fin t, (1 - (Nat.card k : ℝ) ^ (-((Q i).degree : ℤ))) ∧
      (Nat.card k : ℝ) ^ (Divisor.degree D - (genus k F : ℤ) + 1) *
          ((Nat.card k : ℝ) - 1) ^ (∑ i : Fin t, m_i i * (Q i).degree) ≤
        ((riemannRochShell D G).ncard : ℝ) := by
  classical
  dsimp only
  let G : Divisor k F := ∑ i : Fin t, (m_i i : ℤ) • WeilDivisor.ofPoint (Q i)
  have hG : 0 ≤ G := Finset.sum_nonneg fun i _ ↦
    zsmul_nonneg (WeilDivisor.ofPoint_nonneg (Q i)) (Nat.cast_nonneg _)
  have hdegG : Divisor.degree G = ∑ i : Fin t, (m_i i : ℤ) * ((Q i).degree : ℤ) := by
    simp [G]
  have htoNat : (Divisor.degree G).toNat = ∑ i : Fin t, m_i i * (Q i).degree := by
    rw [hdegG]
    norm_cast
  have hsupp : G.support = Finset.univ.image Q := by
    ext P
    rw [WeilDivisor.mem_support_iff, Finset.mem_image]
    constructor
    · intro hne
      by_contra hnot
      push Not at hnot
      apply hne
      simp only [G, WeilDivisor.coeff, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        change ((m_i i : ℤ) • WeilDivisor.ofPoint (Q i)).coeff P = 0
        rw [WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hnot i (Finset.mem_univ i) h.symm), mul_zero]
    · rintro ⟨i, -, rfl⟩
      have hcoeff : G.coeff (Q i) = (m_i i : ℤ) := by
        simp only [G, WeilDivisor.coeff, Finsupp.finsetSum_apply]
        rw [Finset.sum_eq_single i]
        · change ((m_i i : ℤ) • WeilDivisor.ofPoint (Q i)).coeff (Q i) = (m_i i : ℤ)
          rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
        · intro j _ hji
          change ((m_i j : ℤ) • WeilDivisor.ofPoint (Q j)).coeff (Q i) = 0
          rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hQ.ne hji.symm), mul_zero]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hcoeff]
      have hm1 := hm_i i
      omega
  obtain ⟨heq, hle⟩ := ncard_riemannRochShell_eq_and_le hF hex hm hG
  rw [hdegG, hsupp, Finset.prod_image (fun i _ j _ hij ↦ hQ hij)] at heq
  rw [htoNat] at hle
  exact ⟨heq, hle⟩

/-- **Lemma 3.2 (`\label{lem:3.2}`, disjointness of Riemann--Roch shells)**: for all effective
divisors `0 ≤ G₁` and `0 ≤ G₂` with `G₁ ≠ G₂` (including the case where one is `0`),
`riemannRochShell D G₁` and `riemannRochShell D G₂` are disjoint. -/
theorem disjoint_riemannRochShell_of_ne (D : Divisor k F) {G₁ G₂ : Divisor k F}
    (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂) (hne : G₁ ≠ G₂) :
    Disjoint (riemannRochShell D G₁) (riemannRochShell D G₂) := by
  refine Set.disjoint_left.mpr fun f hf₁ hf₂ ↦ ?_
  have hf0 : f ≠ 0 := by
    by_cases h1 : G₁ = 0
    · have h2 : G₂ ≠ 0 := fun h2 ↦ hne (h1.trans h2.symm)
      exact ne_zero_of_mem_riemannRochShell h2 hf₂
    · exact ne_zero_of_mem_riemannRochShell h1 hf₁
  apply hne
  refine WeilDivisor.ext fun Q ↦ ?_
  by_cases hQ₁ : Q ∈ G₁.support <;> by_cases hQ₂ : Q ∈ G₂.support
  · have h1 := ord_eq_of_mem_riemannRochShell hf₁ hQ₁
    have h2 := ord_eq_of_mem_riemannRochShell hf₂ hQ₂
    omega
  · have h1 := ord_eq_of_mem_riemannRochShell hf₁ hQ₁
    have h2 := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp
      (mem_riemannRochShell_iff.mp hf₂).1 Q
    have hG₂Q : G₂.coeff Q = 0 := by
      simpa only [WeilDivisor.mem_support_iff, not_not] using hQ₂
    rw [WeilDivisor.coeff_add, hG₂Q, add_zero] at h2
    have hG₁_nonneg : 0 ≤ G₁.coeff Q := WeilDivisor.coeff_nonneg hG₁ Q
    have hG₁_ne : G₁.coeff Q ≠ 0 := WeilDivisor.mem_support_iff.mp hQ₁
    omega
  · have h2 := ord_eq_of_mem_riemannRochShell hf₂ hQ₂
    have h1 := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp
      (mem_riemannRochShell_iff.mp hf₁).1 Q
    have hG₁Q : G₁.coeff Q = 0 := by
      simpa only [WeilDivisor.mem_support_iff, not_not] using hQ₁
    rw [WeilDivisor.coeff_add, hG₁Q, add_zero] at h1
    have hG₂_nonneg : 0 ≤ G₂.coeff Q := WeilDivisor.coeff_nonneg hG₂ Q
    have hG₂_ne : G₂.coeff Q ≠ 0 := WeilDivisor.mem_support_iff.mp hQ₂
    omega
  · have hG₁Q : G₁.coeff Q = 0 := by
      simpa only [WeilDivisor.mem_support_iff, not_not] using hQ₁
    have hG₂Q : G₂.coeff Q = 0 := by
      simpa only [WeilDivisor.mem_support_iff, not_not] using hQ₂
    rw [hG₁Q, hG₂Q]

end ShellCardinalityAndDisjointness

end Papers.arxiv_2208_14569
