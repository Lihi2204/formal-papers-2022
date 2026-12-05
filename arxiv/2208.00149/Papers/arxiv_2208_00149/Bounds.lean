module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahul Hameed K, Albin Mathew, Germina K A,
   Thomas Zaslavsky, "Vector Valued Switching in Signed Graphs", arXiv:2208.00149,
   https://arxiv.org/abs/2208.00149. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00149.Defs
public import Papers.arxiv_2208_00149.Switching
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Lattice.Nat

/-!
# Bounds for Balancing and Strong Balancing Dimensions

This module formalizes Section 2.2 (*Bounds for balancing dimensions*) of Shahul Hameed K,
Albin Mathew, Germina K A, and Thomas Zaslavsky, *Vector Valued Switching in Signed Graphs*
(`arXiv:2208.00149`), under standard Lean axioms.

## Main results

* **Theorem 2.12 (`thm7`)**: Edge-count upper bounds `bdim S ≤ m` and `sbdim S ≤ m` for `m ≥ 1`
  (with counterexample `thm7_counterexample_zero_edges` showing `1 ≤ m` is necessary).
* **Example 2.13 (`fig4`)**: The 4-vertex, 5-edge unbalanced signed graph of Figure 4 and its
  explicit injective incidence switching `μ : V → Ω^5`.
* **Theorem 2.14 (`cliquebound`)**: Pairwise non-orthogonal lines `maxNonOrthogLines` (`λ`) and
  `lambdaInv` (`λ⁻¹`), counterexamples to the literal `bdim` claim (both all-positive `+K_3` and
  unbalanced `K_27` with one negative edge), and sharp repairs for `pureSbdim` and `sbdim`.
* **Theorem 2.15 (`negtriangle`)**: Any signed graph containing a negative triangle satisfies
  `3 ≤ bdim S`.
* **Theorem 2.16 (`logbound`)**: Logarithmic lower bound `log_3 (n + 1) ≤ pureSbdim S` (and for
  `sbdim S` when `¬ IsAllPos S`, with counterexample `+K_3` under the all-positive override), plus
  the attainment example `C_8^-` with `sbdim C_8^- = 2 = log_3 9`.
-/

public section

namespace Papers.arxiv_2208_00149

open SimpleGraph
open SimpleGraph.SignedGraph

/-! ### 1. Theorem 2.12 (`thm7`): Edge-Count Upper Bounds -/

section EdgeBounds

variable {V : Type*}

/-- Edgeless counterexample: `K_1` has `0` edges, yet `bdim K1 = 1` and `sbdim K1 = 1`. -/
theorem thm7_counterexample_zero_edges :
    Nat.card K1.ground.edgeSet = 0 ∧ bdim K1 = 1 ∧ sbdim K1 = 1 := by
  rw [K1_def]
  refine ⟨?_, ?_, sbdim_of_isAllPos (isAllPos_toAllPos _)⟩
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun e ↦ ?_⟩
    have he := e.2
    change e.1 ∈ (⊥ : SimpleGraph (Fin 1)).edgeSet at he
    simp at he
  · rw [thm4_bdim, isBalanced_def]
    intro v c hc
    exact absurd (by
      cases c with
      | nil => rfl
      | cons h _ => exact False.elim h) hc.ne_nil

/-- Edge-count upper bound for balancing dimension: if `S` has `m ≥ 1` edges, then `bdim S ≤ m`. -/
theorem thm7_bdim_le_edges (S : SignedGraph V) [Fintype V]
    [DecidableRel S.ground.Adj] (hm : 1 ≤ Fintype.card S.ground.edgeSet) :
    bdim S ≤ Fintype.card S.ground.edgeSet := by
  classical
  exact bdim_le_of_hasKPositive hm
    ((hasKPositive_def _ _).mpr ⟨incidenceVec S, incidenceVec_isKPositive S⟩)

/-- The incidence-matrix switching `μ` is injective whenever `S` has at most one isolated vertex
and no connected component consisting of a single positive edge. -/
theorem incidenceVec_injective (S : SignedGraph V) [Fintype V]
    [DecidableRel S.ground.Adj]
    (hiso : ∀ u v : V, S.ground.degree u = 0 → S.ground.degree v = 0 → u = v)
    (hposK2 : ∀ ⦃u v : V⦄ (h : S.ground.Adj u v),
      S.ground.degree u = 1 → S.ground.degree v = 1 → S.edgeSign h ≠ 1) :
    Function.Injective (incidenceVec S) := by
  classical
  intro u v huv
  by_contra hne
  have hdeg_eq : S.ground.degree u = S.ground.degree v := by
    have h1 := incidenceVec_property_ii S u
    have h2 := incidenceVec_property_ii S v
    rw [huv] at h1
    omega
  by_cases hdu : S.ground.degree u = 0
  · exact hne (hiso u v hdu (hdeg_eq ▸ hdu))
  · have hpos_deg : 0 < S.ground.degree u := Nat.pos_of_ne_zero hdu
    have hne_nb : (S.ground.neighborFinset u).Nonempty := by
      rwa [← Finset.card_pos, S.ground.card_neighborFinset_eq_degree]
    obtain ⟨w₀, hw₀⟩ := hne_nb
    have hadj_uw : S.ground.Adj u w₀ := (S.ground.mem_neighborFinset u w₀).mp hw₀
    have hmem_v : ∀ w : V, S.ground.Adj u w → w = v := by
      intro w huw
      let e : S.ground.edgeSet := ⟨s(u, w), S.ground.mem_edgeSet.mpr huw⟩
      let i : Fin (Fintype.card S.ground.edgeSet) := Fintype.equivFin S.ground.edgeSet e
      have hi : incidenceVec S u i = incidenceVec S v i := congrFun huv i
      rw [incidenceVec_def, incidenceVec_def, Equiv.symm_apply_apply] at hi
      have hne_u : incidenceEntry S u e ≠ 0 := by
        intro h0
        have hsq : incidenceEntry S u e * incidenceEntry S u e = 0 := by rw [h0]; simp
        have hmem_u : u ∈ e.1 := Sym2.mem_mk_left u w
        have h1 : incidenceEntry S u e * incidenceEntry S u e = 1 := by
          classical
          rw [incidenceEntry_def]
          have hout : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
          have hiff : u ∈ e.1 ↔ u = (Quot.out e.1).1 ∨ u = (Quot.out e.1).2 := by
            conv_lhs => rw [← hout]
            exact Sym2.mem_iff
          rcases hiff.mp hmem_u with hq | hq
          · simp [hq]
          · split_ifs with hq1
            · simp
            · rcases Int.units_eq_one_or (S.sign e) with h' | h' <;> simp [h']
        omega
      have hne_v : incidenceEntry S v e ≠ 0 := hi ▸ hne_u
      have hmem_v_e : v ∈ e.1 := by
        by_contra hvnot
        apply hne_v
        rw [incidenceEntry_def]
        have hout : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
        have hiff : v ∈ e.1 ↔ v = (Quot.out e.1).1 ∨ v = (Quot.out e.1).2 := by
          conv_lhs => rw [← hout]
          exact Sym2.mem_iff
        have h1 : v ≠ (Quot.out e.1).1 := fun h ↦ hvnot (hiff.mpr (Or.inl h))
        have h2 : v ≠ (Quot.out e.1).2 := fun h ↦ hvnot (hiff.mpr (Or.inr h))
        simp [h1, h2]
      rcases Sym2.mem_iff.mp hmem_v_e with rfl | rfl
      · exact absurd rfl hne
      · rfl
    have huv_adj : S.ground.Adj u v := hmem_v w₀ hadj_uw ▸ hadj_uw
    have hnb_u : S.ground.neighborFinset u = {v} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨hmem_v w, fun hw ↦ hw ▸ huv_adj⟩
    have hdeg_u1 : S.ground.degree u = 1 := by
      rw [← S.ground.card_neighborFinset_eq_degree, hnb_u, Finset.card_singleton]
    have hdeg_v1 : S.ground.degree v = 1 := hdeg_eq ▸ hdeg_u1
    have hsign_eq : (S.edgeSign huv_adj : ℤ) = 1 := by
      have h1 := incidenceVec_property_i S huv_adj
      rw [huv] at h1
      rw [← h1]
      have h3 := incidenceVec_property_ii S v
      rw [hdeg_v1] at h3
      exact h3
    have hsign_one : S.edgeSign huv_adj = 1 := by
      rcases Int.units_eq_one_or (S.edgeSign huv_adj) with h | h
      · exact h
      · rw [h] at hsign_eq; simp at hsign_eq
    exact hposK2 huv_adj hdeg_u1 hdeg_v1 hsign_one

/-- Edge-count upper bound for `pureSbdim`: for `m ≥ 1` edges with at most one isolated vertex and
no positive-edge component, `pureSbdim S ≤ m`. -/
theorem thm7_pureSbdim_le_edges (S : SignedGraph V) [Fintype V]
    [DecidableRel S.ground.Adj] (hm : 1 ≤ Fintype.card S.ground.edgeSet)
    (hiso : ∀ u v : V, S.ground.degree u = 0 → S.ground.degree v = 0 → u = v)
    (hposK2 : ∀ ⦃u v : V⦄ (h : S.ground.Adj u v),
      S.ground.degree u = 1 → S.ground.degree v = 1 → S.edgeSign h ≠ 1) :
    pureSbdim S ≤ Fintype.card S.ground.edgeSet := by
  classical
  exact pureSbdim_le_of_hasStrongKPositive hm
    ((hasStrongKPositive_def _ _).mpr
      ⟨incidenceVec S, (isStrongKPositive_def _ _ _).mpr
        ⟨incidenceVec_isKPositive S, incidenceVec_injective S hiso hposK2⟩⟩)

/-- Edge-count upper bound for `sbdim`: for `m ≥ 1` edges with at most one isolated vertex and no
positive-edge component, `sbdim S ≤ m`. -/
theorem thm7_sbdim_le_edges (S : SignedGraph V) [Fintype V]
    [DecidableRel S.ground.Adj] (hm : 1 ≤ Fintype.card S.ground.edgeSet)
    (hiso : ∀ u v : V, S.ground.degree u = 0 → S.ground.degree v = 0 → u = v)
    (hposK2 : ∀ ⦃u v : V⦄ (h : S.ground.Adj u v),
      S.ground.degree u = 1 → S.ground.degree v = 1 → S.edgeSign h ≠ 1) :
    sbdim S ≤ Fintype.card S.ground.edgeSet :=
  le_trans (sbdim_le_pureSbdim S) (thm7_pureSbdim_le_edges S hm hiso hposK2)

/-- Combined edge-count bounds for a finite signed graph with `m ≥ 1` edges. -/
theorem thm7 (S : SignedGraph V) [Fintype V]
    [DecidableRel S.ground.Adj] (hm : 1 ≤ Fintype.card S.ground.edgeSet) :
    (1 ≤ bdim S ∧ bdim S ≤ sbdim S ∧ bdim S ≤ Fintype.card S.ground.edgeSet) ∧
      ((∀ u v : V, S.ground.degree u = 0 → S.ground.degree v = 0 → u = v) →
       (∀ ⦃u v : V⦄ (h : S.ground.Adj u v),
         S.ground.degree u = 1 → S.ground.degree v = 1 → S.edgeSign h ≠ 1) →
       sbdim S ≤ Fintype.card S.ground.edgeSet) :=
  ⟨⟨one_le_bdim S, bdim_le_sbdim S, thm7_bdim_le_edges S hm⟩,
    fun hiso hposK2 ↦ thm7_sbdim_le_edges S hm hiso hposK2⟩

end EdgeBounds

/-! ### 2. Example 2.13 (Figure 4): Incidence Switching Illustration -/

section Fig4Example

/-- The 4-vertex, 5-edge diamond graph (all edges of `K_4` except `{v_3, v_4}`). -/
def fig4Graph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun h' ↦ h (by tauto)⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

instance instDecidableRelFig4GraphAdj : DecidableRel fig4Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ¬ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))))

/-- An unbalanced signing of the 4-vertex diamond graph with `{0, 3}` and `{1, 2}` negative and the
remaining three edges positive. -/
def fig4Signed : SignedGraph (Fin 4) where
  ground := fig4Graph
  sign e :=
    if e.1 = s((0 : Fin 4), (3 : Fin 4)) ∨ e.1 = s((1 : Fin 4), (2 : Fin 4)) then -1 else 1

/-- Explicit injective incidence switching `μ : Fin 4 → Ω^5` for `fig4Signed`. -/
def fig4Mu : Fin 4 → Fin 5 → ℤ
  | 0 => ![1, 1, 1, 0, 0]
  | 1 => ![1, 0, 0, 1, 1]
  | 2 => ![0, 1, 0, -1, 0]
  | 3 => ![0, 0, -1, 0, 1]

theorem fig4Mu_def (v : Fin 4) :
    fig4Mu v = match v with
      | 0 => ![1, 1, 1, 0, 0]
      | 1 => ![1, 0, 0, 1, 1]
      | 2 => ![0, 1, 0, -1, 0]
      | 3 => ![0, 0, -1, 0, 1] := by
  fin_cases v <;> rfl

/-- Helper: a negative triangle implies the signed graph is unbalanced. -/
private theorem not_isBalanced_of_negTriangle {V : Type*} {S : SignedGraph V} {a b c : V}
    (hab : S.ground.Adj a b) (hbc : S.ground.Adj b c) (hca : S.ground.Adj c a)
    (hneg : S.edgeSign hab * S.edgeSign hbc * S.edgeSign hca = -1) :
    ¬ IsBalanced S := by
  intro hbal
  have hab_ne : a ≠ b := S.ground.ne_of_adj hab
  have hbc_ne : b ≠ c := S.ground.ne_of_adj hbc
  have hca_ne : c ≠ a := S.ground.ne_of_adj hca
  let w : S.ground.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))
  have htrail : w.IsTrail := by
    refine Walk.IsTrail.mk ?_
    simp [w, Walk.edges, Sym2.eq, Sym2.rel_iff', hab_ne, hbc_ne, hca_ne, hab_ne.symm, hca_ne.symm]
  have hcirc : w.IsCircuit := Walk.IsCircuit.mk htrail (by simp [w])
  have hcyc : w.IsCycle := Walk.IsCycle.mk hcirc (by
    simp [w, Walk.support, hbc_ne, hca_ne, hab_ne.symm])
  have hsign : walkSign S w = 1 := (isBalanced_def S).mp hbal w hcyc
  have hval : walkSign S w = -1 := by
    simpa [w, walkSign_cons, walkSign_nil, mul_assoc] using hneg
  rw [hval] at hsign
  exact absurd hsign (by decide)

/-- `fig4Signed` is unbalanced, and `fig4Mu` is an injective `5`-positive switching satisfying the
inner-product and squared-norm incidence properties. -/
theorem ex_fig4 :
    ¬ IsBalanced fig4Signed ∧
    Function.Injective fig4Mu ∧
    IsStrongKPositive fig4Signed 5 fig4Mu ∧
    (∀ ⦃u v : Fin 4⦄ (h : fig4Signed.ground.Adj u v),
      dotProd (fig4Mu u) (fig4Mu v) = (fig4Signed.edgeSign h : ℤ)) ∧
    (∀ v : Fin 4, ‖toEuclidean (fig4Mu v)‖ ^ 2 = (fig4Graph.degree v : ℝ)) := by
  have hprop1 : ∀ ⦃u v : Fin 4⦄ (h : fig4Signed.ground.Adj u v),
      dotProd (fig4Mu u) (fig4Mu v) = (fig4Signed.edgeSign h : ℤ) := by
    intro u v h
    fin_cases u <;> fin_cases v
    all_goals first
      | (simp [fig4Signed, fig4Graph] at h; done)
      | simp [fig4Signed, fig4Mu, edgeSign_def, dotProd_def, Fin.sum_univ_five]
  have hprop2_int : ∀ v : Fin 4, dotProd (fig4Mu v) (fig4Mu v) = (fig4Graph.degree v : ℤ) := by
    intro v
    rw [dotProd_def, Fin.sum_univ_five]
    fin_cases v <;> decide
  have hprop2 : ∀ v : Fin 4, ‖toEuclidean (fig4Mu v)‖ ^ 2 = (fig4Graph.degree v : ℝ) := by
    intro v
    rw [norm_sq_toEuclidean, hprop2_int v]
    norm_cast
  have hinj : Function.Injective fig4Mu := by
    intro u v huv
    fin_cases u <;> fin_cases v
    all_goals first
      | rfl
      | (exfalso; have h0 := congrFun huv 0; have h1 := congrFun huv 1; have h2 := congrFun huv 2
         simp [fig4Mu] at h0 h1 h2)
  have hstrong : IsStrongKPositive fig4Signed 5 fig4Mu := by
    rw [isStrongKPositive_def, isKPositive_iff]
    refine ⟨⟨fun v ↦ (isOmegaVec_def _).mpr fun i ↦ ?_, fun u v h ↦ ?_⟩, hinj⟩
    · fin_cases v <;> fin_cases i <;>
        first | exact isOmegaCoord_one | exact isOmegaCoord_zero | exact isOmegaCoord_neg_one
    · rw [hprop1 h]
      rcases Int.units_eq_one_or (fig4Signed.edgeSign h) with h' | h' <;> simp [h']
  have h01 : fig4Signed.ground.Adj 0 1 := by simp [fig4Signed, fig4Graph]
  have h12 : fig4Signed.ground.Adj 1 2 := by simp [fig4Signed, fig4Graph]
  have h20 : fig4Signed.ground.Adj 2 0 := by simp [fig4Signed, fig4Graph]
  have hneg : fig4Signed.edgeSign h01 * fig4Signed.edgeSign h12 * fig4Signed.edgeSign h20 = -1 := by
    simp [fig4Signed, edgeSign_def]
  exact ⟨not_isBalanced_of_negTriangle h01 h12 h20 hneg, hinj, hstrong, hprop1, hprop2⟩

end Fig4Example

/-! ### 3. Theorem 2.15 (`negtriangle`): Negative Triangles Require `bdim ≥ 3` -/

section NegTriangle

variable {V : Type*}

private theorem omega2_triangle_one_switch_sign {u v w : Fin 2 → ℤ}
    (hu : IsOmegaVec u) (hv : IsOmegaVec v) (hw : IsOmegaVec w)
    (huv : dotProd u v ≠ 0) (hvw : dotProd v w ≠ 0) (hwu : dotProd w u ≠ 0) :
    signUnit (dotProd u v) * signUnit (dotProd v w) * signUnit (dotProd w u) = 1 := by
  have hu0 : u 0 = -1 ∨ u 0 = 0 ∨ u 0 = 1 := (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp hu 0)
  have hu1 : u 1 = -1 ∨ u 1 = 0 ∨ u 1 = 1 := (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp hu 1)
  have hv0 : v 0 = -1 ∨ v 0 = 0 ∨ v 0 = 1 := (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp hv 0)
  have hv1 : v 1 = -1 ∨ v 1 = 0 ∨ v 1 = 1 := (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp hv 1)
  have hw0 : w 0 = -1 ∨ w 0 = 0 ∨ w 0 = 1 := (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp hw 0)
  have hw1 : w 1 = -1 ∨ w 1 = 0 ∨ w 1 = 1 := (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp hw 1)
  simp only [dotProd_def, Fin.sum_univ_two, signUnit_def] at huv hvw hwu ⊢
  rcases hu0 with h1 | h1 | h1 <;> rcases hu1 with h2 | h2 | h2 <;>
  rcases hv0 with h3 | h3 | h3 <;> rcases hv1 with h4 | h4 | h4 <;>
  rcases hw0 with h5 | h5 | h5 <;> rcases hw1 with h6 | h6 | h6 <;>
  simp only [h1, h2, h3, h4, h5, h6] at huv hvw hwu ⊢ <;>
  first | exact absurd rfl huv | exact absurd rfl hvw | exact absurd rfl hwu | decide

/-- No signed graph containing a negative triangle admits a `2`-positive switching function. -/
theorem not_hasKPositive_two_of_negTriangle {S : SignedGraph V} {a b c : V}
    (hab : S.ground.Adj a b) (hbc : S.ground.Adj b c) (hca : S.ground.Adj c a)
    (hneg : S.edgeSign hab * S.edgeSign hbc * S.edgeSign hca = -1) :
    ¬ HasKPositive S 2 := by
  intro hpos
  obtain ⟨ζ, hζ⟩ := (hasKPositive_def _ _).mp hpos
  have hsw := ((isKPositive_def _ _ _).mp hζ).1
  have hall := (isAllPos_iff _).mp ((isKPositive_def _ _ _).mp hζ).2
  have h1 : S.edgeSign hab * signUnit (dotProd (ζ a) (ζ b)) = 1 := hall hab
  have h2 : S.edgeSign hbc * signUnit (dotProd (ζ b) (ζ c)) = 1 := hall hbc
  have h3 : S.edgeSign hca * signUnit (dotProd (ζ c) (ζ a)) = 1 := hall hca
  have hprod : (S.edgeSign hab * S.edgeSign hbc * S.edgeSign hca) *
      (signUnit (dotProd (ζ a) (ζ b)) * signUnit (dotProd (ζ b) (ζ c)) *
        signUnit (dotProd (ζ c) (ζ a))) = 1 := by
    calc
      (S.edgeSign hab * S.edgeSign hbc * S.edgeSign hca) *
          (signUnit (dotProd (ζ a) (ζ b)) * signUnit (dotProd (ζ b) (ζ c)) *
            signUnit (dotProd (ζ c) (ζ a)))
          = (S.edgeSign hab * signUnit (dotProd (ζ a) (ζ b))) *
            (S.edgeSign hbc * signUnit (dotProd (ζ b) (ζ c))) *
            (S.edgeSign hca * signUnit (dotProd (ζ c) (ζ a))) := by ac_rfl
      _ = 1 * 1 * 1 := by rw [h1, h2, h3]
      _ = 1 := by simp
  have htri := omega2_triangle_one_switch_sign
    (((isKSwitching_def _ _ _).mp hsw).1 a)
    (((isKSwitching_def _ _ _).mp hsw).1 b)
    (((isKSwitching_def _ _ _).mp hsw).1 c)
    (((isKSwitching_def _ _ _).mp hsw).2 hab)
    (((isKSwitching_def _ _ _).mp hsw).2 hbc)
    (((isKSwitching_def _ _ _).mp hsw).2 hca)
  rw [hneg, htri, mul_one] at hprod
  exact absurd hprod (by decide)

/-- If `Σ` contains a negative triangle, then `bdim(Σ) ≥ 3`. -/
theorem negtriangle [Finite V] {S : SignedGraph V} {a b c : V}
    (hab : S.ground.Adj a b) (hbc : S.ground.Adj b c) (hca : S.ground.Adj c a)
    (hneg : S.edgeSign hab * S.edgeSign hbc * S.edgeSign hca = -1) :
    3 ≤ bdim S := by
  by_contra hlt
  have hle : bdim S ≤ 2 := by omega
  exact not_hasKPositive_two_of_negTriangle hab hbc hca hneg (lem_up S hle)

end NegTriangle

/-! ### 4. Theorem 2.14 (`cliquebound`): Non-Orthogonal Lines, Counterexamples, and Repair -/

section CliqueBound

/-- A finite set of nonzero vectors in `Ω^k` is pairwise non-orthogonal iff every pair (including
a vector with itself) has nonzero inner product. -/
def IsNonOrthogOmegaSet {k : ℕ} (S : Finset (Fin k → ℤ)) : Prop :=
  (∀ v ∈ S, IsOmegaVec v ∧ v ≠ 0) ∧ ∀ u ∈ S, ∀ v ∈ S, dotProd u v ≠ 0

theorem isNonOrthogOmegaSet_def {k : ℕ} (S : Finset (Fin k → ℤ)) :
    IsNonOrthogOmegaSet S ↔
      (∀ v ∈ S, IsOmegaVec v ∧ v ≠ 0) ∧ ∀ u ∈ S, ∀ v ∈ S, dotProd u v ≠ 0 := by rfl

/-- A finite set `L` of `1`-dimensional subspaces of `ℝ^k` generated by nonzero vectors in `Ω^k`
that are pairwise non-orthogonal. -/
def IsNonOrthogLineSet {k : ℕ} (L : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin k)))) : Prop :=
  (∀ ℓ ∈ L, ∃ v : Fin k → ℤ, IsOmegaVec v ∧ v ≠ 0 ∧ ℓ = Submodule.span ℝ {toEuclidean v}) ∧
    ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ∀ x ∈ ℓ₁, ∀ y ∈ ℓ₂, x ≠ 0 → y ≠ 0 → @inner ℝ _ _ x y ≠ 0

theorem isNonOrthogLineSet_def {k : ℕ} (L : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin k)))) :
    IsNonOrthogLineSet L ↔
      (∀ ℓ ∈ L, ∃ v : Fin k → ℤ, IsOmegaVec v ∧ v ≠ 0 ∧ ℓ = Submodule.span ℝ {toEuclidean v}) ∧
      ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ∀ x ∈ ℓ₁, ∀ y ∈ ℓ₂, x ≠ 0 → y ≠ 0 → @inner ℝ _ _ x y ≠ 0 := by rfl

private theorem span_toEuclidean_eq_iff {k : ℕ} {u v : Fin k → ℤ}
    (hu : IsOmegaVec u) (hu0 : u ≠ 0) (hv : IsOmegaVec v) (hv0 : v ≠ 0) :
    Submodule.span ℝ {toEuclidean u} = Submodule.span ℝ {toEuclidean v} ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    have hmem : toEuclidean u ∈ Submodule.span ℝ {toEuclidean v} := by
      rw [← h]; exact Submodule.subset_span rfl
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hv_ex : ∃ i : Fin k, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv0 (funext hall)
    obtain ⟨i₀, hi₀⟩ := hv_ex
    have hc_eq : c * (v i₀ : ℝ) = (u i₀ : ℝ) := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin k) ↦ w i₀) hc
      simpa [toEuclidean_apply] using this
    have hv_coord : v i₀ = -1 ∨ v i₀ = 1 := by
      rcases (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp hv i₀) with h' | h' | h'
      · exact Or.inl h'
      · exact absurd h' hi₀
      · exact Or.inr h'
    have hu_coord : u i₀ = -1 ∨ u i₀ = 0 ∨ u i₀ = 1 :=
      (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp hu i₀)
    have hc_vals : c = 1 ∨ c = -1 := by
      have hc0 : c ≠ 0 := by
        intro hc0; rw [hc0, zero_smul] at hc
        exact hu0 (toEuclidean_injective (hc.symm.trans (toEuclidean_zero k).symm))
      rcases hv_coord with hvi | hvi <;> rcases hu_coord with hui | hui | hui <;>
        (rw [hvi, hui] at hc_eq; norm_num at hc_eq)
      · left; linarith
      · exact absurd hc_eq hc0
      · right; linarith
      · right; linarith
      · exact absurd hc_eq hc0
      · left; linarith
    rcases hc_vals with rfl | rfl
    · left; rw [one_smul] at hc; exact toEuclidean_injective hc.symm
    · right; rw [neg_one_smul, ← toEuclidean_neg] at hc; exact toEuclidean_injective hc.symm
  · rintro (rfl | rfl)
    · rfl
    · rw [toEuclidean_neg]
      apply le_antisymm
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.neg_mem _ (Submodule.subset_span rfl)
      · rw [Submodule.span_singleton_le_iff_mem]
        have hmem : -toEuclidean v ∈ Submodule.span ℝ {-toEuclidean v} :=
          Submodule.subset_span (Set.mem_singleton _)
        simpa using Submodule.neg_mem _ hmem

/-- The finite set of all ternary vectors `Ω^k`. -/
noncomputable def omegaFinset (k : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun _ : Fin k ↦ ({-1, 0, 1} : Finset ℤ)

theorem mem_omegaFinset {k : ℕ} {v : Fin k → ℤ} :
    v ∈ omegaFinset k ↔ IsOmegaVec v := by
  simp only [omegaFinset, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton,
    isOmegaVec_def, isOmegaCoord_def]

theorem card_omegaFinset (k : ℕ) : (omegaFinset k).card = 3 ^ k := by
  simp [omegaFinset, Fintype.card_piFinset]

theorem card_omegaFinset_erase_zero (k : ℕ) : ((omegaFinset k).erase 0).card = 3 ^ k - 1 := by
  rw [Finset.card_erase_of_mem (mem_omegaFinset.mpr (isOmegaVec_zero k)), card_omegaFinset]

private theorem card_isNonOrthogOmegaSet_le {k : ℕ} {S : Finset (Fin k → ℤ)}
    (hS : IsNonOrthogOmegaSet S) : S.card ≤ 3 ^ k - 1 := by
  rw [← card_omegaFinset_erase_zero k]
  refine Finset.card_le_card fun v hv ↦ Finset.mem_erase.mpr
    ⟨(hS.1 v hv).2, mem_omegaFinset.mpr (hS.1 v hv).1⟩

private theorem card_isNonOrthogLineSet_le {k : ℕ}
    {L : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin k)))}
    (hL : IsNonOrthogLineSet L) : 2 * L.card ≤ 3 ^ k - 1 := by
  classical
  let S : Finset (Fin k → ℤ) :=
    ((omegaFinset k).erase 0).filter fun v ↦ Submodule.span ℝ {toEuclidean v} ∈ L
  have hS_le : S.card ≤ 3 ^ k - 1 :=
    le_trans (Finset.card_filter_le _ _) (by rw [card_omegaFinset_erase_zero])
  have hS_eq : S.card = 2 * L.card := by
    let f : (Fin k → ℤ) → Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
      fun v ↦ Submodule.span ℝ {toEuclidean v}
    have hmaps : ∀ v ∈ S, f v ∈ L := fun v hv ↦ (Finset.mem_filter.mp hv).2
    have hfib : ∀ ℓ ∈ L, (S.filter fun v ↦ f v = ℓ).card = 2 := by
      intro ℓ hℓ
      obtain ⟨v₀, hv₀Ω, hv₀ne, rfl⟩ := hL.1 ℓ hℓ
      have hne_neg : v₀ ≠ -v₀ := by
        intro h
        apply hv₀ne
        funext i
        have hi := congrFun h i
        simp only [Pi.neg_apply] at hi
        change v₀ i = 0
        omega
      have hset : S.filter (fun v ↦ f v = Submodule.span ℝ {toEuclidean v₀}) = {v₀, -v₀} := by
        ext v
        simp only [S, f, Finset.mem_filter, Finset.mem_erase, mem_omegaFinset,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨⟨hvne, hvΩ⟩, _⟩, hspan⟩
          exact (span_toEuclidean_eq_iff hvΩ hvne hv₀Ω hv₀ne).mp hspan
        · rintro (rfl | rfl)
          · exact ⟨⟨⟨hv₀ne, hv₀Ω⟩, hℓ⟩, rfl⟩
          · have hsp : Submodule.span ℝ {toEuclidean (-v₀)} =
                Submodule.span ℝ {toEuclidean v₀} :=
              (span_toEuclidean_eq_iff (isOmegaVec_neg_iff.mpr hv₀Ω)
                (neg_ne_zero.mpr hv₀ne) hv₀Ω hv₀ne).mpr (Or.inr rfl)
            exact ⟨⟨⟨neg_ne_zero.mpr hv₀ne, isOmegaVec_neg_iff.mpr hv₀Ω⟩, hsp ▸ hℓ⟩, hsp⟩
      rw [hset, Finset.card_pair hne_neg]
    calc
      S.card = (S.filter fun v ↦ f v ∈ L).card := by
        congr 1; exact (Finset.filter_true_of_mem hmaps).symm
      _ = ∑ ℓ ∈ L, (S.filter fun v ↦ f v = ℓ).card :=
        (Finset.sum_card_fiberwise_eq_card_filter S L f).symm
      _ = ∑ _ℓ ∈ L, 2 := Finset.sum_congr rfl hfib
      _ = 2 * L.card := by simp [mul_comm]
  omega

/-- `λ(k)`: the largest number of pairwise non-orthogonal lines generated by vectors in `Ω^k`. -/
noncomputable def maxNonOrthogLines (k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ L : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin k))),
    IsNonOrthogLineSet L ∧ L.card = n}

theorem maxNonOrthogLines_def (k : ℕ) :
    maxNonOrthogLines k =
      sSup {n : ℕ | ∃ L : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin k))),
        IsNonOrthogLineSet L ∧ L.card = n} := by rfl

/-- The largest number of pairwise non-orthogonal nonzero vectors in `Ω^k`. -/
noncomputable def maxNonOrthogVecs (k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ S : Finset (Fin k → ℤ), IsNonOrthogOmegaSet S ∧ S.card = n}

theorem maxNonOrthogVecs_def (k : ℕ) :
    maxNonOrthogVecs k =
      sSup {n : ℕ | ∃ S : Finset (Fin k → ℤ), IsNonOrthogOmegaSet S ∧ S.card = n} := by rfl

private theorem bddAbove_nonOrthogLines (k : ℕ) :
    BddAbove {n : ℕ | ∃ L : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin k))),
      IsNonOrthogLineSet L ∧ L.card = n} :=
  ⟨3 ^ k - 1, fun _ ⟨_, hL, hcard⟩ ↦ by have := card_isNonOrthogLineSet_le hL; omega⟩

private theorem bddAbove_nonOrthogVecs (k : ℕ) :
    BddAbove {n : ℕ | ∃ S : Finset (Fin k → ℤ), IsNonOrthogOmegaSet S ∧ S.card = n} :=
  ⟨3 ^ k - 1, fun _ ⟨_, hS, hcard⟩ ↦ hcard ▸ card_isNonOrthogOmegaSet_le hS⟩

theorem card_le_maxNonOrthogLines {k : ℕ}
    {L : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin k)))}
    (hL : IsNonOrthogLineSet L) : L.card ≤ maxNonOrthogLines k :=
  le_csSup (bddAbove_nonOrthogLines k) ⟨L, hL, rfl⟩

theorem card_le_maxNonOrthogVecs {k : ℕ} {S : Finset (Fin k → ℤ)}
    (hS : IsNonOrthogOmegaSet S) : S.card ≤ maxNonOrthogVecs k :=
  le_csSup (bddAbove_nonOrthogVecs k) ⟨S, hS, rfl⟩

theorem two_mul_maxNonOrthogLines_le (k : ℕ) : 2 * maxNonOrthogLines k ≤ 3 ^ k - 1 := by
  let A : Set ℕ := {n : ℕ | ∃ L : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin k))),
    IsNonOrthogLineSet L ∧ L.card = n}
  have hne : A.Nonempty := ⟨0, ∅, ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
    fun _ h ↦ absurd h (Finset.notMem_empty _)⟩, rfl⟩
  obtain ⟨L, hL, hcard⟩ := Nat.sSup_mem hne (bddAbove_nonOrthogLines k)
  rw [maxNonOrthogLines_def]
  change 2 * sSup A ≤ 3 ^ k - 1
  rw [← hcard]
  exact card_isNonOrthogLineSet_le hL

/-- The maximum number of pairwise non-orthogonal nonzero vectors in `Ω^k` equals `2 * λ(k)`. -/
theorem maxNonOrthogVecs_eq_two_mul (k : ℕ) :
    maxNonOrthogVecs k = 2 * maxNonOrthogLines k := by
  classical
  apply le_antisymm
  · rw [maxNonOrthogVecs_def]
    have hne0 : {n : ℕ | ∃ S : Finset (Fin k → ℤ), IsNonOrthogOmegaSet S ∧ S.card = n}.Nonempty :=
      ⟨0, ∅, ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
        fun _ h ↦ absurd h (Finset.notMem_empty _)⟩, rfl⟩
    apply csSup_le hne0
    rintro n ⟨S, hS, rfl⟩
    let f : (Fin k → ℤ) → Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
      fun v ↦ Submodule.span ℝ {toEuclidean v}
    let L := S.image f
    have hL : IsNonOrthogLineSet L := by
      refine ⟨fun ℓ hℓ ↦ ?_, fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ x hx y hy hx0 hy0 ↦ ?_⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hℓ
        exact ⟨v, (hS.1 v hv).1, (hS.1 v hv).2, rfl⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hℓ₁
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hℓ₂
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
        have ha : a ≠ 0 := fun h ↦ hx0 (by simp [h])
        have hb : b ≠ 0 := fun h ↦ hy0 (by simp [h])
        rw [real_inner_smul_left, real_inner_smul_right, inner_toEuclidean]
        exact mul_ne_zero ha (mul_ne_zero hb (Int.cast_ne_zero.mpr (hS.2 u hu v hv)))
    have hcard_S : S.card ≤ 2 * L.card := by
      have hmaps : S.filter (fun v ↦ f v ∈ L) = S :=
        Finset.filter_true_of_mem fun v hv ↦ Finset.mem_image_of_mem f hv
      rw [← hmaps, ← Finset.sum_card_fiberwise_eq_card_filter S L f]
      have hfib : ∀ ℓ ∈ L, (S.filter fun v ↦ f v = ℓ).card ≤ 2 := by
        intro ℓ hℓ
        obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hℓ
        have hsub : S.filter (fun v ↦ f v = f v₀) ⊆ {v₀, -v₀} := by
          intro v hv
          have hvS := (Finset.mem_filter.mp hv).1
          have hfeq := (Finset.mem_filter.mp hv).2
          have hpair := (span_toEuclidean_eq_iff (hS.1 v hvS).1 (hS.1 v hvS).2
            (hS.1 v₀ hv₀).1 (hS.1 v₀ hv₀).2).mp hfeq
          simp [hpair]
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      calc
        ∑ ℓ ∈ L, (S.filter fun v ↦ f v = ℓ).card ≤ ∑ _ℓ ∈ L, 2 := Finset.sum_le_sum hfib
        _ = 2 * L.card := by simp [mul_comm]
    exact le_trans hcard_S (Nat.mul_le_mul_left 2 (card_le_maxNonOrthogLines hL))
  · have hne : {n : ℕ | ∃ L : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin k))),
        IsNonOrthogLineSet L ∧ L.card = n}.Nonempty :=
      ⟨0, ∅, ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
        fun _ h ↦ absurd h (Finset.notMem_empty _)⟩, rfl⟩
    obtain ⟨L, hL, hcard⟩ := Nat.sSup_mem hne (bddAbove_nonOrthogLines k)
    let S : Finset (Fin k → ℤ) :=
      ((omegaFinset k).erase 0).filter fun v ↦ Submodule.span ℝ {toEuclidean v} ∈ L
    have hS : IsNonOrthogOmegaSet S := by
      refine ⟨fun v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
      · have h1 := (Finset.mem_filter.mp hv).1
        exact ⟨mem_omegaFinset.mp (Finset.mem_erase.mp h1).2, (Finset.mem_erase.mp h1).1⟩
      · have hu1 := (Finset.mem_filter.mp hu).1
        have hu2 := (Finset.mem_filter.mp hu).2
        have hv1 := (Finset.mem_filter.mp hv).1
        have hv2 := (Finset.mem_filter.mp hv).2
        have hne_u : toEuclidean u ≠ 0 := fun h ↦
          (Finset.mem_erase.mp hu1).1 (toEuclidean_injective (h.trans (toEuclidean_zero k).symm))
        have hne_v : toEuclidean v ≠ 0 := fun h ↦
          (Finset.mem_erase.mp hv1).1 (toEuclidean_injective (h.trans (toEuclidean_zero k).symm))
        have hinner := hL.2 _ hu2 _ hv2 (toEuclidean u) (Submodule.subset_span rfl)
          (toEuclidean v) (Submodule.subset_span rfl) hne_u hne_v
        rw [inner_toEuclidean] at hinner
        exact fun h0 ↦ hinner (by simp [h0])
    have hS_card : S.card = 2 * L.card := by
      let f : (Fin k → ℤ) → Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
        fun v ↦ Submodule.span ℝ {toEuclidean v}
      have hmaps : ∀ v ∈ S, f v ∈ L := fun v hv ↦ (Finset.mem_filter.mp hv).2
      have hfib : ∀ ℓ ∈ L, (S.filter fun v ↦ f v = ℓ).card = 2 := by
        intro ℓ hℓ
        obtain ⟨v₀, hv₀Ω, hv₀ne, rfl⟩ := hL.1 ℓ hℓ
        have hne_neg : v₀ ≠ -v₀ := fun h ↦ hv₀ne (funext fun i ↦ by
          have hi := congrFun h i
          simp only [Pi.neg_apply] at hi
          change v₀ i = 0
          omega)
        have hset : S.filter (fun v ↦ f v = Submodule.span ℝ {toEuclidean v₀}) = {v₀, -v₀} := by
          ext v
          simp only [S, f, Finset.mem_filter, Finset.mem_erase, mem_omegaFinset,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨⟨hvne, hvΩ⟩, _⟩, hspan⟩
            exact (span_toEuclidean_eq_iff hvΩ hvne hv₀Ω hv₀ne).mp hspan
          · rintro (rfl | rfl)
            · exact ⟨⟨⟨hv₀ne, hv₀Ω⟩, hℓ⟩, rfl⟩
            · have hsp : Submodule.span ℝ {toEuclidean (-v₀)} =
                  Submodule.span ℝ {toEuclidean v₀} :=
                (span_toEuclidean_eq_iff (isOmegaVec_neg_iff.mpr hv₀Ω)
                  (neg_ne_zero.mpr hv₀ne) hv₀Ω hv₀ne).mpr (Or.inr rfl)
              exact ⟨⟨⟨neg_ne_zero.mpr hv₀ne, isOmegaVec_neg_iff.mpr hv₀Ω⟩, hsp ▸ hℓ⟩, hsp⟩
        rw [hset, Finset.card_pair hne_neg]
      calc
        S.card = (S.filter fun v ↦ f v ∈ L).card := by
          congr 1; exact (Finset.filter_true_of_mem hmaps).symm
        _ = ∑ ℓ ∈ L, (S.filter fun v ↦ f v = ℓ).card :=
          (Finset.sum_card_fiberwise_eq_card_filter S L f).symm
        _ = ∑ _ℓ ∈ L, 2 := Finset.sum_congr rfl hfib
        _ = 2 * L.card := by simp [mul_comm]
    rw [maxNonOrthogLines_def, ← hcard, ← hS_card]
    exact card_le_maxNonOrthogVecs hS

private theorem padVec_dotProd {j k : ℕ} (hjk : j ≤ k) (u v : Fin j → ℤ) :
    dotProd (fun i : Fin k ↦ if h : i.1 < j then u ⟨i.1, h⟩ else 0)
      (fun i : Fin k ↦ if h : i.1 < j then v ⟨i.1, h⟩ else 0) = dotProd u v := by
  rw [dotProd_def, dotProd_def]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hjk)))]
  · rw [Finset.sum_image (Fin.castLE_injective hjk).injOn]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
  · intro i _ hi
    have hnot : ¬ i.1 < j := fun hlt ↦
      hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnot]

/-- `λ` is monotone: `j ≤ k → λ(j) ≤ λ(k)`. -/
theorem maxNonOrthogLines_mono {j k : ℕ} (hjk : j ≤ k) :
    maxNonOrthogLines j ≤ maxNonOrthogLines k := by
  suffices h : maxNonOrthogVecs j ≤ maxNonOrthogVecs k by
    rw [maxNonOrthogVecs_eq_two_mul, maxNonOrthogVecs_eq_two_mul] at h
    omega
  classical
  rw [maxNonOrthogVecs_def]
  have hne0 : {n : ℕ | ∃ S : Finset (Fin j → ℤ), IsNonOrthogOmegaSet S ∧ S.card = n}.Nonempty :=
    ⟨0, ∅, ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _)⟩, rfl⟩
  apply csSup_le hne0
  rintro n ⟨S, hS, rfl⟩
  let pad : (Fin j → ℤ) → (Fin k → ℤ) := fun u i ↦ if h : i.1 < j then u ⟨i.1, h⟩ else 0
  have hpad_inj : Function.Injective pad := by
    intro u v huv
    funext i
    have hi := congrFun huv (Fin.castLE hjk i)
    simpa [pad, i.2] using hi
  let S' := S.image pad
  have hS' : IsNonOrthogOmegaSet S' := by
    refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      refine ⟨(isOmegaVec_def _).mpr fun i ↦ ?_, fun h0 ↦ (hS.1 u hu).2 ?_⟩
      · simp only [pad]
        split_ifs with hi
        · exact (isOmegaVec_def _).mp (hS.1 u hu).1 ⟨i.1, hi⟩
        · exact isOmegaCoord_zero
      · exact hpad_inj (h0.trans (funext fun i ↦ by simp [pad]))
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw₂
      rw [padVec_dotProd hjk]
      exact hS.2 u hu v hv
  calc
    S.card = S'.card := (Finset.card_image_of_injective S hpad_inj).symm
    _ ≤ maxNonOrthogVecs k := card_le_maxNonOrthogVecs hS'

/-- `2 ^ (k - 1) ≤ λ(k)` for every `k ≥ 1`, witnessed by vectors in `{0, 1}^k` with first
coordinate `1`. -/
theorem two_pow_le_maxNonOrthogLines {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (k - 1) ≤ maxNonOrthogLines k := by
  classical
  let f : (Fin (k - 1) → Bool) → (Fin k → ℤ) := fun b i ↦
    if h : i.1 = 0 then 1 else if b ⟨i.1 - 1, by omega⟩ then 1 else 0
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ hb
    funext j
    have hj := congrFun hb ⟨j.1 + 1, by omega⟩
    simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel] at hj
    cases h1 : b₁ j <;> cases h2 : b₂ j <;> simp [h1, h2] at hj ⊢
  let L : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin k))) :=
    Finset.univ.image (fun b ↦ Submodule.span ℝ {toEuclidean (f b)})
  have hf_Ω : ∀ b, IsOmegaVec (f b) := fun b ↦ (isOmegaVec_def _).mpr fun i ↦ by
    simp only [f]; split_ifs <;> first | exact isOmegaCoord_one | exact isOmegaCoord_zero
  have hf_ne : ∀ b, f b ≠ 0 := fun b h0 ↦ by
    have := congrFun h0 ⟨0, hk⟩; simp [f] at this
  have hf_pos : ∀ b₁ b₂, 0 < dotProd (f b₁) (f b₂) := by
    intro b₁ b₂
    rw [dotProd_def]
    have h0 : (0 : ℤ) < f b₁ ⟨0, hk⟩ * f b₂ ⟨0, hk⟩ := by simp [f]
    have hge : ∀ i : Fin k, 0 ≤ f b₁ i * f b₂ i := fun i ↦ by
      simp only [f]; split_ifs <;> decide
    have hsingle := Finset.single_le_sum (fun i _ ↦ hge i) (Finset.mem_univ (⟨0, hk⟩ : Fin k))
    omega
  have hspan_inj : Function.Injective (fun b ↦ Submodule.span ℝ {toEuclidean (f b)}) := by
    intro b₁ b₂ h
    rcases (span_toEuclidean_eq_iff (hf_Ω b₁) (hf_ne b₁) (hf_Ω b₂) (hf_ne b₂)).mp h with h1 | h2
    · exact hf_inj h1
    · exfalso
      have := congrFun h2 ⟨0, hk⟩
      simp [f] at this
  have hL : IsNonOrthogLineSet L := by
    refine ⟨fun ℓ hℓ ↦ ?_, fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ x hx y hy hx0 hy0 ↦ ?_⟩
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hℓ
      exact ⟨f b, hf_Ω b, hf_ne b, rfl⟩
    · obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp hℓ₁
      obtain ⟨b₂, _, rfl⟩ := Finset.mem_image.mp hℓ₂
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have ha : a ≠ 0 := fun h ↦ hx0 (by simp [h])
      have hc : c ≠ 0 := fun h ↦ hy0 (by simp [h])
      rw [real_inner_smul_left, real_inner_smul_right, inner_toEuclidean]
      exact mul_ne_zero ha (mul_ne_zero hc (Int.cast_ne_zero.mpr (ne_of_gt (hf_pos b₁ b₂))))
  calc
    2 ^ (k - 1) = (Finset.univ : Finset (Fin (k - 1) → Bool)).card := by simp
    _ = L.card := (Finset.card_image_of_injective _ hspan_inj).symm
    _ ≤ maxNonOrthogLines k := card_le_maxNonOrthogLines hL

theorem exists_le_maxNonOrthogLines (t : ℕ) : ∃ k : ℕ, 1 ≤ k ∧ t ≤ maxNonOrthogLines k := by
  refine ⟨t + 1, by omega, le_trans ?_ (two_pow_le_maxNonOrthogLines (k := t + 1) (by omega))⟩
  simp only [Nat.add_sub_cancel]
  exact Nat.le_of_lt Nat.lt_two_pow_self

/-- `λ(1) = 1`. -/
theorem maxNonOrthogLines_one : maxNonOrthogLines 1 = 1 := by
  apply le_antisymm
  · have h := two_mul_maxNonOrthogLines_le 1
    omega
  · simpa using two_pow_le_maxNonOrthogLines (k := 1) le_rfl

/-- In dimension `2`, the maximum number of pairwise non-orthogonal lines in `Ω^2` is `2`. -/
theorem maxNonOrthogLines_two : maxNonOrthogLines 2 = 2 := by
  apply le_antisymm
  · suffices h : maxNonOrthogVecs 2 ≤ 4 by
      rw [maxNonOrthogVecs_eq_two_mul] at h; omega
    rw [maxNonOrthogVecs_def]
    have hne0 : {n : ℕ | ∃ S : Finset (Fin 2 → ℤ), IsNonOrthogOmegaSet S ∧ S.card = n}.Nonempty :=
      ⟨0, ∅, ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
        fun _ h ↦ absurd h (Finset.notMem_empty _)⟩, rfl⟩
    apply csSup_le hne0
    rintro n ⟨S, hS, rfl⟩
    let v1 : Fin 2 → ℤ := ![1, 0]
    let v2 : Fin 2 → ℤ := ![0, 1]
    let v3 : Fin 2 → ℤ := ![1, 1]
    let v4 : Fin 2 → ℤ := ![1, -1]
    have hmem_pair : ∀ v ∈ S, v ∈ ({v1, -v1} : Finset _) ∨ v ∈ ({v2, -v2} : Finset _) ∨
        v ∈ ({v3, -v3} : Finset _) ∨ v ∈ ({v4, -v4} : Finset _) := by
      intro v hv
      have hv0 := (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp (hS.1 v hv).1 0)
      have hv1 := (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp (hS.1 v hv).1 1)
      have hne := (hS.1 v hv).2
      rcases hv0 with h0 | h0 | h0 <;> rcases hv1 with h1 | h1 | h1
      · right; right; left; apply Finset.mem_insert_of_mem; apply Finset.mem_singleton.mpr
        funext i; fin_cases i <;> simp [v3, h0, h1]
      · left; apply Finset.mem_insert_of_mem; apply Finset.mem_singleton.mpr
        funext i; fin_cases i <;> simp [v1, h0, h1]
      · right; right; right; apply Finset.mem_insert_of_mem; apply Finset.mem_singleton.mpr
        funext i; fin_cases i <;> simp [v4, h0, h1]
      · right; left; apply Finset.mem_insert_of_mem; apply Finset.mem_singleton.mpr
        funext i; fin_cases i <;> simp [v2, h0, h1]
      · exact absurd (funext fun i ↦ by fin_cases i <;> simp [h0, h1]) hne
      · right; left
        have heq : v = v2 := funext fun i ↦ by fin_cases i <;> simp [v2, h0, h1]
        rw [heq]; exact Finset.mem_insert_self v2 {-v2}
      · right; right; right
        have heq : v = v4 := funext fun i ↦ by fin_cases i <;> simp [v4, h0, h1]
        rw [heq]; exact Finset.mem_insert_self v4 {-v4}
      · left
        have heq : v = v1 := funext fun i ↦ by fin_cases i <;> simp [v1, h0, h1]
        rw [heq]; exact Finset.mem_insert_self v1 {-v1}
      · right; right; left
        have heq : v = v3 := funext fun i ↦ by fin_cases i <;> simp [v3, h0, h1]
        rw [heq]; exact Finset.mem_insert_self v3 {-v3}
    have hdisj12 : ¬ ((∃ u ∈ S, u ∈ ({v1, -v1} : Finset _)) ∧
        ∃ w ∈ S, w ∈ ({v2, -v2} : Finset _)) := by
      rintro ⟨⟨u, hu, hu1⟩, ⟨w, hw, hw2⟩⟩
      have hdot := hS.2 u hu w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hw2
      rcases hu1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;>
        exact hdot (by simp [dotProd_def, Fin.sum_univ_two, v1, v2])
    have hdisj34 : ¬ ((∃ u ∈ S, u ∈ ({v3, -v3} : Finset _)) ∧
        ∃ w ∈ S, w ∈ ({v4, -v4} : Finset _)) := by
      rintro ⟨⟨u, hu, hu3⟩, ⟨w, hw, hw4⟩⟩
      have hdot := hS.2 u hu w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu3 hw4
      rcases hu3 with rfl | rfl <;> rcases hw4 with rfl | rfl <;>
        exact hdot (by simp [dotProd_def, Fin.sum_univ_two, v3, v4])
    have hpair_union_le : ∀ (a b : Fin 2 → ℤ), (({a, -a} : Finset _) ∪ {b, -b}).card ≤ 4 := by
      intro a b
      have h1 : ({a, -a} : Finset _).card ≤ 2 := Finset.card_le_two
      have h2 : ({b, -b} : Finset _).card ≤ 2 := Finset.card_le_two
      have hu := Finset.card_union_le ({a, -a} : Finset _) ({b, -b} : Finset _)
      omega
    by_cases h1 : ∃ u ∈ S, u ∈ ({v1, -v1} : Finset _) <;>
    by_cases h3 : ∃ u ∈ S, u ∈ ({v3, -v3} : Finset _)
    · have hsub : S ⊆ ({v1, -v1} : Finset _) ∪ {v3, -v3} := fun v hv ↦ by
        rcases hmem_pair v hv with h | h | h | h
        · exact Finset.mem_union_left _ h
        · exact absurd ⟨h1, v, hv, h⟩ hdisj12
        · exact Finset.mem_union_right _ h
        · exact absurd ⟨h3, v, hv, h⟩ hdisj34
      exact le_trans (Finset.card_le_card hsub) (hpair_union_le v1 v3)
    · have hsub : S ⊆ ({v1, -v1} : Finset _) ∪ {v4, -v4} := fun v hv ↦ by
        rcases hmem_pair v hv with h | h | h | h
        · exact Finset.mem_union_left _ h
        · exact absurd ⟨h1, v, hv, h⟩ hdisj12
        · exact absurd ⟨v, hv, h⟩ h3
        · exact Finset.mem_union_right _ h
      exact le_trans (Finset.card_le_card hsub) (hpair_union_le v1 v4)
    · have hsub : S ⊆ ({v2, -v2} : Finset _) ∪ {v3, -v3} := fun v hv ↦ by
        rcases hmem_pair v hv with h | h | h | h
        · exact absurd ⟨v, hv, h⟩ h1
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h
        · exact absurd ⟨h3, v, hv, h⟩ hdisj34
      exact le_trans (Finset.card_le_card hsub) (hpair_union_le v2 v3)
    · have hsub : S ⊆ ({v2, -v2} : Finset _) ∪ {v4, -v4} := fun v hv ↦ by
        rcases hmem_pair v hv with h | h | h | h
        · exact absurd ⟨v, hv, h⟩ h1
        · exact Finset.mem_union_left _ h
        · exact absurd ⟨v, hv, h⟩ h3
        · exact Finset.mem_union_right _ h
      exact le_trans (Finset.card_le_card hsub) (hpair_union_le v2 v4)
  · simpa using two_pow_le_maxNonOrthogLines (k := 2) (by decide)

/-- The generalized inverse `λ⁻¹(t) = min {k ≥ 1 | λ(k) ≥ t}`. -/
noncomputable def lambdaInv (t : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ t ≤ maxNonOrthogLines k}

theorem lambdaInv_def (t : ℕ) :
    lambdaInv t = sInf {k : ℕ | 1 ≤ k ∧ t ≤ maxNonOrthogLines k} := by rfl

theorem one_le_lambdaInv (t : ℕ) : 1 ≤ lambdaInv t := by
  rw [lambdaInv_def]
  have hne : {k : ℕ | 1 ≤ k ∧ t ≤ maxNonOrthogLines k}.Nonempty := exists_le_maxNonOrthogLines t
  exact (Nat.sInf_mem hne).1

theorem le_maxNonOrthogLines_lambdaInv (t : ℕ) : t ≤ maxNonOrthogLines (lambdaInv t) := by
  rw [lambdaInv_def]
  have hne : {k : ℕ | 1 ≤ k ∧ t ≤ maxNonOrthogLines k}.Nonempty := exists_le_maxNonOrthogLines t
  exact (Nat.sInf_mem hne).2

theorem lambdaInv_le_iff {k t : ℕ} (hk : 1 ≤ k) :
    lambdaInv t ≤ k ↔ t ≤ maxNonOrthogLines k :=
  ⟨fun h ↦ le_trans (le_maxNonOrthogLines_lambdaInv t) (maxNonOrthogLines_mono h),
   fun h ↦ by rw [lambdaInv_def]; exact Nat.sInf_le ⟨hk, h⟩⟩

/-- Clique-number lower bound for `pureSbdim`: `λ⁻¹(⌈ω(G)/2⌉) ≤ pureSbdim(Σ)` holds for every
finite signed graph `Σ`. -/
theorem cliquebound_pureSbdim {V : Type*} [Finite V] (S : SignedGraph V) :
    lambdaInv ((S.ground.cliqueNum + 1) / 2) ≤ pureSbdim S := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let k := pureSbdim S
  have hk : 1 ≤ k := one_le_pureSbdim S
  rw [lambdaInv_le_iff hk]
  obtain ⟨ζ, hζ⟩ := (hasStrongKPositive_def _ _).mp (hasStrongKPositive_pureSbdim S)
  have hpos := (isKPositive_iff _ _ _).mp ((isStrongKPositive_def _ _ _).mp hζ).1
  have hinj := ((isStrongKPositive_def _ _ _).mp hζ).2
  obtain ⟨C, hC⟩ := S.ground.exists_isNClique_cliqueNum
  by_cases hC_le : C.card ≤ 1
  · rw [hC.card_eq] at hC_le
    have hdiv : (S.ground.cliqueNum + 1) / 2 ≤ 1 := by omega
    exact le_trans hdiv (le_trans (by simp [maxNonOrthogLines_one]) (maxNonOrthogLines_mono hk))
  · let T := C.image ζ
    have hT : IsNonOrthogOmegaSet T := by
      refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        refine ⟨hpos.1 u, fun h0 ↦ ?_⟩
        have hgt : 1 < C.card := by omega
        obtain ⟨v, hv, huv⟩ := Finset.exists_mem_ne hgt u
        have hadj : S.ground.Adj u v := hC.isClique hu hv huv.symm
        have hdot := hpos.2 hadj
        rw [h0, dotProd_zero_left, mul_zero] at hdot
        exact lt_irrefl 0 hdot
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw₁
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw₂
        by_cases huv : u = v
        · subst huv
          have hgt : 1 < C.card := by omega
          obtain ⟨w, hw, huw⟩ := Finset.exists_mem_ne hgt u
          have hadj : S.ground.Adj u w := hC.isClique hu hw huw.symm
          have hne0 : ζ u ≠ 0 := fun h0 ↦ by
            have hdot := hpos.2 hadj
            rw [h0, dotProd_zero_left, mul_zero] at hdot
            exact lt_irrefl 0 hdot
          exact mt (dotProd_self_eq_zero_iff (ζ u)).mp hne0
        · have hadj : S.ground.Adj u v := hC.isClique hu hv huv
          have hdot := hpos.2 hadj
          intro h0
          rw [h0, mul_zero] at hdot
          exact lt_irrefl 0 hdot
    have hle : C.card ≤ maxNonOrthogVecs k := by
      rw [← Finset.card_image_of_injective C hinj]
      exact card_le_maxNonOrthogVecs hT
    rw [hC.card_eq, maxNonOrthogVecs_eq_two_mul] at hle
    omega

/-- Clique-number lower bound for `sbdim`: if `Σ` is not all-positive, then
`λ⁻¹(⌈ω(G)/2⌉) ≤ sbdim(Σ)`. -/
theorem cliquebound_sbdim {V : Type*} [Finite V] (S : SignedGraph V) (h : ¬ IsAllPos S) :
    lambdaInv ((S.ground.cliqueNum + 1) / 2) ≤ sbdim S := by
  rw [sbdim_of_not_isAllPos h]
  exact cliquebound_pureSbdim S

/-- Balanced counterexample to the `bdim` clique lower bound: for `+K_3`,
`bdim(+K_3) = 1 < 2 = λ⁻¹(⌈ω(K_3)/2⌉)`. -/
theorem cliquebound_counterexample_allPos :
    let S : SignedGraph (Fin 3) := (⊤ : SimpleGraph (Fin 3)).toAllPos
    bdim S < lambdaInv ((S.ground.cliqueNum + 1) / 2) := by
  intro S
  have hbdim : bdim S = 1 :=
    (thm4_bdim S).mpr ((isBalanced_def S).mpr fun _ c _ ↦ walkSign_toAllPos _ c)
  have hclq : S.ground.cliqueNum = 3 := by
    change (⊤ : SimpleGraph (Fin 3)).cliqueNum = 3
    rw [SimpleGraph.cliqueNum_top]
    simp
  have hlam : lambdaInv ((S.ground.cliqueNum + 1) / 2) = 2 := by
    rw [hclq]
    change lambdaInv 2 = 2
    apply le_antisymm
    · exact (lambdaInv_le_iff (by decide : 1 ≤ 2)).mpr (by rw [maxNonOrthogLines_two])
    · by_contra hlt
      have hle : lambdaInv 2 ≤ 1 := by omega
      have h2 := (lambdaInv_le_iff le_rfl).mp hle
      rw [maxNonOrthogLines_one] at h2
      omega
  rw [hbdim, hlam]
  decide

/-- Unbalanced counterexample to the `bdim` clique lower bound: `K_27` with a single negative edge
is unbalanced and has `bdim = 3`, yet `λ(3) ≤ 13 < 14 = ⌈27/2⌉`, so `λ⁻¹(⌈ω/2⌉) ≥ 4 > 3`. -/
theorem cliquebound_counterexample_unbalanced :
    ∃ S : SignedGraph (Fin 27),
      ¬ IsBalanced S ∧ bdim S = 3 ∧ bdim S < lambdaInv ((S.ground.cliqueNum + 1) / 2) := by
  classical
  let S : SignedGraph (Fin 27) :=
    { ground := ⊤
      sign := fun e ↦ if e.1 = s((0 : Fin 27), (1 : Fin 27)) then -1 else 1 }
  have h01 : S.ground.Adj 0 1 := by decide
  have h12 : S.ground.Adj 1 2 := by decide
  have h20 : S.ground.Adj 2 0 := by decide
  have hneg : S.edgeSign h01 * S.edgeSign h12 * S.edgeSign h20 = -1 := by
    simp [S, edgeSign_def]
  have hunbal : ¬ IsBalanced S := not_isBalanced_of_negTriangle h01 h12 h20 hneg
  have hge3 : 3 ≤ bdim S := negtriangle h01 h12 h20 hneg
  let ζ : Fin 27 → Fin 3 → ℤ := fun v ↦
    if v = 0 then ![-1, 1, 1] else if v = 1 then ![1, 1, -1] else ![1, 1, 1]
  have hle3 : bdim S ≤ 3 := by
    refine bdim_le_of_hasKPositive (by decide) ((hasKPositive_def _ _).mpr
      ⟨ζ, (isKPositive_iff _ _ _).mpr ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩⟩)
    · refine (isOmegaVec_def _).mpr fun i ↦ ?_
      simp only [ζ]
      split_ifs <;> fin_cases i <;>
        first | exact isOmegaCoord_one | exact isOmegaCoord_neg_one
    · by_cases hu0 : u = 0
      · subst hu0
        by_cases hv1 : v = 1
        · subst hv1
          have hs : S.edgeSign huv = -1 := by simp [S, edgeSign_def]
          rw [hs]; simp [ζ, dotProd_def, Fin.sum_univ_three]
        · have hv0 : v ≠ 0 := huv.symm
          have hs : S.edgeSign huv = 1 := by
            simp only [S, edgeSign_def, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
            simp [hv1, hv0]
          rw [hs]; simp [ζ, hv1, hv0, dotProd_def, Fin.sum_univ_three]
      · by_cases hu1 : u = 1
        · subst hu1
          by_cases hv0 : v = 0
          · subst hv0
            have hs : S.edgeSign huv = -1 := by
              simp [S, edgeSign_def, Sym2.eq_swap]
            rw [hs]; simp [ζ, dotProd_def, Fin.sum_univ_three]
          · have hv1 : v ≠ 1 := huv.symm
            have hs : S.edgeSign huv = 1 := by
              simp only [S, edgeSign_def, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
              simp [hv0, hv1]
            rw [hs]; simp [ζ, hv0, hv1, dotProd_def, Fin.sum_univ_three]
        · have hs : S.edgeSign huv = 1 := by
            simp only [S, edgeSign_def, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
            simp [hu0, hu1]
          rw [hs]
          by_cases hv0 : v = 0
          · subst hv0; simp [ζ, hu0, hu1, dotProd_def, Fin.sum_univ_three]
          · by_cases hv1 : v = 1
            · subst hv1; simp [ζ, hu0, hu1, dotProd_def, Fin.sum_univ_three]
            · simp [ζ, hu0, hu1, hv0, hv1, dotProd_def, Fin.sum_univ_three]
  have hbdim : bdim S = 3 := le_antisymm hle3 hge3
  have hclq : S.ground.cliqueNum = 27 := by
    change (⊤ : SimpleGraph (Fin 27)).cliqueNum = 27
    rw [SimpleGraph.cliqueNum_top]
    simp
  have hgt3 : 3 < lambdaInv ((S.ground.cliqueNum + 1) / 2) := by
    rw [hclq]
    change 3 < lambdaInv 14
    by_contra hle
    have hle' : lambdaInv 14 ≤ 3 := by omega
    have h14 := (lambdaInv_le_iff (by decide : 1 ≤ 3)).mp hle'
    have hbound := two_mul_maxNonOrthogLines_le 3
    omega
  exact ⟨S, hunbal, hbdim, by omega⟩

end CliqueBound

/-! ### 5. Theorem 2.16 (`logbound`): Logarithmic Lower Bound and `C_8^-` Attainment -/

section LogBound

/-- Exact natural-number cardinality lower bound for `pureSbdim`: if `Σ` has no isolated vertices,
then `|V| + 1 ≤ 3 ^ pureSbdim Σ`. -/
theorem logbound_nat_pureSbdim {V : Type*} [Fintype V] (S : SignedGraph V)
    (hnoiso : ∀ v : V, ∃ w : V, S.ground.Adj v w) :
    Fintype.card V + 1 ≤ 3 ^ pureSbdim S := by
  classical
  let k := pureSbdim S
  obtain ⟨ζ, hζ⟩ := (hasStrongKPositive_def _ _).mp (hasStrongKPositive_pureSbdim S)
  have hsw := ((isKPositive_def _ _ _).mp ((isStrongKPositive_def _ _ _).mp hζ).1).1
  have hinj := ((isStrongKPositive_def _ _ _).mp hζ).2
  have hsub : Finset.univ.image ζ ⊆ (omegaFinset k).erase 0 := by
    intro w hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_erase.mpr ⟨fun h0 ↦ ?_,
      mem_omegaFinset.mpr (((isKSwitching_def _ _ _).mp hsw).1 v)⟩
    obtain ⟨u, huv⟩ := hnoiso v
    exact rmk_zero hsw h0 u huv
  have hcard : Fintype.card V ≤ 3 ^ k - 1 := by
    calc
      Fintype.card V = (Finset.univ.image ζ).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ((omegaFinset k).erase 0).card := Finset.card_le_card hsub
      _ = 3 ^ k - 1 := card_omegaFinset_erase_zero k
  have h3pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  change Fintype.card V + 1 ≤ 3 ^ k
  omega

/-- Logarithmic lower bound for `pureSbdim`: if `Σ` has no isolated vertices, then
`log_3 (|V| + 1) ≤ pureSbdim Σ`. -/
theorem logbound_pureSbdim {V : Type*} [Fintype V] (S : SignedGraph V)
    (hnoiso : ∀ v : V, ∃ w : V, S.ground.Adj v w) :
    Real.logb 3 ((Fintype.card V : ℝ) + 1) ≤ (pureSbdim S : ℝ) := by
  have hnat := logbound_nat_pureSbdim S hnoiso
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) + 1 := by positivity
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 3) hpos]
  rw [Real.rpow_natCast]
  exact_mod_cast hnat

/-- Logarithmic lower bound for `sbdim`: if `Σ` has no isolated vertices and is not all-positive,
then `log_3 (|V| + 1) ≤ sbdim Σ`. -/
theorem logbound_sbdim {V : Type*} [Fintype V] (S : SignedGraph V)
    (hnoiso : ∀ v : V, ∃ w : V, S.ground.Adj v w) (hnotpos : ¬ IsAllPos S) :
    Real.logb 3 ((Fintype.card V : ℝ) + 1) ≤ (sbdim S : ℝ) := by
  rw [sbdim_of_not_isAllPos hnotpos]
  exact logbound_pureSbdim S hnoiso

/-- All-positive counterexample to the unconditional `sbdim` logarithmic bound: `+K_3` has `3`
non-isolated vertices, yet `sbdim(+K_3) = 1 < log_3 4`. -/
theorem logbound_counterexample_allPos :
    let S : SignedGraph (Fin 3) := (⊤ : SimpleGraph (Fin 3)).toAllPos
    (∀ v : Fin 3, ∃ w : Fin 3, S.ground.Adj v w) ∧
    (sbdim S : ℝ) < Real.logb 3 ((Fintype.card (Fin 3) : ℝ) + 1) := by
  intro S
  refine ⟨fun v ↦ ?_, ?_⟩
  · fin_cases v
    · exact ⟨1, by change (0 : Fin 3) ≠ 1; decide⟩
    · exact ⟨0, by change (1 : Fin 3) ≠ 0; decide⟩
    · exact ⟨0, by change (2 : Fin 3) ≠ 0; decide⟩
  · have hsb : sbdim S = 1 := sbdim_of_isAllPos (isAllPos_toAllPos _)
    rw [hsb]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one]
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 3) (by norm_num : (0 : ℝ) < 3 + 1)]
    norm_num

/-- The unbalanced 8-cycle `C_8^-` with only edge `{7, 0}` positive and the other 7 edges
negative. -/
def negCycle8 : SignedGraph (Fin 8) where
  ground := cycleGraph 8
  sign e := if e.1 = s((7 : Fin 8), (0 : Fin 8)) then 1 else -1

/-- An explicit injective `2`-positive switching function for `negCycle8`. -/
def negCycle8Zeta : Fin 8 → Fin 2 → ℤ
  | 0 => ![1, 0]
  | 1 => ![-1, 0]
  | 2 => ![1, -1]
  | 3 => ![-1, 1]
  | 4 => ![0, -1]
  | 5 => ![0, 1]
  | 6 => ![-1, -1]
  | 7 => ![1, 1]

/-- Sharpness of the logarithmic lower bound: `negCycle8` satisfies
`sbdim(C_8^-) = 2 = log_3(8 + 1)`. -/
theorem ex_negCycle8_logbound :
    IsStrongKPositive negCycle8 2 negCycle8Zeta ∧
    sbdim negCycle8 = 2 ∧
    (sbdim negCycle8 : ℝ) = Real.logb 3 ((Fintype.card (Fin 8) : ℝ) + 1) := by
  have hinj : Function.Injective negCycle8Zeta := by
    intro u v huv
    fin_cases u <;> fin_cases v
    all_goals first
      | rfl
      | (exfalso; have h0 := congrFun huv 0; have h1 := congrFun huv 1
         simp [negCycle8Zeta] at h0 h1)
  have hstrong : IsStrongKPositive negCycle8 2 negCycle8Zeta := by
    rw [isStrongKPositive_def, isKPositive_iff]
    refine ⟨⟨fun v ↦ (isOmegaVec_def _).mpr fun i ↦ ?_, fun u v h ↦ ?_⟩, hinj⟩
    · fin_cases v <;> fin_cases i <;>
        first | exact isOmegaCoord_one | exact isOmegaCoord_zero | exact isOmegaCoord_neg_one
    · have hadj : u - v = 1 ∨ v - u = 1 :=
        (SimpleGraph.cycleGraph_adj (n := 6)).mp h
      fin_cases u <;> fin_cases v
      all_goals first
        | (exfalso; exact absurd hadj (by decide))
        | (simp [negCycle8, negCycle8Zeta, edgeSign_def, dotProd_def, Fin.sum_univ_two])
  have hnotpos : ¬ IsAllPos negCycle8 := by
    intro hall
    have h01 : negCycle8.ground.Adj 0 1 := by
      change (cycleGraph 8).Adj 0 1; rw [SimpleGraph.cycleGraph_adj]; decide
    have h1 := (isAllPos_iff _).mp hall h01
    have h2 : negCycle8.edgeSign h01 = -1 := by simp [negCycle8, edgeSign_def]
    rw [h2] at h1
    exact absurd h1 (by decide)
  have hnoiso : ∀ v : Fin 8, ∃ w : Fin 8, negCycle8.ground.Adj v w := fun v ↦
    ⟨v + 1, by change (cycleGraph 8).Adj v (v + 1); rw [SimpleGraph.cycleGraph_adj]; simp⟩
  have hle : sbdim negCycle8 ≤ 2 :=
    sbdim_le_of_hasStrongKPositive (by decide) ((hasStrongKPositive_def _ _).mpr ⟨_, hstrong⟩)
  have hge : 2 ≤ sbdim negCycle8 := by
    have hnat := logbound_nat_pureSbdim negCycle8 hnoiso
    rw [← sbdim_of_not_isAllPos hnotpos, Fintype.card_fin] at hnat
    by_contra hlt
    have h1 : sbdim negCycle8 ≤ 1 := by omega
    have hpow : 3 ^ sbdim negCycle8 ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) h1
    omega
  have hsb : sbdim negCycle8 = 2 := le_antisymm hle hge
  have hlog : (sbdim negCycle8 : ℝ) = Real.logb 3 ((Fintype.card (Fin 8) : ℝ) + 1) := by
    rw [hsb]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have h9 : (8 : ℝ) + 1 = (3 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h9, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 3), mul_one]
    norm_num
  exact ⟨hstrong, hsb, hlog⟩

end LogBound

end Papers.arxiv_2208_00149

end
