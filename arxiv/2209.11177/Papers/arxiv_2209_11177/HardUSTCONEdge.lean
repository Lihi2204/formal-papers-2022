module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Amarilli, "Uniform Reliability for
   Unbounded Homomorphism-Closed Graph Queries", arXiv:2209.11177,
   https://arxiv.org/abs/2209.11177. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11177.ProbUSTCON
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `#P`-Hardness of Edge-Probabilistic `1,η-U-ST-CON` (Proposition 2.6)

Formalizes **Proposition 2.6** (`\label{prp:hard1q}`, `ustcon.tex:18–25`, Provan–Ball 1983) of
Antoine Amarilli, *"Uniform Reliability for Unbounded Homomorphism-Closed Graph Queries"*
(`arXiv:2209.11177`), establishing `RatCountingTuringHard encProbUSTCON (ustconProb 1 eta)` for
every fixed rational `0 < eta < 1` via length-2 parallel-path subdivision and iterated rational
Lagrange interpolation in `(δ^a, δ^b, δ^k)` (`δ = 1 - eta ^ 2`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2209_11177

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Computability Polynomial Turing.MultiTapeTM

/-! ### Proposition 2.6: `#P`-hardness of `1,η-U-ST-CON` (Provan–Ball 1983, `ustcon.tex:18–25`) -/

/-- Core two-terminal graph built from `H : FinSimpleGraph` by shifting `H.W` by `+ 2` and adding
source `r = 0` connected to all shifted vertices and sink `s = 1` connected to all shifted
vertices. -/
def provanBallCore (H : FinSimpleGraph) : ProbUSTCONInput :=
  let ws := (H.W.sort (· ≤ ·)).map (· + 2)
  let es := (ws.map (0, ·)) ++ (ws.map (1, ·)) ++
    (H.F.sort prodNatLe).map fun e ↦ (e.1 + 2, e.2 + 2)
  mkProbUSTCON (mkFinSimpleGraph (0 :: 1 :: ws) es) 0 1

/-- Multiplicity assigned to a core edge `e` of `provanBallCore H` at parameters `(b, a, k)`:
`b` on `(0, w)`, `a + (|W| - deg_H(w - 2)) * k` on `(1, w)`, and `k` on shifted edges of `H`. -/
def provanBallMult (H : FinSimpleGraph) (b a k : ℕ) (e : ℕ × ℕ) : ℕ :=
  if e.1 = 0 then b
  else if e.1 = 1 then a + (H.W.card - H.deg (e.2 - 2)) * k
  else k

/-- Provan–Ball length-2 parallel-path graph `H̃_{b, a, k}` reducing `H.inducedEdgeCount n 0` to
`ustconProb 1 eta`. -/
def provanBallGadget (H : FinSimpleGraph) (b a k : ℕ) : ProbUSTCONInput :=
  subdivideGraph (provanBallCore H) (b + a + H.W.card * k + k) (provanBallMult H b a k)

/-- Internal connected-component reliability factor `f_S(p, z)` for a shifted vertex subset
`S ⊆ H.W`: probability that in `(insert 0 (S.image (· + 2)), A₁ ∪ A₂)` (with source-edge failure
`p` and internal-edge failure `z`), `0` reaches every shifted vertex of `S`. -/
noncomputable def compFactor (H : FinSimpleGraph) (S : Finset ℕ) (p z : ℚ) : ℚ := by
  classical
  let Er := S.image fun w ↦ (0, w + 2)
  let EF := (H.inducedEdges S).image fun e ↦ (e.1 + 2, e.2 + 2)
  let VS := insert 0 (S.image (· + 2))
  exact ∑ A₁ ∈ Er.powerset, ∑ A₂ ∈ EF.powerset,
    (1 - p) ^ A₁.card * p ^ (Er.card - A₁.card) *
    ((1 - z) ^ A₂.card * z ^ (EF.card - A₂.card)) *
    (if ∀ w ∈ S, graphConn VS (A₁ ∪ A₂) 0 (w + 2) then 1 else 0)

private lemma finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, coeff_add, ih]

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (x : ℚ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, eval_add, ih]

/-- As a function of `p` (for fixed `z : ℚ`), `compFactor H S · z` is generated by a polynomial of
`natDegree ≤ S.card` with constant term `1`. -/
theorem compFactor_poly (H : FinSimpleGraph) (S : Finset ℕ) (z : ℚ) :
    ∃ P : ℚ[X], P.natDegree ≤ S.card ∧ P.coeff 0 = 1 ∧
      ∀ p : ℚ, P.eval p = compFactor H S p z := by
  classical
  let Er := S.image fun w ↦ (0, w + 2)
  let EF := (H.inducedEdges S).image fun e ↦ (e.1 + 2, e.2 + 2)
  let VS := insert 0 (S.image (· + 2))
  have hEr_card : Er.card = S.card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ by simp at h; omega
  let cTerm (A₁ A₂ : Finset (ℕ × ℕ)) : ℚ :=
    (1 - z) ^ A₂.card * z ^ (EF.card - A₂.card) *
      if ∀ w ∈ S, graphConn VS (A₁ ∪ A₂) 0 (w + 2) then 1 else 0
  let P : ℚ[X] := ∑ A₁ ∈ Er.powerset, ∑ A₂ ∈ EF.powerset,
    (1 - X) ^ A₁.card * X ^ (Er.card - A₁.card) * C (cTerm A₁ A₂)
  refine ⟨P, ?_, ?_, fun p ↦ by
    simp only [P, cTerm, compFactor, Er, EF, VS, eval_finset_sum, eval_mul, eval_pow, eval_sub,
      eval_one, eval_X, eval_C, mul_assoc]⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun A₁ hA₁ ↦
      natDegree_sum_le_of_forall_le _ _ fun A₂ _ ↦ ?_
    have hle : A₁.card ≤ Er.card := Finset.card_le_card (Finset.mem_powerset.mp hA₁)
    have hd1 : ((1 - X : ℚ[X]) ^ A₁.card).natDegree ≤ A₁.card :=
      (natDegree_pow_le).trans (by
        have : (1 - X : ℚ[X]).natDegree ≤ 1 :=
          (natDegree_sub_le 1 X).trans (by simp [natDegree_X])
        nlinarith)
    calc (((1 - X : ℚ[X]) ^ A₁.card * X ^ (Er.card - A₁.card)) * C (cTerm A₁ A₂)).natDegree
        ≤ ((1 - X : ℚ[X]) ^ A₁.card * X ^ (Er.card - A₁.card)).natDegree +
            (C (cTerm A₁ A₂)).natDegree := natDegree_mul_le
      _ ≤ ((1 - X : ℚ[X]) ^ A₁.card).natDegree + (X ^ (Er.card - A₁.card) : ℚ[X]).natDegree + 0 :=
          Nat.add_le_add natDegree_mul_le (le_of_eq (natDegree_C _))
      _ ≤ A₁.card + (Er.card - A₁.card) := by
          simpa only [add_zero] using Nat.add_le_add hd1 (natDegree_X_pow_le _)
      _ = S.card := by omega
  · rw [coeff_zero_eq_eval_zero]
    simp only [P, cTerm, eval_finset_sum, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C,
      sub_zero, one_pow, one_mul]
    rw [Finset.sum_eq_single Er (fun A₁ hA₁ hne ↦ Finset.sum_eq_zero fun A₂ _ ↦ by
        have hlt : A₁.card < Er.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hA₁, hne⟩)
        rw [zero_pow (by omega), zero_mul]) (by simp)]
    have hconn_if : ∀ A₂ ∈ EF.powerset,
        (1 - z) ^ A₂.card * z ^ (EF.card - A₂.card) *
          (if ∀ w ∈ S, graphConn VS (Er ∪ A₂) 0 (w + 2) then (1 : ℚ) else 0) =
        (1 - z) ^ A₂.card * (1 - (1 - z)) ^ (EF.card - A₂.card) := fun A₂ _ ↦ by
      have hc : ∀ w ∈ S, graphConn VS (Er ∪ A₂) 0 (w + 2) :=
        fun w hw ↦ graphConn_of_adj (by simp [VS]) (by simp [VS, hw])
          (Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hw)))
      rw [ite_eq_left hc, mul_one, sub_sub_cancel]
    simp only [Nat.sub_self, pow_zero, one_mul]
    rw [Finset.sum_congr rfl hconn_if, sum_powerset_bernoulli]

/-- Exact trivariate expansion of `1 - ustconProb 1 eta (provanBallGadget H b a k)`. -/
theorem one_sub_ustconProb_provanBallGadget (eta : ℚ) (H : FinSimpleGraph) (b a k : ℕ) :
    let δ : ℚ := 1 - eta ^ 2
    let p : ℚ := δ ^ b
    let q : ℚ := δ ^ a
    let z : ℚ := δ ^ k
    let Δ : ℕ := H.W.card
    1 - ustconProb 1 eta (provanBallGadget H b a k) =
      ∑ S ∈ H.W.powerset,
        q ^ S.card * p ^ (Δ - S.card) * z ^ (Δ * S.card - 2 * (H.inducedEdges S).card) *
        compFactor H S p z := by
  classical
  intro δ p q z Δ
  set X := provanBallCore H
  set W' := H.W.image (· + 2)
  let ErAll := H.W.image fun w ↦ (0, w + 2)
  let EsAll := H.W.image fun w ↦ (1, w + 2)
  let EFAll := H.F.image fun e ↦ (e.1 + 2, e.2 + 2)
  have hcore_eq : ∃ h0 h1, X = ⟨mkFinSimpleGraph
      (0 :: 1 :: (H.W.sort (· ≤ ·)).map (· + 2))
      (((H.W.sort (· ≤ ·)).map (· + 2)).map (0, ·) ++
        ((H.W.sort (· ≤ ·)).map (· + 2)).map (1, ·) ++
        (H.F.sort prodNatLe).map fun e ↦ (e.1 + 2, e.2 + 2)),
      0, 1, h0, h1, Nat.zero_ne_one⟩ :=
    ⟨mem_mkFinSimpleGraph_W (by simp), mem_mkFinSimpleGraph_W (by simp),
      mkProbUSTCON_of_valid _ _ Nat.zero_ne_one⟩
  have hXW : X.G.W = insert 0 (insert 1 W') ∧ X.r = 0 ∧ X.s = 1 := by
    obtain ⟨_, _, hX⟩ := hcore_eq; rw [hX]
    refine ⟨?_, rfl, rfl⟩
    ext v; simp [W']
  have hXF : X.G.F = ErAll ∪ EsAll ∪ EFAll := by
    obtain ⟨_, _, hX⟩ := hcore_eq
    ext f; rw [hX]
    simp only [mkFinSimpleGraph_F, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq,
      List.mem_append, List.mem_cons, Finset.mem_sort, Finset.mem_union, ErAll, EsAll, EFAll,
      Finset.mem_image]
    constructor
    · rintro ⟨f₀, ⟨(⟨_, ⟨w, hw, rfl⟩, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, rfl⟩) | ⟨e, he, rfl⟩, _⟩, rfl⟩
      · exact Or.inl (Or.inl ⟨w, hw, by simp⟩)
      · exact Or.inl (Or.inr ⟨w, hw, by simp⟩)
      · have hlt : e.1 + 2 < e.2 + 2 := Nat.add_lt_add_right (H.valid he).2.2 2
        exact Or.inr ⟨e, he, (ite_eq_left hlt).symm⟩
    · rintro ((⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨e, he, rfl⟩)
      · exact ⟨(0, w + 2), ⟨Or.inl (Or.inl ⟨w + 2, ⟨w, hw, rfl⟩, rfl⟩),
          Or.inl rfl, Or.inr (Or.inr ⟨w, hw, rfl⟩), by omega⟩, by simp⟩
      · exact ⟨(1, w + 2), ⟨Or.inl (Or.inr ⟨w + 2, ⟨w, hw, rfl⟩, rfl⟩),
          Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨w, hw, rfl⟩), by omega⟩, by simp⟩
      · obtain ⟨h1, h2, hlt⟩ := H.valid he
        exact ⟨(e.1 + 2, e.2 + 2), ⟨Or.inr ⟨e, he, rfl⟩,
          Or.inr (Or.inr ⟨e.1, h1, rfl⟩), Or.inr (Or.inr ⟨e.2, h2, rfl⟩), by omega⟩,
          ite_eq_left (by omega)⟩
  have hmult_le : ∀ e ∈ X.G.F, provanBallMult H b a k e ≤ b + a + Δ * k + k := fun e _ ↦ by
    unfold provanBallMult
    split_ifs
    · omega
    · have hmul := Nat.mul_le_mul_right k (Nat.sub_le Δ (H.deg (e.2 - 2)))
      linarith
    · omega
  rw [provanBallGadget, ustconProb_subdivideGraph 1 eta X _ _ hmult_le]
  dsimp only
  simp only [one_mul, one_pow, sub_self]
  rw [Finset.sum_eq_single X.G.W (fun V' hV' hne ↦ by
      have hlt : V'.card < X.G.W.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hV', hne⟩)
      rw [zero_pow (by omega), zero_mul]) (by simp),
    Nat.sub_self, pow_zero, one_mul, hXW.2.1, hXW.2.2]
  let fail (e : ℕ × ℕ) : ℚ := δ ^ provanBallMult H b a k e
  change 1 - ∑ A ∈ X.G.F.powerset,
    (∏ e ∈ A, (1 - fail e)) * (∏ e ∈ X.G.F \ A, fail e) *
      (if graphConn X.G.W A 0 1 then 1 else 0) = _
  have htot : (1 : ℚ) = ∑ A ∈ X.G.F.powerset,
      (∏ e ∈ A, (1 - fail e)) * (∏ e ∈ X.G.F \ A, fail e) := by
    rw [sum_powerset_prod_sdiff]; simp
  have hsub_tot : 1 - (∑ A ∈ X.G.F.powerset,
      (∏ e ∈ A, (1 - fail e)) * (∏ e ∈ X.G.F \ A, fail e) *
        if graphConn X.G.W A 0 1 then 1 else 0) =
      ∑ A ∈ X.G.F.powerset,
        ((∏ e ∈ A, (1 - fail e)) * (∏ e ∈ X.G.F \ A, fail e) -
          (∏ e ∈ A, (1 - fail e)) * (∏ e ∈ X.G.F \ A, fail e) *
            if graphConn X.G.W A 0 1 then 1 else 0) := by
    rw [Finset.sum_sub_distrib, ← htot]
  rw [hsub_tot]
  have hcomp : ∑ A ∈ X.G.F.powerset,
      ((∏ e ∈ A, (1 - fail e)) * (∏ e ∈ X.G.F \ A, fail e) -
        (∏ e ∈ A, (1 - fail e)) * (∏ e ∈ X.G.F \ A, fail e) *
          if graphConn X.G.W A 0 1 then 1 else 0) =
      ∑ S ∈ H.W.powerset, ∑ A ∈ X.G.F.powerset,
        (∏ e ∈ A, (1 - fail e)) * (∏ e ∈ X.G.F \ A, fail e) *
        (if ¬ graphConn X.G.W A 0 1 ∧ H.W.filter (fun w ↦ graphConn X.G.W A 0 (w + 2)) = S
         then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.sum_eq_single (H.W.filter fun w ↦ graphConn X.G.W A 0 (w + 2))
      (fun S _ hne ↦ by simp [hne.symm])
      (fun h ↦ absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) h)]
    by_cases hc : graphConn X.G.W A 0 1 <;> simp [hc]
  rw [hcomp]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSsub : S ⊆ H.W := Finset.mem_powerset.mp hS
  -- Partition `X.G.F` into active-free `F_free`, forbidden `F_forb`, and internal `F_in`
  let ErIn := S.image fun w ↦ (0, w + 2)
  let EFIn := (H.inducedEdges S).image fun e ↦ (e.1 + 2, e.2 + 2)
  let ErOut := (H.W \ S).image fun w ↦ (0, w + 2)
  let EsIn := S.image fun w ↦ (1, w + 2)
  let EFCut := (H.cutEdges S).image fun e ↦ (e.1 + 2, e.2 + 2)
  let EsOut := (H.W \ S).image fun w ↦ (1, w + 2)
  let EFOut := (H.inducedEdges (H.W \ S)).image fun e ↦ (e.1 + 2, e.2 + 2)
  let Fin_ := ErIn ∪ EFIn
  let Fforb := ErOut ∪ EsIn ∪ EFCut
  let Ffree := EsOut ∪ EFOut
  have hF_part : X.G.F = Fin_ ∪ Fforb ∪ Ffree := by
    ext f
    rw [hXF]
    simp only [Fin_, Fforb, Ffree, ErAll, EsAll, EFAll, ErIn, ErOut, EsIn, EsOut, EFIn, EFCut,
      EFOut, FinSimpleGraph.mem_inducedEdges, FinSimpleGraph.mem_cutEdges, Finset.mem_union,
      Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ((⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨e, he, rfl⟩)
      · by_cases hs : w ∈ S
        · exact Or.inl (Or.inl (Or.inl ⟨w, hs, rfl⟩))
        · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨w, ⟨hw, hs⟩, rfl⟩)))
      · by_cases hs : w ∈ S
        · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨w, hs, rfl⟩)))
        · exact Or.inr (Or.inl ⟨w, ⟨hw, hs⟩, rfl⟩)
      · have h1W := (H.valid he).1; have h2W := (H.valid he).2.1
        by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S
        · exact Or.inl (Or.inl (Or.inr ⟨e, ⟨he, h1, h2⟩, rfl⟩))
        · exact Or.inl (Or.inr (Or.inr ⟨e, ⟨he, Or.inl ⟨h1, h2⟩⟩, rfl⟩))
        · exact Or.inl (Or.inr (Or.inr ⟨e, ⟨he, Or.inr ⟨h1, h2⟩⟩, rfl⟩))
        · exact Or.inr (Or.inr ⟨e, ⟨he, ⟨h1W, h1⟩, ⟨h2W, h2⟩⟩, rfl⟩)
    · rintro (((⟨w, hs, rfl⟩ | ⟨e, ⟨he, _⟩, rfl⟩) |
        ((⟨w, ⟨hw, _⟩, rfl⟩ | ⟨w, hs, rfl⟩) | ⟨e, ⟨he, _⟩, rfl⟩)) |
        (⟨w, ⟨hw, _⟩, rfl⟩ | ⟨e, ⟨he, _⟩, rfl⟩))
      · exact Or.inl (Or.inl ⟨w, hSsub hs, rfl⟩)
      · exact Or.inr ⟨e, he, rfl⟩
      · exact Or.inl (Or.inl ⟨w, hw, rfl⟩)
      · exact Or.inl (Or.inr ⟨w, hSsub hs, rfl⟩)
      · exact Or.inr ⟨e, he, rfl⟩
      · exact Or.inl (Or.inr ⟨w, hw, rfl⟩)
      · exact Or.inr ⟨e, he, rfl⟩
  have hd_in_forb : Disjoint Fin_ Fforb := by
    refine Finset.disjoint_left.mpr fun f h1 h2 ↦ ?_
    simp only [Fin_, Fforb, ErIn, EFIn, ErOut, EsIn, EFCut, FinSimpleGraph.mem_inducedEdges,
      FinSimpleGraph.mem_cutEdges, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff] at h1 h2
    rcases h1 with ⟨w, hw, rfl⟩ | ⟨e, ⟨_, e1, e2⟩, rfl⟩ <;>
      rcases h2 with (⟨w', ⟨_, hnw⟩, heq⟩ | ⟨w', _, heq⟩) | ⟨e', ⟨_, hcut⟩, heq⟩ <;>
      simp only [Prod.mk.injEq] at heq <;> (try omega)
    · have : w' = w := by omega
      exact hnw (this ▸ hw)
    · have : e' = e := Prod.ext (by omega) (by omega); subst this; tauto
  have hd_free : Disjoint (Fin_ ∪ Fforb) Ffree := by
    refine Finset.disjoint_left.mpr fun f h1 h2 ↦ ?_
    simp only [Fin_, Fforb, Ffree, ErIn, EFIn, ErOut, EsIn, EFCut, EsOut, EFOut,
      FinSimpleGraph.mem_inducedEdges, FinSimpleGraph.mem_cutEdges, Finset.mem_union,
      Finset.mem_image, Finset.mem_sdiff] at h1 h2
    rcases h2 with ⟨w, ⟨_, hnw⟩, rfl⟩ | ⟨e, ⟨_, ⟨_, hn1⟩, ⟨_, hn2⟩⟩, rfl⟩
    · rcases h1 with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ((⟨_, _, h⟩ | ⟨w', hw', h⟩) | ⟨_, _, h⟩) <;>
        simp only [Prod.mk.injEq] at h <;> (try omega)
      have : w = w' := by omega
      exact hnw (this ▸ hw')
    · rcases h1 with (⟨_, _, h⟩ | ⟨e', ⟨_, s1, _⟩, h⟩) |
        ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨e', ⟨_, hc⟩, h⟩) <;>
        simp only [Prod.mk.injEq] at h <;> (try omega)
      · have : e.1 = e'.1 := by omega
        exact hn1 (this ▸ s1)
      · have : e' = e := Prod.ext (by omega) (by omega); subst this; tauto
  set VS := insert 0 (S.image (· + 2))
  -- Exact event characterization on `A ⊆ X.G.F`
  have hevent_iff : ∀ A ⊆ X.G.F,
      (¬ graphConn X.G.W A 0 1 ∧ H.W.filter (fun w ↦ graphConn X.G.W A 0 (w + 2)) = S) ↔
      (A ∩ Fforb = ∅ ∧ ∀ w ∈ S, graphConn VS (A ∩ Fin_) 0 (w + 2)) := by
    intro A hA
    have hno_cross : A ∩ Fforb = ∅ →
        ∀ u ∈ VS, ∀ v ∈ X.G.W, v ∉ VS → ¬ graphAdj A u v := by
      intro hforb0 u hu v hv hnv hadj
      have hcut_mem : ∀ {f : ℕ × ℕ}, f ∈ A → ((f.1 ∈ VS ∧ f.2 ∉ VS) ∨ (f.1 ∉ VS ∧ f.2 ∈ VS)) →
          False := by
        intro f hfA hcr
        have hfF : f ∈ Fin_ ∪ Fforb ∪ Ffree := hF_part ▸ hA hfA
        rcases Finset.mem_union.mp hfF with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · rcases Finset.mem_union.mp h1 with hr | he
            · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr
              simp [VS, hw] at hcr
            · obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp he
              obtain ⟨_, s1, s2⟩ := Finset.mem_filter.mp he'
              have k1 : e.1 + 2 ∈ VS := by simp [VS, s1]
              have k2 : e.2 + 2 ∈ VS := by simp [VS, s2]
              dsimp at hcr; tauto
          · exact Finset.notMem_empty f (hforb0 ▸ Finset.mem_inter.mpr ⟨hfA, h2⟩)
        · rcases Finset.mem_union.mp h3 with hs | he
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
            have hnw := (Finset.mem_sdiff.mp hw).2
            have h1n : (1 : ℕ) ∉ VS := by simp [VS]
            have hwn : w + 2 ∉ VS := by simp [VS, hnw]
            dsimp at hcr; tauto
          · obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp he
            obtain ⟨_, h1s, h2s⟩ := Finset.mem_filter.mp he'
            have n1 := (Finset.mem_sdiff.mp h1s).2
            have n2 := (Finset.mem_sdiff.mp h2s).2
            have k1 : e.1 + 2 ∉ VS := by simp [VS, n1]
            have k2 : e.2 + 2 ∉ VS := by simp [VS, n2]
            dsimp at hcr; tauto
      rcases hadj with h1 | h2
      · exact hcut_mem h1 (Or.inl ⟨hu, hnv⟩)
      · exact hcut_mem h2 (Or.inr ⟨hnv, hu⟩)
    constructor
    · rintro ⟨hn01, hreach⟩
      have hreach_iff : ∀ w ∈ H.W, graphConn X.G.W A 0 (w + 2) ↔ w ∈ S := fun w hw ↦ by
        rw [← hreach, Finset.mem_filter]; exact (and_iff_right hw).symm
      have hforb0 : A ∩ Fforb = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun f hf ↦ ?_
        obtain ⟨hfA, hfF⟩ := Finset.mem_inter.mp hf
        rcases Finset.mem_union.mp hfF with h12 | hcut
        · rcases Finset.mem_union.mp h12 with hr | hs
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr
            obtain ⟨hwW, hnw⟩ := Finset.mem_sdiff.mp hw
            have hc : graphConn X.G.W A 0 (w + 2) := graphConn_of_adj
              (by simp [hXW.1]) (by simp [hXW.1, W', hwW]) (Or.inl hfA)
            exact hnw ((hreach_iff w hwW).mp hc)
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
            have hc0w := (hreach_iff w (hSsub hw)).mpr hw
            exact hn01 (hc0w.trans (graphConn_of_adj
              (by simp [hXW.1, W', hSsub hw]) (by simp [hXW.1]) (Or.inr hfA)))
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hcut
          obtain ⟨heF, ⟨s1, n2⟩ | ⟨n1, s2⟩⟩ := Finset.mem_filter.mp he
          · have hc := ((hreach_iff e.1 (hSsub s1)).mpr s1).trans (graphConn_of_adj
              (by simp [hXW.1, W', (H.valid heF).1])
              (by simp [hXW.1, W', (H.valid heF).2.1]) (Or.inl hfA))
            exact n2 ((hreach_iff e.2 (H.valid heF).2.1).mp hc)
          · have hc := ((hreach_iff e.2 (hSsub s2)).mpr s2).trans (graphConn_of_adj
              (by simp [hXW.1, W', (H.valid heF).2.1])
              (by simp [hXW.1, W', (H.valid heF).1]) (Or.inr hfA))
            exact n1 ((hreach_iff e.1 (H.valid heF).1).mp hc)
      refine ⟨hforb0, fun w hw ↦ ?_⟩
      have ⟨p₀, hpne, hph, hpl, hpm, hpc⟩ := (hreach_iff w (hSsub hw)).mpr hw
      have hstay : ∀ (l : List ℕ), (∀ z ∈ l, z ∈ X.G.W) → l.IsChain (graphAdj A) →
          ∀ x ∈ l.head?, x ∈ VS → ∀ z ∈ l, z ∈ VS := by
        intro l
        induction l with
        | nil => intro _ _ _ hx; simp at hx
        | cons z tail ih =>
          cases tail with
          | nil =>
            intro _ _ x hx hxS u hu
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq,
              List.mem_singleton] at hx hu
            subst hx; subst hu; exact hxS
          | cons y rs =>
            intro hm hc x hx hxS u hu
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
            subst hx
            obtain ⟨hadj, hcrs⟩ := List.isChain_cons_cons.mp hc
            have hyS : y ∈ VS := by
              by_contra hny; exact hno_cross hforb0 z hxS y (hm y (by simp)) hny hadj
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hxS
            · exact ih (fun q hq ↦ hm q (List.mem_cons_of_mem z hq)) hcrs y rfl hyS u hu'
      have hallVS : ∀ v ∈ p₀, v ∈ VS := hstay p₀ hpm hpc 0 hph (by simp [VS])
      refine ⟨p₀, hpne, hph, hpl, hallVS, ?_⟩
      rw [List.isChain_iff_getElem] at hpc ⊢
      intro i hi
      have h1S := hallVS p₀[i] (List.getElem_mem (by omega))
      have h2S := hallVS p₀[i + 1] (List.getElem_mem hi)
      have hinFin : ∀ {f : ℕ × ℕ}, f ∈ A → f.1 ∈ VS → f.2 ∈ VS → f ∈ A ∩ Fin_ := by
        intro f hfA k1 k2
        refine Finset.mem_inter.mpr ⟨hfA, ?_⟩
        rcases Finset.mem_union.mp (hF_part ▸ hA hfA) with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact h1
          · exact absurd (Finset.mem_inter.mpr ⟨hfA, h2⟩) (by simp [hforb0])
        · rcases Finset.mem_union.mp h3 with hs | he
          · obtain ⟨w', _, rfl⟩ := Finset.mem_image.mp hs; simp [VS] at k1
          · obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp he
            have n1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he').2.1).2
            simp [VS, n1] at k1
      exact (hpc i hi).imp (fun h ↦ hinFin h h1S h2S) (fun h ↦ hinFin h h2S h1S)
    · rintro ⟨hforb0, hallS⟩
      have hVS_sub : VS ⊆ X.G.W := fun v hv ↦ by
        simp only [VS, hXW.1, W', Finset.mem_insert, Finset.mem_image] at hv ⊢
        rcases hv with rfl | ⟨w, hw, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨w, hSsub hw, rfl⟩)
      refine ⟨not_graphConn_of_cut (by simp [VS]) (by simp [VS]) (hno_cross hforb0), ?_⟩
      ext w
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, hc⟩
        by_contra hnw
        exact not_graphConn_of_cut (by simp [VS]) (by simp [VS, hnw]) (hno_cross hforb0) hc
      · intro hw
        exact ⟨hSsub hw, (hallS w hw).mono hVS_sub Finset.inter_subset_left⟩
  -- Factor the sum over `A ∈ X.G.F.powerset` along `Fin_`, `Fforb`, `Ffree`
  have hfactor : ∑ A ∈ X.G.F.powerset,
      (∏ e ∈ A, (1 - fail e)) * (∏ e ∈ X.G.F \ A, fail e) *
      (if ¬ graphConn X.G.W A 0 1 ∧ H.W.filter (fun w ↦ graphConn X.G.W A 0 (w + 2)) = S
       then 1 else 0) =
      (∏ e ∈ Fforb, fail e) *
      (∑ B ∈ Fin_.powerset, (∏ e ∈ B, (1 - fail e)) * (∏ e ∈ Fin_ \ B, fail e) *
        (if ∀ w ∈ S, graphConn VS B 0 (w + 2) then 1 else 0)) *
      (∑ C ∈ Ffree.powerset, (∏ e ∈ C, (1 - fail e)) * (∏ e ∈ Ffree \ C, fail e)) := by
    have hsplit {B C : Finset (ℕ × ℕ)} (hd : Disjoint B C) (g : Finset (ℕ × ℕ) → Finset (ℕ × ℕ) →
      ℚ) :
        ∑ U ∈ (B ∪ C).powerset, g (U ∩ B) (U ∩ C) =
          ∑ U₁ ∈ B.powerset, ∑ U₂ ∈ C.powerset, g U₁ U₂ := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun U _ ↦ (U ∩ B, U ∩ C))
        (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
        (fun U₁ h₁ U₂ h₂ h ↦ by
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          rw [← Finset.inter_eq_left.mpr (Finset.mem_powerset.mp h₁),
            ← Finset.inter_eq_left.mpr (Finset.mem_powerset.mp h₂),
            Finset.inter_union_distrib_left, Finset.inter_union_distrib_left, h1, h2])
        (fun ⟨U₁, U₂⟩ h ↦ by
          obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp h
          have s1 := Finset.mem_powerset.mp h₁; have s2 := Finset.mem_powerset.mp h₂
          have d1 : U₂ ∩ B = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left s2 hd.symm)
          have d2 : U₁ ∩ C = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left s1 hd)
          refine ⟨U₁ ∪ U₂, Finset.mem_powerset.mpr (Finset.union_subset_union s1 s2), ?_⟩
          simp [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr s1,
            Finset.inter_eq_left.mpr s2, d1, d2])
        (fun _ _ ↦ rfl)
    have hrw_term : ∀ A ∈ X.G.F.powerset,
        (∏ e ∈ A, (1 - fail e)) * (∏ e ∈ X.G.F \ A, fail e) *
          (if ¬ graphConn X.G.W A 0 1 ∧ H.W.filter (fun w ↦ graphConn X.G.W A 0 (w + 2)) = S
           then 1 else 0) =
        ((∏ e ∈ (A ∩ (Fin_ ∪ Fforb)) ∩ Fin_, (1 - fail e)) *
          (∏ e ∈ Fin_ \ ((A ∩ (Fin_ ∪ Fforb)) ∩ Fin_), fail e) *
          if ∀ w ∈ S, graphConn VS ((A ∩ (Fin_ ∪ Fforb)) ∩ Fin_) 0 (w + 2) then 1 else 0) *
        ((∏ e ∈ (A ∩ (Fin_ ∪ Fforb)) ∩ Fforb, (1 - fail e)) *
          (∏ e ∈ Fforb \ ((A ∩ (Fin_ ∪ Fforb)) ∩ Fforb), fail e) *
          if (A ∩ (Fin_ ∪ Fforb)) ∩ Fforb = ∅ then 1 else 0) *
        ((∏ e ∈ A ∩ Ffree, (1 - fail e)) * (∏ e ∈ Ffree \ (A ∩ Ffree), fail e)) := by
      intro A hA
      have hA' := Finset.mem_powerset.mp hA
      have hi1 : (A ∩ (Fin_ ∪ Fforb)) ∩ Fin_ = A ∩ Fin_ := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_left]
      have hi2 : (A ∩ (Fin_ ∪ Fforb)) ∩ Fforb = A ∩ Fforb := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_right]
      rw [hi1, hi2]
      have hAu : A = A ∩ Fin_ ∪ A ∩ Fforb ∪ A ∩ Ffree := by
        rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left, ← hF_part,
          Finset.inter_eq_left.mpr hA']
      have hSu : X.G.F \ A = (Fin_ \ (A ∩ Fin_)) ∪ (Fforb \ (A ∩ Fforb)) ∪
          (Ffree \ (A ∩ Ffree)) := by
        ext x; rw [hF_part]
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
        by_cases hxA : x ∈ A <;> simp [hxA]
      have hpA : ∏ e ∈ A, (1 - fail e) = (∏ e ∈ A ∩ Fin_, (1 - fail e)) *
          (∏ e ∈ A ∩ Fforb, (1 - fail e)) * (∏ e ∈ A ∩ Ffree, (1 - fail e)) := by
        conv_lhs => rw [hAu]
        rw [Finset.prod_union (hd_free.mono
            (Finset.union_subset_union Finset.inter_subset_right Finset.inter_subset_right)
            Finset.inter_subset_right),
          Finset.prod_union (hd_in_forb.mono Finset.inter_subset_right Finset.inter_subset_right)]
      have hpS : ∏ e ∈ X.G.F \ A, fail e = (∏ e ∈ Fin_ \ (A ∩ Fin_), fail e) *
          (∏ e ∈ Fforb \ (A ∩ Fforb), fail e) * (∏ e ∈ Ffree \ (A ∩ Ffree), fail e) := by
        conv_lhs => rw [hSu]
        rw [Finset.prod_union (hd_free.mono
            (Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset)
            Finset.sdiff_subset),
          Finset.prod_union (hd_in_forb.mono Finset.sdiff_subset Finset.sdiff_subset)]
      have hev := hevent_iff A hA'
      rw [hpA, hpS]
      by_cases c1 : A ∩ Fforb = ∅ <;> by_cases c2 : ∀ w ∈ S, graphConn VS (A ∩ Fin_) 0 (w + 2)
      · rw [ite_eq_left (hev.mpr ⟨c1, c2⟩), ite_eq_left c2, ite_eq_left c1]; ring
      · have hn : ¬ (¬ graphConn X.G.W A 0 1 ∧
            H.W.filter (fun w ↦ graphConn X.G.W A 0 (w + 2)) = S) := fun h ↦ c2 (hev.mp h).2
        rw [ite_eq_right hn, ite_eq_right c2]; ring
      · have hn : ¬ (¬ graphConn X.G.W A 0 1 ∧
            H.W.filter (fun w ↦ graphConn X.G.W A 0 (w + 2)) = S) := fun h ↦ c1 (hev.mp h).1
        rw [ite_eq_right hn, ite_eq_right c1]; ring
      · have hn : ¬ (¬ graphConn X.G.W A 0 1 ∧
            H.W.filter (fun w ↦ graphConn X.G.W A 0 (w + 2)) = S) := fun h ↦ c1 (hev.mp h).1
        rw [ite_eq_right hn, ite_eq_right c1]; ring
    let fIn (B₁ : Finset (ℕ × ℕ)) : ℚ :=
      (∏ e ∈ B₁, (1 - fail e)) * (∏ e ∈ Fin_ \ B₁, fail e) *
        if ∀ w ∈ S, graphConn VS B₁ 0 (w + 2) then 1 else 0
    let fFb (B₂ : Finset (ℕ × ℕ)) : ℚ :=
      (∏ e ∈ B₂, (1 - fail e)) * (∏ e ∈ Fforb \ B₂, fail e) *
        if B₂ = ∅ then 1 else 0
    let fFr (C : Finset (ℕ × ℕ)) : ℚ :=
      (∏ e ∈ C, (1 - fail e)) * (∏ e ∈ Ffree \ C, fail e)
    rw [Finset.sum_congr rfl hrw_term]
    conv_lhs => rw [hF_part]
    rw [hsplit hd_free (fun AB C ↦ fIn (AB ∩ Fin_) * fFb (AB ∩ Fforb) * fFr C)]
    have hstep1 : (∑ AB ∈ (Fin_ ∪ Fforb).powerset, ∑ C ∈ Ffree.powerset,
        fIn (AB ∩ Fin_) * fFb (AB ∩ Fforb) * fFr C) =
        ∑ AB ∈ (Fin_ ∪ Fforb).powerset,
          fIn (AB ∩ Fin_) * fFb (AB ∩ Fforb) * ∑ C ∈ Ffree.powerset, fFr C :=
      Finset.sum_congr rfl fun AB _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hstep1, ← Finset.sum_mul,
      hsplit hd_in_forb (fun B₁ B₂ ↦ fIn B₁ * fFb B₂)]
    have hstep2 : (∑ B₁ ∈ Fin_.powerset, ∑ B₂ ∈ Fforb.powerset, fIn B₁ * fFb B₂) =
        (∑ B₁ ∈ Fin_.powerset, fIn B₁) * (∑ B₂ ∈ Fforb.powerset, fFb B₂) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hforb_sum : (∑ B₂ ∈ Fforb.powerset, fFb B₂) = ∏ e ∈ Fforb, fail e := by
      rw [Finset.sum_eq_single ∅ (fun _ _ h ↦ by simp [fFb, h]) (by simp)]; simp [fFb]
    rw [hstep2, hforb_sum]
    dsimp only [fIn, fFr]; ring
  rw [hfactor]
  -- Evaluate the three factors: `Ffree` gives `1`, `Fforb` gives `q^|S| p^{Δ-|S|}
  -- z^{Δ|S|-2|E(S)|}`,
  -- `Fin_` gives `compFactor H S p z`
  have hfree_eq : (∑ C ∈ Ffree.powerset, (∏ e ∈ C, (1 - fail e)) * (∏ e ∈ Ffree \ C, fail e)) =
    1 := by
    rw [sum_powerset_prod_sdiff]; simp
  have hforb_eq : ∏ e ∈ Fforb, fail e =
      q ^ S.card * p ^ (Δ - S.card) * z ^ (Δ * S.card - 2 * (H.inducedEdges S).card) := by
    have hd1 : Disjoint ErOut EsIn := by
      rw [Finset.disjoint_left]; intro f h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; simp at h
    have hd2 : Disjoint (ErOut ∪ EsIn) EFCut := by
      rw [Finset.disjoint_left]; intro f h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
      rcases Finset.mem_union.mp h1 with h | h <;>
        (obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h; simp only [Prod.mk.injEq] at heq; omega)
    rw [Finset.prod_union hd2, Finset.prod_union hd1]
    have hp1 : ∏ e ∈ ErOut, fail e = p ^ (Δ - S.card) := by
      rw [Finset.prod_image fun _ _ _ _ h ↦ by simp at h; omega]
      have : ∀ w ∈ H.W \ S, fail (0, w + 2) = p := fun _ _ ↦ by simp [fail, provanBallMult, p]
      rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_sdiff_of_subset hSsub]
    have hp2 : ∏ e ∈ EsIn, fail e =
        q ^ S.card * z ^ (∑ w ∈ S, (Δ - H.deg w)) := by
      rw [Finset.prod_image fun _ _ _ _ h ↦ by simp at h; omega]
      have : ∀ w ∈ S, fail (1, w + 2) = q * z ^ (Δ - H.deg w) := fun w _ ↦ by
        simp only [fail, provanBallMult, Nat.one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          pow_add, q, z, Δ]
        rw [← pow_mul, Nat.mul_comm k]
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_pow_eq_pow_sum]
    have hp3 : ∏ e ∈ EFCut, fail e = z ^ (H.cutEdges S).card := by
      rw [Finset.prod_image fun e₁ _ e₂ _ h ↦ Prod.ext (by simp at h; omega) (by simp at h; omega)]
      have : ∀ e ∈ H.cutEdges S, fail (e.1 + 2, e.2 + 2) = z := fun _ _ ↦ by
        simp [fail, provanBallMult, z]
      rw [Finset.prod_congr rfl this, Finset.prod_const]
    have hexp : (∑ w ∈ S, (Δ - H.deg w)) + (H.cutEdges S).card =
        Δ * S.card - 2 * (H.inducedEdges S).card := by
      have hsum : (∑ w ∈ S, (Δ - H.deg w)) + ∑ w ∈ S, H.deg w = Δ * S.card := by
        rw [← Finset.sum_add_distrib]
        have : ∀ w ∈ S, Δ - H.deg w + H.deg w = Δ :=
          fun w _ ↦ Nat.sub_add_cancel (H.deg_le_card w)
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have hhs := H.sum_deg_eq S
      omega
    rw [hp1, hp2, hp3, show p ^ (Δ - S.card) * (q ^ S.card * z ^ (∑ w ∈ S, (Δ - H.deg w))) *
        z ^ (H.cutEdges S).card =
        q ^ S.card * p ^ (Δ - S.card) * z ^ ((∑ w ∈ S, (Δ - H.deg w)) + (H.cutEdges S).card) by
      rw [pow_add]; ring, hexp]
  have hin_eq : (∑ B ∈ Fin_.powerset, (∏ e ∈ B, (1 - fail e)) * (∏ e ∈ Fin_ \ B, fail e) *
      (if ∀ w ∈ S, graphConn VS B 0 (w + 2) then 1 else 0)) = compFactor H S p z := by
    have hd : Disjoint ErIn EFIn := by
      rw [Finset.disjoint_left]; intro f h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; simp only [Prod.mk.injEq] at h; omega
    have hfp1 : ∀ e ∈ ErIn, fail e = p := fun e he ↦ by
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he; simp [fail, provanBallMult, p]
    have hfp2 : ∀ e ∈ EFIn, fail e = z := fun e he ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he; simp [fail, provanBallMult, z]
    rw [compFactor, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun pr _ ↦ pr.1 ∪ pr.2)
      (fun pr h ↦ Finset.mem_powerset.mpr (Finset.union_subset_union
        (Finset.mem_powerset.mp (Finset.mem_product.mp h).1)
        (Finset.mem_powerset.mp (Finset.mem_product.mp h).2)))
      (fun ⟨A₁, A₂⟩ h₁ ⟨B₁, B₂⟩ h₂ heq ↦ by
        dsimp only at heq
        have a1 := Finset.mem_powerset.mp (Finset.mem_product.mp h₁).1
        have a2 := Finset.mem_powerset.mp (Finset.mem_product.mp h₁).2
        have b1 := Finset.mem_powerset.mp (Finset.mem_product.mp h₂).1
        have b2 := Finset.mem_powerset.mp (Finset.mem_product.mp h₂).2
        have h1' : A₁ = B₁ := by
          have ia : A₁ ∩ ErIn = A₁ := Finset.inter_eq_left.mpr a1
          have ib : B₁ ∩ ErIn = B₁ := Finset.inter_eq_left.mpr b1
          have da : A₂ ∩ ErIn = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left a2 hd.symm)
          have db : B₂ ∩ ErIn = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left b2 hd.symm)
          simpa only [Finset.union_inter_distrib_right, ia, ib, da, db, Finset.union_empty]
            using congrArg (· ∩ ErIn) heq
        have h2' : A₂ = B₂ := by
          have ia : A₂ ∩ EFIn = A₂ := Finset.inter_eq_left.mpr a2
          have ib : B₂ ∩ EFIn = B₂ := Finset.inter_eq_left.mpr b2
          have da : A₁ ∩ EFIn = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left a1 hd)
          have db : B₁ ∩ EFIn = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left b1 hd)
          simpa only [Finset.union_inter_distrib_right, ia, ib, da, db, Finset.empty_union]
            using congrArg (· ∩ EFIn) heq
        exact Prod.ext h1' h2')
      (fun B hB ↦ ⟨(B ∩ ErIn, B ∩ EFIn),
        Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          Finset.mem_powerset.mpr Finset.inter_subset_right⟩,
        by
          dsimp only
          rw [← Finset.inter_union_distrib_left]
          exact Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hB)⟩)
      (fun ⟨A₁, A₂⟩ h ↦ by
        dsimp only
        have s1 := Finset.mem_powerset.mp (Finset.mem_product.mp h).1
        have s2 := Finset.mem_powerset.mp (Finset.mem_product.mp h).2
        have hsdiff : Fin_ \ (A₁ ∪ A₂) = (ErIn \ A₁) ∪ (EFIn \ A₂) := by
          have d1 : Disjoint ErIn A₂ := Finset.disjoint_of_subset_right s2 hd
          have d2 : Disjoint EFIn A₁ := Finset.disjoint_of_subset_right s1 hd.symm
          ext x; simp only [Fin_, Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hx1 | hx2, hn⟩
            · exact Or.inl ⟨hx1, fun h1 ↦ hn (Or.inl h1)⟩
            · exact Or.inr ⟨hx2, fun h2 ↦ hn (Or.inr h2)⟩
          · rintro (⟨hx1, hn1⟩ | ⟨hx2, hn2⟩)
            · exact ⟨Or.inl hx1, fun hu ↦ hu.elim hn1 (Finset.disjoint_left.mp d1 hx1)⟩
            · exact ⟨Or.inr hx2, fun hu ↦ hu.elim (Finset.disjoint_left.mp d2 hx2) hn2⟩
        have hpA1 : ∏ e ∈ A₁, (1 - fail e) = (1 - p) ^ A₁.card := by
          rw [Finset.prod_congr rfl fun e he ↦ by rw [hfp1 e (s1 he)], Finset.prod_const]
        have hpA2 : ∏ e ∈ A₂, (1 - fail e) = (1 - z) ^ A₂.card := by
          rw [Finset.prod_congr rfl fun e he ↦ by rw [hfp2 e (s2 he)], Finset.prod_const]
        have hpS1 : ∏ e ∈ ErIn \ A₁, fail e = p ^ (ErIn.card - A₁.card) := by
          rw [Finset.prod_congr rfl fun e he ↦ hfp1 e (Finset.sdiff_subset he),
            Finset.prod_const, Finset.card_sdiff_of_subset s1]
        have hpS2 : ∏ e ∈ EFIn \ A₂, fail e = z ^ (EFIn.card - A₂.card) := by
          rw [Finset.prod_congr rfl fun e he ↦ hfp2 e (Finset.sdiff_subset he),
            Finset.prod_const, Finset.card_sdiff_of_subset s2]
        rw [Finset.prod_union (hd.mono s1 s2), hsdiff,
          Finset.prod_union (hd.mono Finset.sdiff_subset Finset.sdiff_subset),
          hpA1, hpA2, hpS1, hpS2]
        ring)
  rw [hfree_eq, hforb_eq, hin_eq, mul_one]

/-- Polynomial-time computability of `provanBallGadget H b a k`. -/
theorem computableInPolyTime_provanBallGadget :
    ComputableInPolyTime
      (fun p : FinSimpleGraph × (ℕ × (ℕ × ℕ)) ↦ provanBallGadget p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encFinSimpleGraph (encPair encUnary (encPair encUnary encUnary)))
      encProbUSTCON := by
  have hH := ComputableInPolyTime.fst encFinSimpleGraph
    (encPair encUnary (encPair encUnary encUnary))
  have hbak := ComputableInPolyTime.snd encFinSimpleGraph
    (encPair encUnary (encPair encUnary encUnary))
  have hb := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp hbak
  have hak := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp hbak
  have ha := (ComputableInPolyTime.fst encUnary encUnary).comp hak
  have hk := (ComputableInPolyTime.snd encUnary encUnary).comp hak
  have hcore : ComputableInPolyTime provanBallCore encFinSimpleGraph encProbUSTCON := by
    have hws0 := computableInPolyTime_graphVertices
    have hws := ComputableInPolyTime.mapWithInput
        (f := fun (_ : FinSimpleGraph) (w : ℕ) ↦ w + 2) hws0 <|
      ComputableInPolyTime.binary_add' (ComputableInPolyTime.snd encFinSimpleGraph encNat)
        (ComputableInPolyTime.const 2)
    have he0 := ComputableInPolyTime.mapWithInput
        (f := fun (_ : FinSimpleGraph) (w : ℕ) ↦ (0, w)) hws <|
      (ComputableInPolyTime.const (encOut := encNat) 0).prod
        (ComputableInPolyTime.snd encFinSimpleGraph encNat)
    have he1 := ComputableInPolyTime.mapWithInput
        (f := fun (_ : FinSimpleGraph) (w : ℕ) ↦ (1, w)) hws <|
      (ComputableInPolyTime.const (encOut := encNat) 1).prod
        (ComputableInPolyTime.snd encFinSimpleGraph encNat)
    have heF := ComputableInPolyTime.mapWithInput
        (f := fun (_ : FinSimpleGraph) (e : ℕ × ℕ) ↦ (e.1 + 2, e.2 + 2))
        computableInPolyTime_graphEdges <| by
      have he := ComputableInPolyTime.snd encFinSimpleGraph (encPair encNat encNat)
      exact (ComputableInPolyTime.binary_add' ((ComputableInPolyTime.fst encNat encNat).comp he)
        (ComputableInPolyTime.const 2)).prod
        (ComputableInPolyTime.binary_add' ((ComputableInPolyTime.snd encNat encNat).comp he)
          (ComputableInPolyTime.const 2))
    have hallV := (ComputableInPolyTime.cons encNat).comp ((ComputableInPolyTime.const 0).prod
      ((ComputableInPolyTime.cons encNat).comp ((ComputableInPolyTime.const 1).prod hws)))
    have hallE := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
      (((ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (he0.prod he1)).prod heF)
    exact (computableInPolyTime_mkProbUSTCON.comp
      ((computableInPolyTime_mkFinSimpleGraph.comp (hallV.prod hallE)).prod
        ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const 1)))).of_enc_eq
      fun _ ↦ rfl
  have hΔ := computableInPolyTime_graphCardW.comp hH
  have hS := ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp (hb.prod ha)).prod
        (ComputableInPolyTime.unary_mul.comp (hΔ.prod hk)))).prod hk)
  have hmult : ComputableInPolyTime
      (fun q : (FinSimpleGraph × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ) ↦
        provanBallMult q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
      (encPair (encPair encFinSimpleGraph (encPair encUnary (encPair encUnary encUnary)))
        (encPair encNat encNat)) encUnary := by
    let encIn := encPair encFinSimpleGraph (encPair encUnary (encPair encUnary encUnary))
    have hq1 := ComputableInPolyTime.fst encIn (encPair encNat encNat)
    have he := ComputableInPolyTime.snd encIn (encPair encNat encNat)
    have he1 := (ComputableInPolyTime.fst encNat encNat).comp he
    have he2 := (ComputableInPolyTime.snd encNat encNat).comp he
    have hw := ComputableInPolyTime.binary_sub' he2 (ComputableInPolyTime.const 2)
    have hdeg := computableInPolyTime_graphDeg.comp ((hH.comp hq1).prod hw)
    have hsBr := ComputableInPolyTime.unary_add.comp ((ha.comp hq1).prod
      (ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.unary_sub.comp ((hΔ.comp hq1).prod hdeg)).prod (hk.comp hq1))))
    exact ((ComputableInPolyTime.decide_eq' he1 (ComputableInPolyTime.const 0)).ite' (hb.comp hq1)
      ((ComputableInPolyTime.decide_eq' he1 (ComputableInPolyTime.const 1)).ite'
        hsBr (hk.comp hq1))).of_enc_eq fun q ↦ by
      congr 1
      simp only [provanBallMult, Function.comp_apply, decide_eq_true_eq]
  exact (computableInPolyTime_subdivideGraph (hcore.comp hH) hS hmult).of_enc_eq fun _ ↦ rfl

private lemma drop_take_fixed {α : Type*} : ∀ (xs : List ℕ) (f : ℕ → List α) (W : ℕ),
    (∀ x ∈ xs, (f x).length = W) → ∀ (j : ℕ) (hj : j < xs.length),
    ((xs.flatMap f).drop (j * W)).take W = f xs[j]
  | [], _, _, _, j, hj => by simp at hj
  | x :: _, f, _, hf, 0, _ => by simpa using List.take_left' (hf x List.mem_cons_self)
  | x :: xs, f, W, hf, j + 1, hj => by
    rw [List.flatMap_cons, show (j + 1) * W = W + j * W by ring, ← List.drop_drop,
      List.drop_left' (hf x List.mem_cons_self), List.getElem_cons_succ]
    exact drop_take_fixed xs f W (fun y hy ↦ hf y (List.mem_cons_of_mem x hy)) j
      (Nat.lt_of_succ_lt_succ hj)

/-- Non-adaptive polynomial-time batch reduction from `SharpTwoSAT` to `ustconProb 1 eta` for every
rational `0 < eta < 1` (**Proposition 2.6**, Provan–Ball 1983). -/
theorem batchReducible_sharpTwoSAT_ustconProb_one {eta : ℚ} (he0 : 0 < eta) (he1 : eta < 1) :
    PolyTimeBatchReducible encCNF encNat encProbUSTCON encRat ratBitSize
      SharpTwoSAT (ustconProb 1 eta) := by
  let δ : ℚ := 1 - eta ^ 2
  have hδ0 : 0 < δ := by change 0 < 1 - eta ^ 2; nlinarith
  have hδ1 : δ < 1 := by have : 0 < eta ^ 2 := sq_pos_of_pos he0; change 1 - eta ^ 2 < 1; linarith
  let queries (φ : CNF ℕ) : List ProbUSTCONInput :=
    if twoCNFGuard φ then
      let H := twoCNFGraph φ
      let Δ := H.W.card
      let n := φ.distinctVars.length
      (List.range (Δ * n + 1)).flatMap fun sk ↦
        (List.range (Δ + 1)).flatMap fun sb ↦
          (List.range (Δ + 1)).map fun sa ↦ provanBallGadget H (sb + 1) (sa + 1) (sk + 1)
    else []
  let bound (φ : CNF ℕ) : ℕ :=
    let H := twoCNFGraph φ
    let Δ := H.W.card
    let K := Δ * Δ + 1
    let S := 2 * (Δ + 1) + (Δ + 1) * K
    let E0 := 2 * Δ + H.F.card
    (1 + eta.den.size) * (Δ + 2 + 2 * E0 * S) + 2
  let combine (pr : CNF ℕ × List ℚ) : ℕ :=
    let φ := pr.1
    let ans := pr.2
    if twoCNFGuard φ then
      let H := twoCNFGraph φ
      let Δ := H.W.card
      let n := φ.distinctVars.length
      let xs1 := geomRatNodes δ Δ
      let xsZ := geomRatNodes δ (Δ * n)
      let block := (Δ + 1) * (Δ + 1)
      let zVals : List ℚ := (List.range (Δ * n + 1)).map fun sk ↦
        let blk := (ans.drop (sk * block)).take block
        let pVals : List ℚ := (List.range (Δ + 1)).map fun sb ↦
          let row := ((blk.drop (sb * (Δ + 1))).take (Δ + 1)).map fun r ↦ 1 - r
          (lagrangeInterpCoeffs xs1 row).getD n 0
        (lagrangeInterpCoeffs xs1 pVals).getD (Δ - n) 0
      ratRoundNat ((lagrangeInterpCoeffs xsZ zVals).getD (Δ * n) 0)
    else 0
  have hH_pt := computableInPolyTime_twoCNFGraph
  have hΔ_pt := computableInPolyTime_graphCardW.comp hH_pt
  have hm_pt := computableInPolyTime_graphCardF.comp hH_pt
  have hn_pt : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary :=
    (ComputableInPolyTime.length encNat).comp SAT.computableInPolyTime_distinctVars
  have addU {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
      (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
      ComputableInPolyTime (fun x ↦ f x + g x) enc encUnary :=
    ComputableInPolyTime.unary_add.comp (hf.prod hg)
  have mulU {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
      (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
      ComputableInPolyTime (fun x ↦ f x * g x) enc encUnary :=
    ComputableInPolyTime.unary_mul.comp (hf.prod hg)
  have hqueries : ComputableInPolyTime queries encCNF (encList encProbUSTCON) := by
    refine computableInPolyTime_twoCNFGuard.ite' ?_ (ComputableInPolyTime.const [])
    let enc1 := encPair encCNF encUnary
    let enc2 := encPair enc1 encUnary
    have h1 := ComputableInPolyTime.fst encCNF encUnary
    have hsk := ComputableInPolyTime.snd encCNF encUnary
    have h2 := ComputableInPolyTime.fst enc1 encUnary
    have hsb := ComputableInPolyTime.snd enc1 encUnary
    have h3 := ComputableInPolyTime.fst enc2 encUnary
    have hsa := ComputableInPolyTime.snd enc2 encUnary
    have hleaf := (computableInPolyTime_provanBallGadget.comp
      ((((hH_pt.comp h1).comp h2).comp h3).prod
        ((addU (hsb.comp h3) (ComputableInPolyTime.const 1)).prod
          ((addU hsa (ComputableInPolyTime.const 1)).prod
            (addU ((hsk.comp h2).comp h3) (ComputableInPolyTime.const 1)))))).of_enc_eq
      fun _ ↦ rfl
    have hrA := ComputableInPolyTime.range.comp
      (addU ((hΔ_pt.comp h1).comp h2) (ComputableInPolyTime.const 1))
    have hstepB := ComputableInPolyTime.mapWithInput
      (f := fun (q : (CNF ℕ × ℕ) × ℕ) (sa : ℕ) ↦
        provanBallGadget (twoCNFGraph q.1.1) (q.2 + 1) (sa + 1) (q.1.2 + 1)) hrA hleaf
    have hrB := ComputableInPolyTime.range.comp
      (addU (hΔ_pt.comp h1) (ComputableInPolyTime.const 1))
    have hstepK := ((ComputableInPolyTime.flatten encProbUSTCON).comp
      (ComputableInPolyTime.mapWithInput
        (f := fun (p : CNF ℕ × ℕ) (sb : ℕ) ↦
          (List.range ((twoCNFGraph p.1).W.card + 1)).map fun sa ↦
            provanBallGadget (twoCNFGraph p.1) (sb + 1) (sa + 1) (p.2 + 1))
        hrB hstepB)).of_enc_eq fun _ ↦ rfl
    have hrK := ComputableInPolyTime.range.comp
      (addU (mulU hΔ_pt hn_pt) (ComputableInPolyTime.const 1))
    exact (((ComputableInPolyTime.flatten encProbUSTCON).comp
      (ComputableInPolyTime.mapWithInput
        (f := fun (φ : CNF ℕ) (sk : ℕ) ↦
          (List.range ((twoCNFGraph φ).W.card + 1)).flatMap fun sb ↦
            (List.range ((twoCNFGraph φ).W.card + 1)).map fun sa ↦
              provanBallGadget (twoCNFGraph φ) (sb + 1) (sa + 1) (sk + 1))
        hrK hstepK)).of_enc_eq fun _ ↦ rfl)
  have hbound : ComputableInPolyTime bound encCNF encUnary := by
    have hK := addU (mulU hΔ_pt hΔ_pt) (ComputableInPolyTime.const 1)
    have hΔ1 := addU hΔ_pt (ComputableInPolyTime.const 1)
    have hS := addU (mulU (ComputableInPolyTime.const 2) hΔ1) (mulU hΔ1 hK)
    have hE0 := addU (mulU (ComputableInPolyTime.const 2) hΔ_pt) hm_pt
    exact addU (mulU (ComputableInPolyTime.const (1 + eta.den.size))
      (addU (addU hΔ_pt (ComputableInPolyTime.const 2))
        (mulU (mulU (ComputableInPolyTime.const 2) hE0) hS)))
      (ComputableInPolyTime.const 2)
  have hcombine : ComputableInPolyTime combine (encPair encCNF (encList encRat)) encNat := by
    have hφ := ComputableInPolyTime.fst encCNF (encList encRat)
    have hans := ComputableInPolyTime.snd encCNF (encList encRat)
    refine (computableInPolyTime_twoCNFGuard.comp hφ).ite' ?_ (ComputableInPolyTime.const 0)
    have hΔ := hΔ_pt.comp hφ
    have hn := hn_pt.comp hφ
    have hΔ1 := addU hΔ (ComputableInPolyTime.const 1)
    have hΔn := mulU hΔ hn
    have hblkSz := mulU hΔ1 hΔ1
    have hxs1 := (computableInPolyTime_geomRatNodes δ).comp hΔ
    have hxsZ := (computableInPolyTime_geomRatNodes δ).comp hΔn
    have hrK := ComputableInPolyTime.range.comp (addU hΔn (ComputableInPolyTime.const 1))
    have hzVals : ComputableInPolyTime
        (fun pr : CNF ℕ × List ℚ ↦
          let Δ := (twoCNFGraph pr.1).W.card
          let n := pr.1.distinctVars.length
          let block := (Δ + 1) * (Δ + 1)
          (List.range (Δ * n + 1)).map fun sk ↦
            let blk := (pr.2.drop (sk * block)).take block
            let pVals := (List.range (Δ + 1)).map fun sb ↦
              let row := ((blk.drop (sb * (Δ + 1))).take (Δ + 1)).map fun r ↦ 1 - r
              (lagrangeInterpCoeffs (geomRatNodes δ Δ) row).getD n 0
            (lagrangeInterpCoeffs (geomRatNodes δ Δ) pVals).getD (Δ - n) 0)
        (encPair encCNF (encList encRat)) (encList encRat) := by
      let encP := encPair encCNF (encList encRat)
      let encQ1 := encPair encP encUnary
      let encQ2 := encPair encQ1 encUnary
      have hp := ComputableInPolyTime.fst encP encUnary
      have hsk := ComputableInPolyTime.snd encP encUnary
      have hblk := ComputableInPolyTime.listTakeWithInput
        (ComputableInPolyTime.listDropWithInput (hans.comp hp) (mulU hsk (hblkSz.comp hp)))
        (hblkSz.comp hp)
      have hpVals : ComputableInPolyTime
          (fun q : (CNF ℕ × List ℚ) × ℕ ↦
            let Δ := (twoCNFGraph q.1.1).W.card
            let blk := (q.1.2.drop (q.2 * ((Δ + 1) * (Δ + 1)))).take ((Δ + 1) * (Δ + 1))
            (List.range (Δ + 1)).map fun sb ↦
              let row := ((blk.drop (sb * (Δ + 1))).take (Δ + 1)).map fun r ↦ 1 - r
              (lagrangeInterpCoeffs (geomRatNodes δ Δ) row).getD q.1.1.distinctVars.length 0)
          encQ1 (encList encRat) := by
        have hq := ComputableInPolyTime.fst encQ1 encUnary
        have hsb := ComputableInPolyTime.snd encQ1 encUnary
        have hrow0 := ComputableInPolyTime.listTakeWithInput
          (ComputableInPolyTime.listDropWithInput (hblk.comp hq)
            (mulU hsb ((hΔ1.comp hp).comp hq))) ((hΔ1.comp hp).comp hq)
        have hrow := ComputableInPolyTime.mapWithInput
            (f := fun (_ : ((CNF ℕ × List ℚ) × ℕ) × ℕ) (r : ℚ) ↦ 1 - r) hrow0 <|
          ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const 1)
            (ComputableInPolyTime.snd encQ2 encRat)
        have hcell := (ComputableInPolyTime.listGetDWithInput
          (computableInPolyTime_lagrangeInterpCoeffs.comp (((hxs1.comp hp).comp hq).prod hrow))
          ((hn.comp hp).comp hq) (0 : ℚ)).of_enc_eq fun _ ↦ rfl
        exact ComputableInPolyTime.mapWithInput
          (f := fun (q : (CNF ℕ × List ℚ) × ℕ) (sb : ℕ) ↦
            let Δ := (twoCNFGraph q.1.1).W.card
            let blk := (q.1.2.drop (q.2 * ((Δ + 1) * (Δ + 1)))).take ((Δ + 1) * (Δ + 1))
            let row := ((blk.drop (sb * (Δ + 1))).take (Δ + 1)).map fun r ↦ 1 - r
            (lagrangeInterpCoeffs (geomRatNodes δ Δ) row).getD q.1.1.distinctVars.length 0)
          (ComputableInPolyTime.range.comp (hΔ1.comp hp)) hcell
      have houter := (ComputableInPolyTime.listGetDWithInput
        (computableInPolyTime_lagrangeInterpCoeffs.comp ((hxs1.comp hp).prod hpVals))
        (ComputableInPolyTime.unary_sub.comp ((hΔ.comp hp).prod (hn.comp hp))) (0 : ℚ)).of_enc_eq
        fun _ ↦ rfl
      exact ComputableInPolyTime.mapWithInput
        (f := fun (pr : CNF ℕ × List ℚ) (sk : ℕ) ↦
          let Δ := (twoCNFGraph pr.1).W.card
          let n := pr.1.distinctVars.length
          let block := (Δ + 1) * (Δ + 1)
          let blk := (pr.2.drop (sk * block)).take block
          let pVals := (List.range (Δ + 1)).map fun sb ↦
            let row := ((blk.drop (sb * (Δ + 1))).take (Δ + 1)).map fun r ↦ 1 - r
            (lagrangeInterpCoeffs (geomRatNodes δ Δ) row).getD n 0
          (lagrangeInterpCoeffs (geomRatNodes δ Δ) pVals).getD (Δ - n) 0)
        hrK houter
    exact computableInPolyTime_ratRoundNat.comp
      (ComputableInPolyTime.listGetDWithInput
        (computableInPolyTime_lagrangeInterpCoeffs.comp (hxsZ.prod hzVals)) hΔn (0 : ℚ))
  refine ⟨queries, bound, combine, hqueries, hbound, hcombine, fun φ Y hY ↦ ?_, fun φ ↦ ?_⟩
  · dsimp only [queries] at hY
    split_ifs at hY with hg
    · set H := twoCNFGraph φ
      set Δ := H.W.card
      have hn_le : φ.distinctVars.length ≤ Δ :=
        (CNF.length_distinctVars φ).trans_le (numVars_le_card_twoCNFGraph hg)
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hY
      obtain ⟨sk, hsk, sb, hsb, sa, hsa, rfl⟩ := hY
      obtain ⟨hcW, hcF⟩ := card_subdivideGraph_le (provanBallCore H)
        (sb + 1 + (sa + 1) + Δ * (sk + 1) + (sk + 1))
        (provanBallMult H (sb + 1) (sa + 1) (sk + 1))
      have hcoreG : (provanBallCore H).G = mkFinSimpleGraph
          (0 :: 1 :: (H.W.sort (· ≤ ·)).map (· + 2))
          (((H.W.sort (· ≤ ·)).map (· + 2)).map (0, ·) ++
            ((H.W.sort (· ≤ ·)).map (· + 2)).map (1, ·) ++
            (H.F.sort prodNatLe).map fun e ↦ (e.1 + 2, e.2 + 2)) :=
        congrArg ProbUSTCONInput.G (mkProbUSTCON_of_valid
          (mem_mkFinSimpleGraph_W (by simp)) (mem_mkFinSimpleGraph_W (by simp)) Nat.zero_ne_one)
      have hcoreW : (provanBallCore H).G.W.card ≤ Δ + 2 := by
        rw [hcoreG]
        exact (card_mkFinSimpleGraph_W_le _ _).trans (by simp [Δ])
      have hcoreF : (provanBallCore H).G.F.card ≤ 2 * Δ + H.F.card := by
        rw [hcoreG]
        refine (card_mkFinSimpleGraph_F_le _ _).trans ?_
        simp only [List.length_append, List.length_map, Finset.length_sort]; linarith
      have hk_le : sk + 1 ≤ Δ * Δ + 1 :=
        Nat.succ_le_succ ((Nat.lt_succ_iff.mp hsk).trans (Nat.mul_le_mul_left Δ hn_le))
      have hS_le : sb + 1 + (sa + 1) + Δ * (sk + 1) + (sk + 1) ≤
          2 * (Δ + 1) + (Δ + 1) * (Δ * Δ + 1) := by
        have := Nat.mul_le_mul_left (Δ + 1) hk_le; nlinarith
      have hbits := ratBitSize_ustconProb_le zero_le_one le_rfl he0.le he1.le
        (provanBallGadget H (sb + 1) (sa + 1) (sk + 1))
      have h1s : (1 : ℚ).den.size = 1 := by decide
      rw [h1s, one_mul] at hbits
      set Smax := 2 * (Δ + 1) + (Δ + 1) * (Δ * Δ + 1)
      set E0 := 2 * Δ + H.F.card
      have hmul : (provanBallCore H).G.F.card *
          (sb + 1 + (sa + 1) + Δ * (sk + 1) + (sk + 1)) ≤ E0 * Smax :=
        Nat.mul_le_mul hcoreF hS_le
      have h2mul : 2 * (provanBallCore H).G.F.card *
          (sb + 1 + (sa + 1) + Δ * (sk + 1) + (sk + 1)) ≤ 2 * E0 * Smax := by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hmul
      have hW_le : (provanBallGadget H (sb + 1) (sa + 1) (sk + 1)).G.W.card ≤
          Δ + 2 + 2 * E0 * Smax :=
        hcW.trans ((Nat.add_le_add hcoreW hmul).trans
          (Nat.add_le_add_left (by rw [Nat.mul_assoc, two_mul]; omega) _))
      have hF_le : (provanBallGadget H (sb + 1) (sa + 1) (sk + 1)).G.F.card ≤
          Δ + 2 + 2 * E0 * Smax :=
        hcF.trans (h2mul.trans (Nat.le_add_left _ _))
      dsimp only [bound]
      calc ratBitSize (ustconProb 1 eta (provanBallGadget H (sb + 1) (sa + 1) (sk + 1)))
          ≤ (Δ + 2 + 2 * E0 * Smax) + eta.den.size * (Δ + 2 + 2 * E0 * Smax) + 2 :=
            hbits.trans (Nat.add_le_add_right
              (Nat.add_le_add hW_le (Nat.mul_le_mul_left _ hF_le)) 2)
        _ = (1 + eta.den.size) * (Δ + 2 + 2 * E0 * Smax) + 2 := by ring
    · simp at hY
  · by_cases hg : twoCNFGuard φ = true
    · simp only [combine, queries, hg, ↓reduceIte]
      set H := twoCNFGraph φ
      set Δ := H.W.card
      set n := φ.numVars
      have hn_len : φ.distinctVars.length = n := CNF.length_distinctVars φ
      have hn_le : n ≤ Δ := numVars_le_card_twoCNFGraph hg
      rw [hn_len, sharpTwoSAT_eq_inducedEdgeCount hg]
      -- Step 3 polynomial in `Z = δ^k`
      let RZ : ℚ[X] := ∑ S ∈ H.W.powerset.filter (fun S ↦ S.card = n),
        X ^ (Δ * n - 2 * (H.inducedEdges S).card)
      have hRZ_deg : RZ.natDegree ≤ Δ * n :=
        natDegree_sum_le_of_forall_le _ _ fun S _ ↦
          (natDegree_X_pow_le _).trans (Nat.sub_le _ _)
      have hRZ_top : RZ.coeff (Δ * n) = (H.inducedEdgeCount n 0 : ℚ) := by
        simp only [RZ, finset_sum_coeff, coeff_X_pow]
        have hiff : ∀ S ∈ H.W.powerset.filter (fun S ↦ S.card = n),
            (Δ * n = Δ * n - 2 * (H.inducedEdges S).card) ↔ (H.inducedEdges S).card = 0 := by
          intro S hS
          have hSn : S.card = n := (Finset.mem_filter.mp hS).2
          have h2le : 2 * (H.inducedEdges S).card ≤ Δ * n := by
            have hhs := H.sum_deg_eq S
            have hsd : ∑ w ∈ S, H.deg w ≤ ∑ _w ∈ S, Δ := Finset.sum_le_sum fun w _ ↦ H.deg_le_card w
            simp only [Finset.sum_const, smul_eq_mul, hSn] at hsd
            linarith
          omega
        have hrw : ∑ S ∈ H.W.powerset.filter (fun S ↦ S.card = n),
            (if Δ * n = Δ * n - 2 * (H.inducedEdges S).card then (1 : ℚ) else 0) =
            ∑ S ∈ H.W.powerset.filter (fun S ↦ S.card = n),
              if (H.inducedEdges S).card = 0 then (1 : ℚ) else 0 :=
          Finset.sum_congr rfl fun S hS ↦ by simp [hiff S hS]
        rw [hrw, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          H.card_filter_card_and_inducedEdges_eq n 0]
      have hzVals_eq :
          ((List.range (Δ * n + 1)).map fun sk ↦
            let block := (Δ + 1) * (Δ + 1)
            let allAns := ((List.range (Δ * n + 1)).flatMap fun sk' ↦
              (List.range (Δ + 1)).flatMap fun sb ↦
                (List.range (Δ + 1)).map fun sa ↦
                  provanBallGadget H (sb + 1) (sa + 1) (sk' + 1)).map (ustconProb 1 eta)
            let blk := (allAns.drop (sk * block)).take block
            let pVals := (List.range (Δ + 1)).map fun sb ↦
              let row := ((blk.drop (sb * (Δ + 1))).take (Δ + 1)).map fun r ↦ 1 - r
              (lagrangeInterpCoeffs (geomRatNodes δ Δ) row).getD n 0
            (lagrangeInterpCoeffs (geomRatNodes δ Δ) pVals).getD (Δ - n) 0) =
          (geomRatNodes δ (Δ * n)).map RZ.eval := by
        rw [show geomRatNodes δ (Δ * n) = (List.range (Δ * n + 1)).map (fun k ↦ δ ^ (k + 1))
          from rfl, List.map_map]
        refine List.map_congr_left fun sk hsk ↦ ?_
        have hsk' : sk < Δ * n + 1 := List.mem_range.mp hsk
        set k := sk + 1
        set z := δ ^ k
        dsimp only
        have hblk_eq :
            ((((List.range (Δ * n + 1)).flatMap fun sk' ↦
              (List.range (Δ + 1)).flatMap fun sb ↦
                (List.range (Δ + 1)).map fun sa ↦
                  provanBallGadget H (sb + 1) (sa + 1) (sk' + 1)).map (ustconProb 1 eta)).drop
              (sk * ((Δ + 1) * (Δ + 1)))).take ((Δ + 1) * (Δ + 1)) =
            ((List.range (Δ + 1)).flatMap fun sb ↦
              (List.range (Δ + 1)).map fun sa ↦
                ustconProb 1 eta (provanBallGadget H (sb + 1) (sa + 1) k)) := by
          rw [List.map_flatMap]
          have hlen_in : ∀ sk' ∈ List.range (Δ * n + 1),
              (((List.range (Δ + 1)).flatMap fun sb ↦
                (List.range (Δ + 1)).map fun sa ↦
                  provanBallGadget H (sb + 1) (sa + 1) (sk' + 1)).map (ustconProb 1 eta)).length =
              (Δ + 1) * (Δ + 1) := by
            intro sk' _
            rw [List.length_map, List.length_flatMap]
            simp [List.map_const', List.sum_replicate]
          have hst := drop_take_fixed (List.range (Δ * n + 1))
            (fun sk' ↦ ((List.range (Δ + 1)).flatMap fun sb ↦
              (List.range (Δ + 1)).map fun sa ↦
                provanBallGadget H (sb + 1) (sa + 1) (sk' + 1)).map (ustconProb 1 eta))
            ((Δ + 1) * (Δ + 1)) hlen_in sk (by rwa [List.length_range])
          rw [List.getElem_range] at hst
          simpa only [List.map_flatMap, List.map_map, Function.comp_def] using hst
        rw [hblk_eq]
        -- Step 2 polynomial in `P = δ^b`
        let pPolyOf (S : Finset ℕ) : ℚ[X] := (compFactor_poly H S z).choose
        let Pz : ℚ[X] := ∑ S ∈ H.W.powerset.filter (fun S ↦ S.card = n),
          C (z ^ (Δ * n - 2 * (H.inducedEdges S).card)) * (X ^ (Δ - n) * pPolyOf S)
        have hPz_deg : Pz.natDegree ≤ Δ :=
          natDegree_sum_le_of_forall_le _ _ fun S hS ↦ by
            have hSn : S.card = n := (Finset.mem_filter.mp hS).2
            have hdS : (pPolyOf S).natDegree ≤ n := hSn ▸ (compFactor_poly H S z).choose_spec.1
            calc (C _ * (X ^ (Δ - n) * pPolyOf S)).natDegree
                ≤ 0 + ((X ^ (Δ - n) : ℚ[X]).natDegree + (pPolyOf S).natDegree) :=
                  natDegree_mul_le.trans (Nat.add_le_add (natDegree_C _).le natDegree_mul_le)
              _ ≤ (Δ - n) + n := by
                  simpa only [zero_add] using Nat.add_le_add (natDegree_X_pow_le _) hdS
              _ = Δ := Nat.sub_add_cancel hn_le
        have hPz_coeff : Pz.coeff (Δ - n) = RZ.eval z := by
          simp only [Pz, RZ, finset_sum_coeff, eval_finset_sum, eval_X_pow, coeff_C_mul]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          have hc0 : (X ^ (Δ - n) * pPolyOf S).coeff (Δ - n) = (pPolyOf S).coeff 0 := by
            simpa only [zero_add] using coeff_X_pow_mul (pPolyOf S) (Δ - n) 0
          rw [hc0, (compFactor_poly H S z).choose_spec.2.1, mul_one]
        have hpVals_eq :
            ((List.range (Δ + 1)).map fun sb ↦
              let row := ((((List.range (Δ + 1)).flatMap fun sb' ↦
                (List.range (Δ + 1)).map fun sa ↦
                  ustconProb 1 eta (provanBallGadget H (sb' + 1) (sa + 1) k)).drop
                (sb * (Δ + 1))).take (Δ + 1)).map fun r ↦ 1 - r
              (lagrangeInterpCoeffs (geomRatNodes δ Δ) row).getD n 0) =
            (geomRatNodes δ Δ).map Pz.eval := by
          conv_rhs =>
            rw [show geomRatNodes δ Δ = (List.range (Δ + 1)).map (fun k ↦ δ ^ (k + 1)) from rfl,
              List.map_map]
          refine List.map_congr_left fun sb hsb ↦ ?_
          have hsb' : sb < Δ + 1 := List.mem_range.mp hsb
          set b := sb + 1
          set p := δ ^ b
          dsimp only
          have hrow_eq :
              (((List.range (Δ + 1)).flatMap fun sb' ↦
                (List.range (Δ + 1)).map fun sa ↦
                  ustconProb 1 eta (provanBallGadget H (sb' + 1) (sa + 1) k)).drop
                (sb * (Δ + 1))).take (Δ + 1) =
              (List.range (Δ + 1)).map fun sa ↦
                ustconProb 1 eta (provanBallGadget H b (sa + 1) k) := by
            have hst := drop_take_fixed (List.range (Δ + 1))
              (fun sb' ↦ (List.range (Δ + 1)).map fun sa ↦
                ustconProb 1 eta (provanBallGadget H (sb' + 1) (sa + 1) k))
              (Δ + 1) (fun _ _ ↦ by rw [List.length_map, List.length_range])
              sb (by rwa [List.length_range])
            simpa only [List.getElem_range] using hst
          rw [hrow_eq, List.map_map]
          -- Step 1 polynomial in `Q = δ^a`
          let Qpb : ℚ[X] := ∑ i ∈ Finset.range (Δ + 1),
            C (∑ S ∈ H.W.powerset.filter (fun S ↦ S.card = i),
              p ^ (Δ - i) * z ^ (Δ * i - 2 * (H.inducedEdges S).card) * compFactor H S p z) *
            X ^ i
          have hQdeg : Qpb.natDegree ≤ Δ :=
            natDegree_sum_le_of_forall_le _ _ fun i hi ↦
              (natDegree_C_mul_X_pow_le _ i).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
          have hrow_eval :
              ((List.range (Δ + 1)).map
                ((fun r ↦ 1 - r) ∘ fun sa ↦ ustconProb 1 eta (provanBallGadget H b (sa + 1) k))) =
              (geomRatNodes δ Δ).map Qpb.eval := by
            rw [show geomRatNodes δ Δ = (List.range (Δ + 1)).map (fun k ↦ δ ^ (k + 1)) from rfl,
              List.map_map]
            refine List.map_congr_left fun sa _ ↦ ?_
            simp only [Function.comp_apply, one_sub_ustconProb_provanBallGadget, Qpb,
              eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul]
            have hbi : (Finset.range (Δ + 1)).biUnion
                (fun i ↦ H.W.powerset.filter fun S ↦ S.card = i) = H.W.powerset := by
              ext S; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
                Finset.mem_powerset]
              exact ⟨fun ⟨_, _, h, _⟩ ↦ h, fun h ↦
                ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_card h), h, rfl⟩⟩
            have hdisj : ∀ i ∈ Finset.range (Δ + 1), ∀ j ∈ Finset.range (Δ + 1), i ≠ j →
                Disjoint (H.W.powerset.filter fun S ↦ S.card = i)
                  (H.W.powerset.filter fun S ↦ S.card = j) :=
              fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
                hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            conv_lhs => rw [← hbi, Finset.sum_biUnion hdisj]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun S hS ↦ ?_
            rw [(Finset.mem_filter.mp hS).2]
            dsimp only [p, z, δ, Δ]; ring
          rw [hrow_eval, getD_lagrangeInterpCoeffs_geomRatNodes hδ0 hδ1.ne Qpb hQdeg hn_le]
          simp only [Qpb, finset_sum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
            Pz, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, Function.comp_apply]
          rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le))]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [(compFactor_poly H S z).choose_spec.2.2 p]; dsimp only [p]; ring
        rw [hpVals_eq,
          getD_lagrangeInterpCoeffs_geomRatNodes hδ0 hδ1.ne Pz hPz_deg (Nat.sub_le Δ n),
          hPz_coeff, Function.comp_apply]
      rw [hzVals_eq, getD_lagrangeInterpCoeffs_geomRatNodes hδ0 hδ1.ne RZ hRZ_deg le_rfl, hRZ_top]
      exact ratRoundNat_eq_of_abs_sub_lt_half (by dsimp only [H, n]; norm_num)
    · have hgf : twoCNFGuard φ = false := Bool.eq_false_iff.mpr hg
      simp [combine, hgf, sharpTwoSAT_eq_zero_of_guard_false hgf]

/-- **Proposition 2.6** (`\label{prp:hard1q}`, `ustcon.tex:18–25`; Provan–Ball 1983): for every
fixed rational `0 < η < 1`, the problem `1,η-U-ST-CON` is `#P`-hard under polynomial-time
rational counting Turing reductions. Proved under standard Lean axioms. -/
theorem ustconProb_one_sharpPHard {eta : ℚ} (he0 : 0 < eta) (he1 : eta < 1) :
    RatCountingTuringHard encProbUSTCON (ustconProb 1 eta) :=
  ratCountingTuringHard_of_batch_sharpTwoSAT (batchReducible_sharpTwoSAT_ustconProb_one he0 he1)

end Papers.arxiv_2209_11177
