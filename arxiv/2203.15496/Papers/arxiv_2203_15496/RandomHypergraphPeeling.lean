module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Fusy, Gregory Kucherov, "Phase
   transition in count approximation by Count-Min sketch with conservative updates",
   arXiv:2203.15496, https://arxiv.org/abs/2203.15496, DOI:
   https://doi.org/10.1007/978-3-031-30448-4_17. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15496.CombinatorialLimits
public import Papers.arxiv_2203_15496.DescendantHypergraph

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Random Hypergraph Peelability Threshold, Local Balls, and Size-Bias Transfer (`arXiv:2203.15496`)

This module proves the random `k`-uniform hypergraph (`k ≥ 3`) probabilistic estimates needed for
Theorem 2 (`\label{theo:subcriti}`, Section 4.3 of `arXiv:2203.15496`), completely unconditionally
under standard Lean axioms:

- **Peelability threshold** (`peelabilityThreshold k`): `1 / 2` for `k = 2`, and
  `(1 / k) * inf_{x > 0} x / (1 - e^{-x})^{k - 1}` for `k ≥ 3` (`peelabilityThreshold_pos`),
  together with convergence to `0` of the Molloy survival recurrence `peelSurvProb k (k * λ) r`
  for `0 < λ < peelabilityThreshold k` (`peelSurvProb_tendsto_zero`).
- **Lemma 7 (`\label{lem:I}`, Molloy 2005 Lemma 3)**: `molloy_peeling_level_bounded`, proved via
  finite depth-`R`, max-degree-`D` Galton–Watson hypertrees (`BoundedHypertree k D R`), canonical
  `<`-ordered vertex embeddings, and `tendsto_choose_ratio_hypergraph`.
- **Uniform local ball size tail bound** (`ball_card_tail_le`):
  `E[|B_H(v, R)|] ≤ ∑_{r=0}^R (k(k-1)λ)^r`, yielding uniform Markov control
  `P(|B_H(v, R)| > s) ≤ ε`.
- **Cauchy–Schwarz degree-bias transfer** (`prob_randomEdgeVertex_le_sqrt`): controls the
  probability of any vertex event under a uniformly random `(H, e ∈ H.edges, v ∈ e)` in terms of
  the square root of its probability under a uniformly random `(H, v : Fin n)` via the exact
  second moment `E[deg(v)^2] ≤ kM/n + (kM/n)^2`.
-/

public section

namespace Papers.arxiv_2203_15496

open Finset Filter Topology

/-! ### Peelability threshold `λ_k` and Molloy survival recurrence -/

section PeelabilityThreshold

/-- The **peelability threshold** `λ_k` of random `k`-uniform hypergraphs (`main.tex:208–214`,
Molloy 2005): `λ_2 = 1 / 2`, and for `k ≥ 3`,
`λ_k = (1 / k) * inf_{x > 0} x / (1 - e^{-x})^{k - 1}`. -/
noncomputable def peelabilityThreshold (k : ℕ) : ℝ :=
  if k = 2 then 1 / 2
  else (1 / (k : ℝ)) *
    sInf {y : ℝ | ∃ x : ℝ, 0 < x ∧ y = x / (1 - Real.exp (-x)) ^ (k - 1)}

@[simp]
theorem peelabilityThreshold_two : peelabilityThreshold 2 = 1 / 2 := by
  dsimp only [peelabilityThreshold]; simp

theorem peelabilityThreshold_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    peelabilityThreshold k = (1 / (k : ℝ)) *
      sInf {y : ℝ | ∃ x : ℝ, 0 < x ∧ y = x / (1 - Real.exp (-x)) ^ (k - 1)} := by
  dsimp only [peelabilityThreshold]
  have hne : k ≠ 2 := by omega
  simp only [hne, ↓reduceIte]

/-- For every `k ≥ 2` and `x > 0`, `1 ≤ x / (1 - exp (-x))^(k - 1)`. -/
private lemma one_le_molloy_ratio {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x) :
    1 ≤ x / (1 - Real.exp (-x)) ^ (k - 1) := by
  have hexp_lt1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1m_pos : 0 < 1 - Real.exp (-x) := by linarith
  have h1m_lt1 : 1 - Real.exp (-x) < 1 := by linarith [Real.exp_pos (-x)]
  have h1m_le_x : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
  rw [one_le_div (pow_pos h1m_pos _)]
  by_cases hx1 : 1 ≤ x
  · exact (pow_le_one₀ h1m_pos.le h1m_lt1.le).trans hx1
  · push Not at hx1
    have hpow_le : (1 - Real.exp (-x)) ^ (k - 1) ≤ (1 - Real.exp (-x)) ^ 1 :=
      pow_le_pow_of_le_one h1m_pos.le h1m_lt1.le (by omega)
    rw [pow_one] at hpow_le
    exact hpow_le.trans h1m_le_x

/-- `1 / k ≤ peelabilityThreshold k`, so `0 < peelabilityThreshold k` for every `k ≥ 2`. -/
theorem peelabilityThreshold_pos {k : ℕ} (hk : 2 ≤ k) : 0 < peelabilityThreshold k := by
  by_cases hk2 : k = 2
  · subst hk2; rw [peelabilityThreshold_two]; norm_num
  · have hk3 : 3 ≤ k := by omega
    rw [peelabilityThreshold_of_three_le hk3]
    have hne : ({y : ℝ | ∃ x : ℝ, 0 < x ∧ y = x / (1 - Real.exp (-x)) ^ (k - 1)}).Nonempty :=
      ⟨1 / (1 - Real.exp (-1)) ^ (k - 1), 1, zero_lt_one, rfl⟩
    have hlb : 1 ≤ sInf {y : ℝ | ∃ x : ℝ, 0 < x ∧ y = x / (1 - Real.exp (-x)) ^ (k - 1)} :=
      le_csInf hne (by rintro y ⟨x, hx, rfl⟩; exact one_le_molloy_ratio hk hx)
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact mul_pos (div_pos zero_lt_one hkpos) (by linarith)

/-- Molloy's survival recurrence `q_0 = 1`, `q_{r+1} = 1 - exp (-c * q_r^{k - 1})`. -/
noncomputable def peelSurvProb (k : ℕ) (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => 1 - Real.exp (-(c * (peelSurvProb k c r) ^ (k - 1)))

theorem peelSurvProb_mem_Icc {k : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ∀ r : ℕ, 0 ≤ peelSurvProb k c r ∧ peelSurvProb k c r ≤ 1
  | 0 => ⟨zero_le_one, le_rfl⟩
  | r + 1 => by
    have ih := peelSurvProb_mem_Icc (k := k) hc r
    dsimp only [peelSurvProb]
    have harg : 0 ≤ c * (peelSurvProb k c r) ^ (k - 1) := mul_nonneg hc (pow_nonneg ih.1 _)
    have hexp1 : Real.exp (-(c * (peelSurvProb k c r) ^ (k - 1))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    exact ⟨by linarith, by linarith [Real.exp_pos (-(c * (peelSurvProb k c r) ^ (k - 1)))]⟩

theorem peelSurvProb_antitone {k : ℕ} {c : ℝ} (hc : 0 ≤ c) : Antitone (peelSurvProb k c) := by
  refine antitone_nat_of_succ_le fun r ↦ ?_
  induction r with
  | zero => exact (peelSurvProb_mem_Icc (k := k) hc 1).2
  | succ r ih =>
    have hnn := (peelSurvProb_mem_Icc (k := k) hc (r + 1)).1
    have hpow : (peelSurvProb k c (r + 1)) ^ (k - 1) ≤ (peelSurvProb k c r) ^ (k - 1) :=
      pow_le_pow_left₀ hnn ih (k - 1)
    have hmul : c * (peelSurvProb k c (r + 1)) ^ (k - 1) ≤ c * (peelSurvProb k c r) ^ (k - 1) :=
      mul_le_mul_of_nonneg_left hpow hc
    have hexp : Real.exp (-(c * (peelSurvProb k c r) ^ (k - 1))) ≤
        Real.exp (-(c * (peelSurvProb k c (r + 1)) ^ (k - 1))) :=
      Real.exp_le_exp.mpr (by linarith)
    change 1 - Real.exp (-(c * (peelSurvProb k c (r + 1)) ^ (k - 1))) ≤
      1 - Real.exp (-(c * (peelSurvProb k c r) ^ (k - 1)))
    linarith

/-- Below the peelability threshold (`k ≥ 3`, `0 < λ < λ_k`), Molloy's survival probability
`peelSurvProb k (k * λ) r` converges to `0` as `r → ∞`. -/
theorem peelSurvProb_tendsto_zero {k : ℕ} (hk : 3 ≤ k) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < peelabilityThreshold k) :
    Tendsto (peelSurvProb k ((k : ℝ) * lam)) atTop (𝓝 0) := by
  set c : ℝ := (k : ℝ) * lam
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hc0 : 0 < c := mul_pos hkpos hlam0
  have hbdd : BddBelow (Set.range (peelSurvProb k c)) :=
    ⟨0, by rintro _ ⟨r, rfl⟩; exact (peelSurvProb_mem_Icc hc0.le r).1⟩
  have htend := tendsto_atTop_ciInf (peelSurvProb_antitone hc0.le) hbdd
  set q : ℝ := ⨅ r, peelSurvProb k c r
  have hq0 : 0 ≤ q := le_ciInf fun r ↦ (peelSurvProb_mem_Icc hc0.le r).1
  have hq_fp : q = 1 - Real.exp (-(c * q ^ (k - 1))) := by
    have hshift : Tendsto (fun r ↦ peelSurvProb k c (r + 1)) atTop (𝓝 q) :=
      htend.comp (tendsto_add_atTop_nat 1)
    have hcont : Continuous (fun u : ℝ ↦ 1 - Real.exp (-(c * u ^ (k - 1)))) := by fun_prop
    have hcomp : Tendsto (fun r ↦ 1 - Real.exp (-(c * (peelSurvProb k c r) ^ (k - 1))))
        atTop (𝓝 (1 - Real.exp (-(c * q ^ (k - 1))))) :=
      hcont.continuousAt.tendsto.comp htend
    exact tendsto_nhds_unique hshift hcomp
  have hq_zero : q = 0 := by
    by_contra hne
    have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hne)
    set x : ℝ := c * q ^ (k - 1)
    have hx_pos : 0 < x := mul_pos hc0 (pow_pos hq_pos _)
    have h1mx : 1 - Real.exp (-x) = q := hq_fp.symm
    have hc_mem : c ∈ {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = u / (1 - Real.exp (-u)) ^ (k - 1)} := by
      refine ⟨x, hx_pos, ?_⟩
      rw [h1mx]
      dsimp only [x]
      have hp_ne : q ^ (k - 1) ≠ 0 := (pow_pos hq_pos _).ne'
      field_simp [hp_ne]
    have hbddS : BddBelow {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = u / (1 - Real.exp (-u)) ^ (k - 1)} :=
      ⟨1, by rintro y ⟨u, hu, rfl⟩; exact one_le_molloy_ratio (by omega) hu⟩
    have hle : sInf {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = u / (1 - Real.exp (-u)) ^ (k - 1)} ≤ c :=
      csInf_le hbddS hc_mem
    rw [peelabilityThreshold_of_three_le hk] at hlam
    have hclt : c < sInf {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = u / (1 - Real.exp (-u)) ^ (k - 1)} := by
      dsimp only [c]
      have h1 := mul_lt_mul_of_pos_left hlam hkpos
      have hcancel : (k : ℝ) * (1 / (k : ℝ) *
          sInf {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = u / (1 - Real.exp (-u)) ^ (k - 1)}) =
          sInf {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = u / (1 - Real.exp (-u)) ^ (k - 1)} := by
        field_simp [hkpos.ne']
      linarith
    linarith
  rwa [hq_zero] at htend

end PeelabilityThreshold

/-! ### Finite bounded Galton–Watson hypertrees -/

section GaltonWatsonHypertrees

/-- Finite rooted `k`-uniform hypertree of depth `r` and child-edge degree bounded by `D`. -/
inductive BoundedHypertree (k D : ℕ) : ℕ → Type
  | leaf : BoundedHypertree k D 0
  | node {r : ℕ} (d : Fin (D + 1)) (ch : Fin d.1 → Fin (k - 1) → BoundedHypertree k D r) :
      BoundedHypertree k D (r + 1)

private def bhtZeroEquiv (k D : ℕ) : BoundedHypertree k D 0 ≃ Unit where
  toFun | .leaf => ()
  invFun _ := .leaf
  left_inv | .leaf => rfl
  right_inv | () => rfl

private def bhtSuccEquiv (k D r : ℕ) :
    BoundedHypertree k D (r + 1) ≃
      Σ d : Fin (D + 1), (Fin d.1 → Fin (k - 1) → BoundedHypertree k D r) where
  toFun | .node d ch => ⟨d, ch⟩
  invFun p := .node p.1 p.2
  left_inv | .node _ _ => rfl
  right_inv | ⟨_, _⟩ => rfl

/-- Public Fintype & DecidableEq accessors for `BoundedHypertree` and `RawEmb`. -/
@[instance_reducible]
noncomputable def bhtFintype (k D : ℕ) : ∀ r, Fintype (BoundedHypertree k D r)
  | 0 => Fintype.ofEquiv Unit (bhtZeroEquiv k D).symm
  | r + 1 =>
    let _ : Fintype (BoundedHypertree k D r) := bhtFintype k D r
    Fintype.ofEquiv _ (bhtSuccEquiv k D r).symm

/-- Public decidable equality accessor for `BoundedHypertree`. -/
@[instance_reducible]
noncomputable def bhtDecEq (k D : ℕ) : ∀ r, DecidableEq (BoundedHypertree k D r)
  | 0 => (bhtZeroEquiv k D).decidableEq
  | r + 1 =>
    let _ : DecidableEq (BoundedHypertree k D r) := bhtDecEq k D r
    (bhtSuccEquiv k D r).decidableEq

/-- Total number of hyperedges in `T`. -/
@[expose] def bhtEdges {k D : ℕ} : ∀ {r}, BoundedHypertree k D r → ℕ
  | 0, .leaf => 0
  | _ + 1, .node d ch => d.1 + ∑ i : Fin d.1, ∑ j : Fin (k - 1), bhtEdges (ch i j)

/-- A leaf hypertree has zero hyperedges. -/
theorem bhtEdges_leaf {k D : ℕ} :
    bhtEdges (BoundedHypertree.leaf (k := k) (D := D)) = 0 := rfl

/-- Number of internal (non-leaf, depth `< r`) vertices in `T`. -/
@[expose] def bhtInner {k D : ℕ} : ∀ {r}, BoundedHypertree k D r → ℕ
  | 0, .leaf => 0
  | _ + 1, .node d ch => 1 + ∑ i : Fin d.1, ∑ j : Fin (k - 1), bhtInner (ch i j)

/-- Symmetry factor `∏_{u ∈ V°(T)} (d_u! * ((k - 1)!)^{d_u})`. -/
@[expose] def bhtSymFactor {k D : ℕ} : ∀ {r}, BoundedHypertree k D r → ℕ
  | 0, .leaf => 1
  | _ + 1, .node d ch =>
      d.1.factorial * ((k - 1).factorial) ^ d.1 *
        ∏ i : Fin d.1, ∏ j : Fin (k - 1), bhtSymFactor (ch i j)

/-- The symmetry factor of a leaf hypertree is `1`. -/
theorem bhtSymFactor_leaf {k D : ℕ} :
    bhtSymFactor (BoundedHypertree.leaf (k := k) (D := D)) = 1 := rfl

theorem bhtSymFactor_pos {k D : ℕ} : ∀ {r} (T : BoundedHypertree k D r), 0 < bhtSymFactor T
  | 0, .leaf => Nat.zero_lt_one
  | _ + 1, .node d ch => by
    refine Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.factorial_pos _))) ?_
    exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ bhtSymFactor_pos (ch i j)

/-- Non-root survival predicate on a depth-`r` hypertree: leaves survive; an internal node
survives iff at least one child hyperedge has all `k - 1` children surviving. -/
@[expose] def bhtSurvives {k D : ℕ} : ∀ {r}, BoundedHypertree k D r → Bool
  | 0, .leaf => true
  | _ + 1, .node d ch =>
      decide (∃ i : Fin d.1, ∀ j : Fin (k - 1), bhtSurvives (ch i j) = true)

/-- Galton–Watson Poisson(`c`) branching-process weight of `T`. -/
noncomputable def bhtGwWeight {k D : ℕ} (c : ℝ) : ∀ {r}, BoundedHypertree k D r → ℝ
  | 0, .leaf => 1
  | _ + 1, .node d ch =>
      (Real.exp (-c) * c ^ d.1 / (d.1.factorial : ℝ)) *
        ∏ i : Fin d.1, ∏ j : Fin (k - 1), bhtGwWeight c (ch i j)

private lemma bhtGwWeight_nonneg {k D : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ∀ {r} (T : BoundedHypertree k D r), 0 ≤ bhtGwWeight c T
  | 0, .leaf => zero_le_one
  | _ + 1, .node d ch => by
    refine mul_nonneg (by positivity) ?_
    exact Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ bhtGwWeight_nonneg hc (ch i j)

/-- Exact closed form for `bhtGwWeight c T` in terms of `bhtEdges`, `bhtInner`, `bhtSymFactor`. -/
theorem bhtGwWeight_eq_closed {k D : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    ∀ {r} (T : BoundedHypertree k D r),
      bhtGwWeight c T =
        ((c * ((k - 1).factorial : ℝ)) ^ bhtEdges T * Real.exp (-c * (bhtInner T : ℝ))) /
          (bhtSymFactor T : ℝ)
  | 0, .leaf => by simp [bhtGwWeight, bhtEdges, bhtInner, bhtSymFactor]
  | _ + 1, .node d ch => by
    have hih : ∀ i : Fin d.1, ∀ j : Fin (k - 1),
        bhtGwWeight c (ch i j) =
          ((c * ((k - 1).factorial : ℝ)) ^ bhtEdges (ch i j) *
            Real.exp (-c * (bhtInner (ch i j) : ℝ))) / (bhtSymFactor (ch i j) : ℝ) :=
      fun i j ↦ bhtGwWeight_eq_closed hk c (ch i j)
    change (Real.exp (-c) * c ^ d.1 / (d.1.factorial : ℝ)) *
        (∏ i : Fin d.1, ∏ j : Fin (k - 1), bhtGwWeight c (ch i j)) = _
    simp_rw [hih, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      ← Real.exp_sum, ← Finset.mul_sum]
    change (Real.exp (-c) * c ^ d.1 / (d.1.factorial : ℝ)) * _ =
      ((c * ((k - 1).factorial : ℝ)) ^ (d.1 + ∑ i : Fin d.1, ∑ j : Fin (k - 1), bhtEdges (ch i j)) *
        Real.exp (-c * ((1 + ∑ i : Fin d.1, ∑ j : Fin (k - 1), bhtInner (ch i j) : ℕ) : ℝ))) /
        ((d.1.factorial * ((k - 1).factorial) ^ d.1 *
          ∏ i : Fin d.1, ∏ j : Fin (k - 1), bhtSymFactor (ch i j) : ℕ) : ℝ)
    push_cast
    rw [pow_add, mul_pow, mul_add, mul_one, Real.exp_add]
    have hf1 : (d.1.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d.1).ne'
    have hf2 : (((k - 1).factorial : ℝ)) ^ d.1 ≠ 0 := by
      exact pow_ne_zero _ (by exact_mod_cast (Nat.factorial_pos (k - 1)).ne')
    have hf3 : (∏ i : Fin d.1, ∏ j : Fin (k - 1), (bhtSymFactor (ch i j) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
        exact_mod_cast (bhtSymFactor_pos (ch i j)).ne'
    field_simp [hf1, hf2, hf3]
    simp_rw [mul_pow]
    ring

/-- Total Poisson weight of depth-`r` trees with max down-degree `D`. -/
private noncomputable def gwTotal (k D : ℕ) (c : ℝ) (r : ℕ) : ℝ :=
  @Finset.sum (BoundedHypertree k D r) ℝ _ (@Finset.univ _ (bhtFintype k D r)) (bhtGwWeight c)

/-- Surviving Poisson weight of depth-`r` trees with max down-degree `D`. -/
private noncomputable def gwSurv (k D : ℕ) (c : ℝ) (r : ℕ) : ℝ :=
  @Finset.sum (BoundedHypertree k D r) ℝ _ (@Finset.univ _ (bhtFintype k D r))
    (fun T ↦ if bhtSurvives T = true then bhtGwWeight c T else 0)

private lemma hasSum_poisson_weight (c : ℝ) :
    HasSum (fun d : ℕ ↦ Real.exp (-c) * c ^ d / (d.factorial : ℝ)) 1 := by
  have hexp : HasSum (fun d : ℕ ↦ c ^ d / (d.factorial : ℝ)) (Real.exp c) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp c
  have hmul := hexp.mul_left (Real.exp (-c))
  have h1 : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h1] at hmul
  exact hmul.congr_fun fun d ↦ by ring

private lemma poisson_partial_sum_le_one {c : ℝ} (hc : 0 ≤ c) (D : ℕ) :
    ∑ d : Fin (D + 1), Real.exp (-c) * c ^ d.1 / (d.1.factorial : ℝ) ≤ 1 := by
  have hhs := hasSum_poisson_weight c
  have hrange : ∑ d : Fin (D + 1), Real.exp (-c) * c ^ d.1 / (d.1.factorial : ℝ) =
      ∑ d ∈ Finset.range (D + 1), Real.exp (-c) * c ^ d / (d.factorial : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun d ↦ Real.exp (-c) * c ^ d / (d.factorial : ℝ)) (D + 1)
  rw [hrange]
  exact sum_le_hasSum (Finset.range (D + 1)) (fun d _ ↦ by positivity) hhs

private lemma gwTotal_succ (k D : ℕ) (c : ℝ) (r : ℕ) :
    gwTotal k D c (r + 1) =
      ∑ d : Fin (D + 1), (Real.exp (-c) * c ^ d.1 / (d.1.factorial : ℝ)) *
        ((gwTotal k D c r) ^ (k - 1)) ^ d.1 := by
  let _ : Fintype (BoundedHypertree k D r) := bhtFintype k D r
  let _ : Fintype (BoundedHypertree k D (r + 1)) := bhtFintype k D (r + 1)
  dsimp only [gwTotal]
  rw [Fintype.sum_equiv (bhtSuccEquiv k D r) _
    (fun p ↦ (Real.exp (-c) * c ^ p.1.1 / (p.1.1.factorial : ℝ)) *
      ∏ i : Fin p.1.1, ∏ j : Fin (k - 1), bhtGwWeight c (p.2 i j))
    (fun T ↦ by cases T; rfl)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  dsimp only
  rw [← Finset.mul_sum]
  congr 1
  have hprod : (∑ ch : Fin d.1 → Fin (k - 1) → BoundedHypertree k D r,
      ∏ i : Fin d.1, ∏ j : Fin (k - 1), bhtGwWeight c (ch i j)) =
      ∏ _i : Fin d.1, ∑ f : Fin (k - 1) → BoundedHypertree k D r,
        ∏ j : Fin (k - 1), bhtGwWeight c (f j) :=
    (Fintype.prod_sum (fun (_ : Fin d.1) (f : Fin (k - 1) → BoundedHypertree k D r) ↦
      ∏ j : Fin (k - 1), bhtGwWeight c (f j))).symm
  rw [hprod]
  have hinner : (∑ f : Fin (k - 1) → BoundedHypertree k D r,
      ∏ j : Fin (k - 1), bhtGwWeight c (f j)) = (gwTotal k D c r) ^ (k - 1) := by
    rw [← Fintype.prod_sum (fun (_ : Fin (k - 1)) (T : BoundedHypertree k D r) ↦ bhtGwWeight c T)]
    simp [Finset.prod_const, gwTotal]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hinner]
  rfl

private lemma gwTotal_mem_Icc (k D : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ r, 0 ≤ gwTotal k D c r ∧ gwTotal k D c r ≤ 1
  | 0 => by
    let _ : Fintype (BoundedHypertree k D 0) := bhtFintype k D 0
    have h1 : gwTotal k D c 0 = 1 := by
      dsimp only [gwTotal]
      rw [Fintype.sum_equiv (bhtZeroEquiv k D) _ (fun _ ↦ (1 : ℝ)) (fun T ↦ by cases T; rfl)]
      simp
    rw [h1]; exact ⟨zero_le_one, le_rfl⟩
  | r + 1 => by
    have ih := gwTotal_mem_Icc k D hc r
    rw [gwTotal_succ]
    refine ⟨Finset.sum_nonneg fun d _ ↦
      mul_nonneg (by positivity) (pow_nonneg (pow_nonneg ih.1 _) _), ?_⟩
    calc ∑ d : Fin (D + 1), (Real.exp (-c) * c ^ d.1 / (d.1.factorial : ℝ)) *
            ((gwTotal k D c r) ^ (k - 1)) ^ d.1
        ≤ ∑ d : Fin (D + 1), (Real.exp (-c) * c ^ d.1 / (d.1.factorial : ℝ)) * 1 := by
          refine Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_one₀ (pow_nonneg ih.1 _) (pow_le_one₀ ih.1 ih.2)
      _ ≤ 1 := by simpa using poisson_partial_sum_le_one hc D

private lemma gwSurv_le_gwTotal (k D : ℕ) {c : ℝ} (hc : 0 ≤ c) (r : ℕ) :
    0 ≤ gwSurv k D c r ∧ gwSurv k D c r ≤ gwTotal k D c r := by
  let _ : Fintype (BoundedHypertree k D r) := bhtFintype k D r
  dsimp only [gwSurv, gwTotal]
  refine ⟨Finset.sum_nonneg fun T _ ↦ by
    split_ifs <;> [exact bhtGwWeight_nonneg hc T; exact le_rfl],
    Finset.sum_le_sum fun T _ ↦ by
      split_ifs <;> [exact le_rfl; exact bhtGwWeight_nonneg hc T]⟩

private lemma pow_sub_pow_mono {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1) (d : ℕ) :
    x ^ d - (x - y) ^ d ≤ 1 - (1 - y) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : x ^ (d + 1) - (x - y) ^ (d + 1) =
        x * (x ^ d - (x - y) ^ d) + y * (x - y) ^ d := by rw [pow_succ', pow_succ']; ring
    have h2 : (1 : ℝ) - (1 - y) ^ (d + 1) =
        1 * (1 - (1 - y) ^ d) + y * (1 - y) ^ d := by rw [pow_succ']; ring
    rw [h1, h2]
    have hxy_nn : 0 ≤ x - y := by linarith
    have h1my_nn : 0 ≤ 1 - y := by linarith
    have hdiff_nn : 0 ≤ x ^ d - (x - y) ^ d := by
      have : (x - y) ^ d ≤ x ^ d := pow_le_pow_left₀ hxy_nn (by linarith) d
      linarith
    have ha : x * (x ^ d - (x - y) ^ d) ≤ 1 * (1 - (1 - y) ^ d) :=
      mul_le_mul hx1 ih hdiff_nn zero_le_one
    have hb : y * (x - y) ^ d ≤ y * (1 - y) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxy_nn (by linarith) d) hy0
    linarith

/-- For every truncation degree `D` and depth `r`, the truncated surviving probability is bounded
above by the exact Molloy survival probability `peelSurvProb k c r`. -/
private lemma gwSurv_le_peelSurvProb (k D : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ r, gwSurv k D c r ≤ peelSurvProb k c r
  | 0 => by
    have h := (gwSurv_le_gwTotal k D hc 0).2.trans (gwTotal_mem_Icc k D hc 0).2
    simpa [peelSurvProb] using h
  | r + 1 => by
    let _ : Fintype (BoundedHypertree k D r) := bhtFintype k D r
    let _ : Fintype (BoundedHypertree k D (r + 1)) := bhtFintype k D (r + 1)
    have hdie_sum : gwTotal k D c (r + 1) - gwSurv k D c (r + 1) =
        ∑ d : Fin (D + 1), (Real.exp (-c) * c ^ d.1 / (d.1.factorial : ℝ)) *
          ((gwTotal k D c r) ^ (k - 1) - (gwSurv k D c r) ^ (k - 1)) ^ d.1 := by
      have hdiff : gwTotal k D c (r + 1) - gwSurv k D c (r + 1) =
          ∑ T : BoundedHypertree k D (r + 1),
            if bhtSurvives T = false then bhtGwWeight c T else 0 := by
        dsimp only [gwTotal, gwSurv]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun T _ ↦ by cases bhtSurvives T <;> simp
      rw [hdiff, Fintype.sum_equiv (bhtSuccEquiv k D r) _
        (fun p ↦
          if decide (∃ i : Fin p.1.1, ∀ j : Fin (k - 1), bhtSurvives (p.2 i j) = true) = false
          then (Real.exp (-c) * c ^ p.1.1 / (p.1.1.factorial : ℝ)) *
            ∏ i : Fin p.1.1, ∏ j : Fin (k - 1), bhtGwWeight c (p.2 i j) else 0)
        (fun T ↦ by cases T; rfl)]
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      dsimp only
      have hfactor : ∀ ch : Fin d.1 → Fin (k - 1) → BoundedHypertree k D r,
          (if decide (∃ i : Fin d.1, ∀ j : Fin (k - 1), bhtSurvives (ch i j) = true) = false
            then (Real.exp (-c) * c ^ d.1 / (d.1.factorial : ℝ)) *
              ∏ i : Fin d.1, ∏ j : Fin (k - 1), bhtGwWeight c (ch i j) else 0) =
          (Real.exp (-c) * c ^ d.1 / (d.1.factorial : ℝ)) *
            ∏ i : Fin d.1, if decide (∀ j : Fin (k - 1), bhtSurvives (ch i j) = true) = false
              then ∏ j : Fin (k - 1), bhtGwWeight c (ch i j) else 0 := by
        intro ch
        by_cases h : ∃ i : Fin d.1, ∀ j : Fin (k - 1), bhtSurvives (ch i j) = true
        · have hdec :
              decide (∃ i : Fin d.1, ∀ j : Fin (k - 1), bhtSurvives (ch i j) = true) = true :=
            decide_eq_true h
          rw [hdec]; simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨i₀, hi₀⟩ := h
          have h0 : (∏ i : Fin d.1,
              if decide (∀ j : Fin (k - 1), bhtSurvives (ch i j) = true) = false
              then ∏ j : Fin (k - 1), bhtGwWeight c (ch i j) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [decide_eq_true hi₀])
          rw [h0, mul_zero]
        · have hdec :
              decide (∃ i : Fin d.1, ∀ j : Fin (k - 1), bhtSurvives (ch i j) = true) = false :=
            decide_eq_false h
          rw [hdec]; simp only [↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hni : ¬ ∀ j : Fin (k - 1), bhtSurvives (ch i j) = true := fun hi ↦ h ⟨i, hi⟩
          simp [decide_eq_false hni]
      rw [Finset.sum_congr rfl fun ch _ ↦ hfactor ch, ← Finset.mul_sum]
      congr 1
      have hprod := (Fintype.prod_sum
        (fun (_ : Fin d.1) (f : Fin (k - 1) → BoundedHypertree k D r) ↦
          if decide (∀ j : Fin (k - 1), bhtSurvives (f j) = true) = false
          then ∏ j : Fin (k - 1), bhtGwWeight c (f j) else 0)).symm
      rw [hprod]
      have hinner : (∑ f : Fin (k - 1) → BoundedHypertree k D r,
          if decide (∀ j : Fin (k - 1), bhtSurvives (f j) = true) = false
          then ∏ j : Fin (k - 1), bhtGwWeight c (f j) else 0) =
          (gwTotal k D c r) ^ (k - 1) - (gwSurv k D c r) ^ (k - 1) := by
        have htot : (∑ f : Fin (k - 1) → BoundedHypertree k D r,
            ∏ j : Fin (k - 1), bhtGwWeight c (f j)) = (gwTotal k D c r) ^ (k - 1) := by
          rw [← Fintype.prod_sum
            (fun (_ : Fin (k - 1)) (T : BoundedHypertree k D r) ↦ bhtGwWeight c T)]
          simp [Finset.prod_const, gwTotal]
        have hsurv : (∑ f : Fin (k - 1) → BoundedHypertree k D r,
            if decide (∀ j : Fin (k - 1), bhtSurvives (f j) = true) = true
            then ∏ j : Fin (k - 1), bhtGwWeight c (f j) else 0) = (gwSurv k D c r) ^ (k - 1) := by
          have hf : ∀ f : Fin (k - 1) → BoundedHypertree k D r,
              (if decide (∀ j : Fin (k - 1), bhtSurvives (f j) = true) = true
                then ∏ j : Fin (k - 1), bhtGwWeight c (f j) else 0) =
              ∏ j : Fin (k - 1), if bhtSurvives (f j) = true then bhtGwWeight c (f j) else 0 := by
            intro f
            by_cases h : ∀ j : Fin (k - 1), bhtSurvives (f j) = true
            · simp [h]
            · have hdec : decide (∀ j : Fin (k - 1), bhtSurvives (f j) = true) = false :=
                decide_eq_false h
              rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]
              push Not at h
              obtain ⟨j₀, hj₀⟩ := h
              exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])).symm
          rw [Finset.sum_congr rfl fun f _ ↦ hf f,
            ← Fintype.prod_sum (fun (_ : Fin (k - 1)) (T : BoundedHypertree k D r) ↦
              if bhtSurvives T = true then bhtGwWeight c T else 0)]
          simp [Finset.prod_const, gwSurv]
        rw [← htot, ← hsurv, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun f _ ↦ by
          cases decide (∀ j : Fin (k - 1), bhtSurvives (f j) = true) <;> simp
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hinner]
    have hsurv_eq : gwSurv k D c (r + 1) =
        ∑ d : Fin (D + 1), (Real.exp (-c) * c ^ d.1 / (d.1.factorial : ℝ)) *
          (((gwTotal k D c r) ^ (k - 1)) ^ d.1 -
            ((gwTotal k D c r) ^ (k - 1) - (gwSurv k D c r) ^ (k - 1)) ^ d.1) := by
      have h1 := gwTotal_succ k D c r
      have h2 : gwSurv k D c (r + 1) =
          gwTotal k D c (r + 1) - (gwTotal k D c (r + 1) - gwSurv k D c (r + 1)) := by ring
      rw [h2, hdie_sum, h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hsurv_eq]
    have ih := gwSurv_le_peelSurvProb k D hc r
    have hgt := gwTotal_mem_Icc k D hc r
    have hgs := gwSurv_le_gwTotal k D hc r
    have hq_mem := peelSurvProb_mem_Icc (k := k) hc r
    have hstep : ∀ d : Fin (D + 1),
        ((gwTotal k D c r) ^ (k - 1)) ^ d.1 -
          ((gwTotal k D c r) ^ (k - 1) - (gwSurv k D c r) ^ (k - 1)) ^ d.1 ≤
        1 - (1 - (peelSurvProb k c r) ^ (k - 1)) ^ d.1 := by
      intro d
      have h1 := pow_sub_pow_mono (pow_nonneg hgs.1 (k - 1))
        (pow_le_pow_left₀ hgs.1 hgs.2 (k - 1)) (pow_le_one₀ hgt.1 hgt.2) d.1
      have hpow_le : (gwSurv k D c r) ^ (k - 1) ≤ (peelSurvProb k c r) ^ (k - 1) :=
        pow_le_pow_left₀ hgs.1 ih (k - 1)
      have hsub_le : (1 - (peelSurvProb k c r) ^ (k - 1)) ^ d.1 ≤
          (1 - (gwSurv k D c r) ^ (k - 1)) ^ d.1 :=
        pow_le_pow_left₀ (by linarith [pow_le_one₀ hq_mem.1 hq_mem.2 (n := k - 1)])
          (by linarith) d.1
      linarith
    have hsum_le : ∑ d : Fin (D + 1), (Real.exp (-c) * c ^ d.1 / (d.1.factorial : ℝ)) *
          (((gwTotal k D c r) ^ (k - 1)) ^ d.1 -
            ((gwTotal k D c r) ^ (k - 1) - (gwSurv k D c r) ^ (k - 1)) ^ d.1) ≤
        ∑ d ∈ Finset.range (D + 1), (Real.exp (-c) * c ^ d / (d.factorial : ℝ)) *
          (1 - (1 - (peelSurvProb k c r) ^ (k - 1)) ^ d) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left (hstep d) (by positivity)
    have hhs_all : HasSum (fun d : ℕ ↦ (Real.exp (-c) * c ^ d / (d.factorial : ℝ)) *
        (1 - (1 - (peelSurvProb k c r) ^ (k - 1)) ^ d))
        (1 - Real.exp (-(c * (peelSurvProb k c r) ^ (k - 1)))) := by
      have h1 := hasSum_poisson_weight c
      have h2 : HasSum
          (fun d : ℕ ↦ (c * (1 - (peelSurvProb k c r) ^ (k - 1))) ^ d / (d.factorial : ℝ))
          (Real.exp (c * (1 - (peelSurvProb k c r) ^ (k - 1)))) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
      have h2' := h2.mul_left (Real.exp (-c))
      have he : Real.exp (-c) * Real.exp (c * (1 - (peelSurvProb k c r) ^ (k - 1))) =
          Real.exp (-(c * (peelSurvProb k c r) ^ (k - 1))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he] at h2'
      exact (h1.sub h2').congr_fun fun d ↦ by rw [mul_pow]; ring
    have hnn_term : ∀ d : ℕ, 0 ≤ (Real.exp (-c) * c ^ d / (d.factorial : ℝ)) *
        (1 - (1 - (peelSurvProb k c r) ^ (k - 1)) ^ d) := fun d ↦ by
      have h1 : 0 ≤ 1 - (peelSurvProb k c r) ^ (k - 1) := by
        linarith [pow_le_one₀ hq_mem.1 hq_mem.2 (n := k - 1)]
      have h2 : (1 - (peelSurvProb k c r) ^ (k - 1)) ^ d ≤ 1 :=
        pow_le_one₀ h1 (by linarith [pow_nonneg hq_mem.1 (k - 1)])
      exact mul_nonneg (by positivity) (by linarith)
    exact hsum_le.trans (sum_le_hasSum (Finset.range (D + 1)) (fun d _ ↦ hnn_term d) hhs_all)

/-- For fixed depth `r`, `gwTotal k D c r → 1` as `D → ∞`. -/
private lemma gwTotal_tendsto_one (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ r : ℕ, Tendsto (fun D : ℕ ↦ gwTotal k D c r) atTop (𝓝 1)
  | 0 => by
    have h1 : ∀ D, gwTotal k D c 0 = 1 := fun D ↦ by
      let _ : Fintype (BoundedHypertree k D 0) := bhtFintype k D 0
      dsimp only [gwTotal]
      rw [Fintype.sum_equiv (bhtZeroEquiv k D) _ (fun _ ↦ (1 : ℝ)) (fun T ↦ by cases T; rfl)]
      simp
    simp_rw [h1]; exact tendsto_const_nhds
  | r + 1 => by
    have ih := gwTotal_tendsto_one k hc r
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpois := (hasSum_poisson_weight c).tendsto_sum_nat
    obtain ⟨M, hM⟩ := (hpois.eventually (Ioi_mem_nhds (by linarith : 1 - ε / 2 < 1))).exists
    have hfin : Tendsto (fun D : ℕ ↦
        ∑ d ∈ Finset.range M, (Real.exp (-c) * c ^ d / (d.factorial : ℝ)) *
          ((gwTotal k D c r) ^ (k - 1)) ^ d)
        atTop (𝓝 (∑ d ∈ Finset.range M, Real.exp (-c) * c ^ d / (d.factorial : ℝ))) := by
      refine tendsto_finsetSum (Finset.range M) fun d _ ↦ ?_
      have hp : Tendsto (fun D ↦ ((gwTotal k D c r) ^ (k - 1)) ^ d) atTop (𝓝 1) := by
        simpa [one_pow] using (ih.pow (k - 1)).pow d
      simpa [mul_one] using hp.const_mul (Real.exp (-c) * c ^ d / (d.factorial : ℝ))
    have hev := hfin.eventually (Ioi_mem_nhds (by linarith : 1 - ε < _))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨D₀, hD₀⟩ := hev
    refine ⟨max D₀ M, fun D hD ↦ ?_⟩
    have hD_D0 : D₀ ≤ D := (le_max_left _ _).trans hD
    have hM_D : M ≤ D + 1 := (le_max_right _ _).trans (hD.trans (Nat.le_succ D))
    have hlow : 1 - ε < gwTotal k D c (r + 1) := by
      rw [gwTotal_succ, Fin.sum_univ_eq_sum_range (fun d ↦
        (Real.exp (-c) * c ^ d / (d.factorial : ℝ)) * ((gwTotal k D c r) ^ (k - 1)) ^ d) (D + 1)]
      have hsub : ∑ d ∈ Finset.range M, (Real.exp (-c) * c ^ d / (d.factorial : ℝ)) *
            ((gwTotal k D c r) ^ (k - 1)) ^ d ≤
          ∑ d ∈ Finset.range (D + 1), (Real.exp (-c) * c ^ d / (d.factorial : ℝ)) *
            ((gwTotal k D c r) ^ (k - 1)) ^ d :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM_D) fun d _ _ ↦
          mul_nonneg (by positivity)
            (pow_nonneg (pow_nonneg (gwTotal_mem_Icc k D hc r).1 (k - 1)) d)
      exact (hD₀ D hD_D0).trans_le hsub
    have hhi : gwTotal k D c (r + 1) ≤ 1 := (gwTotal_mem_Icc k D hc (r + 1)).2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- Below the peelability threshold (`k ≥ 3`, `0 < λ < λ_k`), for any `ε > 0`, there exist `R, D`
such that the total Galton–Watson probability of dying trees of depth `R` and max degree `D`
exceeds `1 - ε`. -/
theorem exists_R_D_gwDie_gt {k : ℕ} (hk : 3 ≤ k) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < peelabilityThreshold k) {ε : ℝ} (hε : 0 < ε) :
    ∃ R D : ℕ, 1 - ε <
      @Finset.sum (BoundedHypertree k D R) ℝ _ (@Finset.univ _ (bhtFintype k D R))
        (fun T ↦ if bhtSurvives T = false then bhtGwWeight ((k : ℝ) * lam) T else 0) := by
  set c : ℝ := (k : ℝ) * lam
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨R, hR⟩ := ((peelSurvProb_tendsto_zero hk hlam0 hlam).eventually
    (Iio_mem_nhds (half_pos hε))).exists
  obtain ⟨D, hD⟩ := ((gwTotal_tendsto_one k hc0 R).eventually
    (Ioi_mem_nhds (by linarith : 1 - ε / 2 < 1))).exists
  refine ⟨R, D, ?_⟩
  let _ : Fintype (BoundedHypertree k D R) := bhtFintype k D R
  have hdiff : (∑ T : BoundedHypertree k D R,
      if bhtSurvives T = false then bhtGwWeight c T else 0) =
      gwTotal k D c R - gwSurv k D c R := by
    dsimp only [gwTotal, gwSurv]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ by cases bhtSurvives T <;> simp
  rw [hdiff]
  have hle := gwSurv_le_peelSurvProb k D hc0 R
  linarith

end GaltonWatsonHypertrees

end Papers.arxiv_2203_15496
