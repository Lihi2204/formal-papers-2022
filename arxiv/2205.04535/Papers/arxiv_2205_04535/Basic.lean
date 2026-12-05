module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramis Movassagh, Mario Szegedy, Guanyang
   Wang, "Repeated averages on graphs", arXiv:2205.04535, https://arxiv.org/abs/2205.04535, DOI:
   https://doi.org/10.1214/24-aap2050. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04535.Defs
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Matrix.Mul

/-!
# Repeated Averages on Graphs: Basic Properties, Monotonicity, and Corner Maximizers

Formalization of the foundational structural properties of the repeated averaging process from
Movassagh–Szegedy–Wang (`arXiv:2205.04535`), Sections 6.1 and 3.2.2:

- `two_mul_sum_edgeFinset_sym2Lift`: double-sum edge identity relating undirected edge sums to
  ordered adjacent vertex pairs.
- `singleStep_expect` / `expect_avgWalk_succ` (`lem:singlestep`) and `expect_avgWalk_eq_pow_mulVec`
  (`prop:averaging matrix`): `𝔼[v(t+1) | v(t)] = M v(t)` and `𝔼[v(t)] = M^t v(0)`.
- `avgWalk_linear_comb` (`prop:lincomb`) and `avgWalk_affine`, `avgExpect_affine`,
  `avgMeasure_map_affine` (`prop:translation and scaling`).
- `convexPotential_avgStep_le`, `convexPotential_antitone` (`prop: monotonically`), and
  `lpNorm_pow_antitone`, `l1Norm_sub_vecMean_antitone`, `l2NormSq_sub_vecMean_antitone`
  (`cor:monotonically, special function`).
- `l1UnitBall_eq_convexHull` (`prop:diam`), `avgWalk_neg_dist`, `mixingTimeInit_neg` (`lem:neg`),
  `avgExpect_l1Norm_convex_comb` (`prop:convex_combination`), and `exists_corner_maximizer_l1`
  (`thm: L1, slowest initialization`) with its `mixingTimeL1` corner characterization.
-/

namespace Papers.arxiv_2205_04535

open MeasureTheory
open scoped BigOperators Matrix

public section

variable {V : Type*}

/-! ### Edge double-sum helper and averaging matrix expectations (`prop:averaging matrix`) -/

/-- Double-sum identity over `G.edgeFinset`: twice the sum of a symmetric function over undirected
edges equals the sum over ordered adjacent vertex pairs. -/
theorem two_mul_sum_edgeFinset_sym2Lift [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : V → V → ℝ) (hsymm : ∀ a b, F a b = F b a) :
    2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hsymm⟩ e =
      ∑ i : V, ∑ j : V, if G.Adj i j then F i j else 0 := by
  classical
  let D : Finset (V × V) := Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2)
  have hD : ∑ p ∈ D, F p.1 p.2 = ∑ i : V, ∑ j : V, if G.Adj i j then F i j else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [← hD]
  have hmaps : ∀ p ∈ D, (s(p.1, p.2) : Sym2 V) ∈ G.edgeFinset := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact SimpleGraph.mem_edgeFinset.mpr hp.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at he
    have hab : G.Adj a b := he
    have hne : a ≠ b := G.ne_of_adj hab
    have hfib : D.filter (fun p : V × V ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨u, v⟩
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
    have hpair_ne : (a, b) ≠ (b, a) := fun h ↦ hne (Prod.mk.inj h).1
    rw [hfib, Finset.sum_pair hpair_ne]
    change 2 * F a b = F a b + F b a
    rw [hsymm b a]
    ring

/-- One-step conditional expectation formula (`lem:singlestep` / `prop:averaging matrix`, `t = 1`):
averaging a vector over a uniformly random edge applies `avgMatrix G`. -/
theorem singleStep_expect [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (v : V → ℝ) (k : V) :
    (G.edgeFinset.card : ℝ)⁻¹ * ∑ e : G.edgeFinset, avgStep e.1 v k = (avgMatrix G *ᵥ v) k := by
  have hEpos : (G.edgeFinset.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne'
  let F : V → V → ℝ := fun a b ↦ avgStep s(a, b) v k - v k
  have hsymm : ∀ a b, F a b = F b a := by
    intro a b; simp only [F, Sym2.eq_swap]
  have hdiff : 2 * ∑ e ∈ G.edgeFinset, (avgStep e v k - v k) =
      -(G.lapMatrix ℝ *ᵥ v) k := by
    have hlift : ∑ e ∈ G.edgeFinset, (avgStep e v k - v k) =
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hsymm⟩ e := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ a b => rfl
    rw [hlift, two_mul_sum_edgeFinset_sym2Lift G F hsymm]
    have hterm : ∀ i j : V,
        (if G.Adj i j then F i j else 0) =
          (if i = k ∧ G.Adj k j then (v j - v k) / 2 else 0) +
          (if j = k ∧ G.Adj i k then (v i - v k) / 2 else 0) := by
      intro i j
      by_cases hadj : G.Adj i j
      · have hne : i ≠ j := G.ne_of_adj hadj
        by_cases hik : i = k
        · subst hik
          have hjk : j ≠ i := Ne.symm hne
          simp only [F, hadj, ↓reduceIte, true_and, hjk, false_and, add_zero, avgStep_mk_left]
          ring
        · by_cases hjk : j = k
          · subst hjk
            simp only [F, hadj, ↓reduceIte, hik, false_and, true_and, zero_add, avgStep_mk_right]
            ring
          · have h1 : k ≠ i := Ne.symm hik
            have h2 : k ≠ j := Ne.symm hjk
            simp only [F, hadj, ↓reduceIte, hik, hjk, false_and, add_zero]
            rw [avgStep_mk_of_ne h1 h2, sub_self]
      · have h1 : ¬ (i = k ∧ G.Adj k j) := fun ⟨hi, h⟩ ↦ hadj (hi ▸ h)
        have h2 : ¬ (j = k ∧ G.Adj i k) := fun ⟨hj, h⟩ ↦ hadj (hj ▸ h)
        simp [hadj, h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hnb : ∀ (f : V → ℝ),
        (∑ j : V, if G.Adj k j then f j else 0) = ∑ j ∈ G.neighborFinset k, f j := by
      intro f
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp [SimpleGraph.mem_neighborFinset]
    have hsum1 : (∑ i : V, ∑ j : V, if i = k ∧ G.Adj k j then (v j - v k) / 2 else 0) =
        ∑ j ∈ G.neighborFinset k, (v j - v k) / 2 := by
      have hrewrite : ∀ i : V,
          (∑ j : V, if i = k ∧ G.Adj k j then (v j - v k) / 2 else 0) =
            if i = k then ∑ j ∈ G.neighborFinset k, (v j - v k) / 2 else 0 := by
        intro i
        by_cases hi : i = k
        · subst hi
          simp only [true_and, ↓reduceIte]
          exact hnb (fun j ↦ (v j - v i) / 2)
        · simp [hi]
      simp_rw [hrewrite]
      simp
    have hsum2 : (∑ i : V, ∑ j : V, if j = k ∧ G.Adj i k then (v i - v k) / 2 else 0) =
        ∑ i ∈ G.neighborFinset k, (v i - v k) / 2 := by
      rw [Finset.sum_comm]
      have hrewrite : ∀ j : V,
          (∑ i : V, if j = k ∧ G.Adj i k then (v i - v k) / 2 else 0) =
            if j = k then ∑ i ∈ G.neighborFinset k, (v i - v k) / 2 else 0 := by
        intro j
        by_cases hj : j = k
        · subst hj
          simp only [true_and, ↓reduceIte]
          have hsym : (∑ i : V, if G.Adj i j then (v i - v j) / 2 else 0) =
              ∑ i : V, if G.Adj j i then (v i - v j) / 2 else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [SimpleGraph.adj_comm]
          rw [hsym]
          exact hnb (fun i ↦ (v i - v j) / 2)
        · simp [hj]
      simp_rw [hrewrite]
      simp
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    have hdouble : ∀ j : V, (v j - v k) / 2 + (v j - v k) / 2 = v j - v k := fun j ↦ by ring
    simp_rw [hdouble, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.lapMatrix_mulVec_apply]
    ring
  have hsum_eq : ∑ e : G.edgeFinset, avgStep e.1 v k =
      (G.edgeFinset.card : ℝ) * v k - (G.lapMatrix ℝ *ᵥ v) k / 2 := by
    have hattach : (∑ e : G.edgeFinset, avgStep e.1 v k) =
        ∑ e ∈ G.edgeFinset, avgStep e v k :=
      Finset.sum_coe_sort G.edgeFinset (fun e ↦ avgStep e v k)
    rw [hattach]
    have hsub : ∑ e ∈ G.edgeFinset, (avgStep e v k - v k) =
        (∑ e ∈ G.edgeFinset, avgStep e v k) - (G.edgeFinset.card : ℝ) * v k := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith
  rw [hsum_eq, avgMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hEpos]

/-- Lemma `lem:singlestep`: one-step conditional expectation in terms of `avgMatrix G`. -/
theorem expect_avgWalk_succ [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (t : ℕ) (k : V) :
    avgExpect G hE (fun ω ↦ avgWalk G v₀ (t + 1) ω k) =
      avgExpect G hE (fun ω ↦ (avgMatrix G *ᵥ avgWalk G v₀ t ω) k) := by
  rw [avgExpect_state_succ_last G hE v₀ t (fun v ↦ v k)]
  refine congrArg (avgExpect G hE) ?_
  funext ω
  exact singleStep_expect G hE (avgWalk G v₀ t ω) k

/-- Proposition `prop:averaging matrix` (`eq:E_v(t)`): `𝔼[v(t)] = M^t v(0)`. -/
theorem expect_avgWalk_eq_pow_mulVec [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (t : ℕ) (k : V) :
    avgExpect G hE (fun ω ↦ avgWalk G v₀ t ω k) = ((avgMatrix G ^ t) *ᵥ v₀) k := by
  induction t generalizing k with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, avgExpect_state_zero G hE v₀ (fun v ↦ v k)]
  | succ t ih =>
    rw [expect_avgWalk_succ]
    have hmul : (fun ω ↦ (avgMatrix G *ᵥ avgWalk G v₀ t ω) k) =
        fun ω ↦ ∑ j : V, avgMatrix G k j * avgWalk G v₀ t ω j := by
      funext ω; simp [Matrix.mulVec, dotProduct]
    rw [hmul, avgExpect_state_eq_finset_avg G hE v₀ t (fun w ↦ ∑ j : V, avgMatrix G k j * w j)]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ j : V,
        (G.edgeFinset.card : ℝ)⁻¹ ^ t * ∑ σ : Fin t → G.edgeFinset,
          avgMatrix G k j * avgWalkFin G v₀ σ j =
        avgMatrix G k j * avgExpect G hE (fun ω ↦ avgWalk G v₀ t ω j) := by
      intro j
      rw [avgExpect_state_eq_finset_avg G hE v₀ t (fun w ↦ w j), ← Finset.mul_sum]
      ring
    simp_rw [hterm, ih]
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    rfl

/-- Expectation of a scalar multiple of a state functional. -/
theorem avgExpect_state_smul [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (t : ℕ) (c : ℝ) (φ : (V → ℝ) → ℝ) :
    avgExpect G hE (fun ω ↦ c * φ (avgWalk G v₀ t ω)) =
      c * avgExpect G hE (fun ω ↦ φ (avgWalk G v₀ t ω)) := by
  rw [avgExpect_state_eq_finset_avg G hE v₀ t (fun w ↦ c * φ w),
    avgExpect_state_eq_finset_avg, ← Finset.mul_sum]
  ring

/-! ### Linearity, affine equivariance, and convex monotonicity (`subsec:monoton`) -/

/-- Proposition `prop:lincomb`: the averaging process preserves linear combinations on every fixed
edge sequence. -/
theorem avgWalk_linear_comb [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u₀ v₀ : V → ℝ) (a b : ℝ) (t : ℕ) (ω : ℕ → G.edgeFinset) :
    avgWalk G (a • u₀ + b • v₀) t ω = a • avgWalk G u₀ t ω + b • avgWalk G v₀ t ω := by
  rw [avgWalk_add, avgWalk_smul, avgWalk_smul]

/-- Finite linear combination version of `prop:lincomb`. -/
theorem avgWalk_finset_sum [Fintype V] [DecidableEq V] {ι : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Finset ι) (w : ι → ℝ) (vs : ι → V → ℝ) (t : ℕ)
    (ω : ℕ → G.edgeFinset) :
    avgWalk G (∑ i ∈ s, w i • vs i) t ω = ∑ i ∈ s, w i • avgWalk G (vs i) t ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (0 : V → ℝ) = fun _ ↦ 0 := rfl
    rw [h0, avgWalk_const]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, avgWalk_add, avgWalk_smul, ih]

/-- Proposition `prop:translation and scaling` (pathwise): affine equivariance
`w(t) = λ v(t) - c · 1` for `w(0) = λ v(0) - c · 1`. -/
theorem avgWalk_affine [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V → ℝ) (a c : ℝ) (t : ℕ) (ω : ℕ → G.edgeFinset) :
    avgWalk G (a • v₀ - fun _ ↦ c) t ω = a • avgWalk G v₀ t ω - fun _ ↦ c := by
  rw [avgWalk_sub, avgWalk_smul, avgWalk_const]

/-- Proposition `prop:translation and scaling` (in expectation): for every functional `φ`,
`𝔼[φ(w(t))] = 𝔼[φ(λ v(t) - c · 1)]`. -/
theorem avgExpect_affine [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (a c : ℝ) (t : ℕ) (φ : (V → ℝ) → ℝ) :
    avgExpect G hE (fun ω ↦ φ (avgWalk G (a • v₀ - fun _ ↦ c) t ω)) =
      avgExpect G hE (fun ω ↦ φ (a • avgWalk G v₀ t ω - fun _ ↦ c)) := by
  refine congrArg (avgExpect G hE) ?_
  funext ω
  rw [avgWalk_affine]

/-- Proposition `prop:translation and scaling` (in distribution): equality of pushforward laws
`w(t) =ᵈ λ v(t) - c · 1`. -/
theorem avgMeasure_map_affine [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (a c : ℝ) (t : ℕ) :
    @Measure.map (ℕ → G.edgeFinset) (V → ℝ) (edgeSeqMeasurableSpace G) inferInstance
        (avgWalk G (a • v₀ - fun _ ↦ c) t) (avgMeasure G hE) =
      @Measure.map (ℕ → G.edgeFinset) (V → ℝ) (edgeSeqMeasurableSpace G) inferInstance
        (fun ω ↦ a • avgWalk G v₀ t ω - fun _ ↦ c) (avgMeasure G hE) := by
  have heq : avgWalk G (a • v₀ - fun _ ↦ c) t = fun ω ↦ a • avgWalk G v₀ t ω - fun _ ↦ c := by
    funext ω; exact avgWalk_affine G v₀ a c t ω
  rw [heq]

/-- Convex separable potential `S_f(v) = ∑ᵢ f(vᵢ)` (`prop: monotonically`). -/
def convexPotential [Fintype V] (f : ℝ → ℝ) (v : V → ℝ) : ℝ :=
  ∑ i : V, f (v i)

lemma convexPotential_def [Fintype V] (f : ℝ → ℝ) (v : V → ℝ) :
    convexPotential f v = ∑ i : V, f (v i) := by rfl

/-- Single-step decrease of `S_f` for any convex function `f : ℝ → ℝ`. -/
theorem convexPotential_avgStep_le [Fintype V] [DecidableEq V] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (e : Sym2 V) (v : V → ℝ) :
    convexPotential f (avgStep e v) ≤ convexPotential f v := by
  induction e using Sym2.ind with
  | _ i j =>
    by_cases hij : i = j
    · subst hij
      have hsame : avgStep s(i, i) v = v := by
        funext k
        simp only [avgStep_mk, or_self, add_self_div_two]
        split_ifs with h
        · rw [h]
        · rfl
      rw [hsame]
    · have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      have h1 : convexPotential f (avgStep s(i, j) v) =
          f (avgStep s(i, j) v i) + f (avgStep s(i, j) v j) +
          ∑ k ∈ (Finset.univ.erase i).erase j, f (avgStep s(i, j) v k) := by
        rw [convexPotential_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hj, add_assoc]
      have h2 : convexPotential f v =
          f (v i) + f (v j) + ∑ k ∈ (Finset.univ.erase i).erase j, f (v k) := by
        rw [convexPotential_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hj, add_assoc]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, f (avgStep s(i, j) v k) =
          ∑ k ∈ (Finset.univ.erase i).erase j, f (v k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        rw [avgStep_mk_of_ne hk.2.1 hk.1 v]
      have hmid : 2 * f ((v i + v j) / 2) ≤ f (v i) + f (v j) := by
        have hconv := hf.2 (Set.mem_univ (v i)) (Set.mem_univ (v j))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have harg : (1 / 2 : ℝ) • v i + (1 / 2 : ℝ) • v j = (v i + v j) / 2 := by
          simp [smul_eq_mul]; ring
        rw [harg] at hconv
        simp only [smul_eq_mul] at hconv
        linarith
      rw [h1, h2, hrest, avgStep_mk_left, avgStep_mk_right]
      linarith

/-- Proposition `prop: monotonically` (`eqn: monotonically`): for every convex `f : ℝ → ℝ`,
`t ↦ S_f(v(t))` is pointwise non-increasing along every realization. -/
theorem convexPotential_antitone [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (v₀ : V → ℝ)
    (ω : ℕ → G.edgeFinset) :
    Antitone (fun t ↦ convexPotential f (avgWalk G v₀ t ω)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [avgWalk_succ]
  exact convexPotential_avgStep_le hf (ω t).1 (avgWalk G v₀ t ω)

/-- Convexity of `x ↦ |x|^p` on `ℝ` for `1 ≤ p`. -/
lemma convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x| ^ p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : |a • x + b • y| ≤ a * |x| + b * |y| := by
    calc |a • x + b • y| = |a * x + b * y| := rfl
      _ ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : |a • x + b • y| ^ p ≤ (a * |x| + b * |y|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ p) := convexOn_rpow hp
  have h3 := hconv.2 (Set.mem_Ici.mpr (abs_nonneg x)) (Set.mem_Ici.mpr (abs_nonneg y)) ha hb hab
  simpa [smul_eq_mul] using h2.trans h3

/-- Corollary `cor:monotonically, special function`: for `p ≥ 1`, `‖v(t)‖_p^p` is pointwise
non-increasing. -/
theorem lpNorm_pow_antitone [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℝ} (hp : 1 ≤ p) (v₀ : V → ℝ) (ω : ℕ → G.edgeFinset) :
    Antitone (fun t ↦ lpNorm p (avgWalk G v₀ t ω) ^ p) := by
  have hp0 : 0 < p := by linarith
  have heq : (fun t ↦ lpNorm p (avgWalk G v₀ t ω) ^ p) =
      fun t ↦ convexPotential (fun x : ℝ ↦ |x| ^ p) (avgWalk G v₀ t ω) := by
    funext t
    rw [lpNorm_pow_eq hp0, convexPotential_def]
  rw [heq]
  exact convexPotential_antitone G (convexOn_abs_rpow hp) v₀ ω

/-- Pointwise monotonicity of `‖v(t) - v̄‖₁`. -/
theorem l1Norm_sub_vecMean_antitone [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₀ : V → ℝ) (ω : ℕ → G.edgeFinset) :
    Antitone (fun t ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) := by
  have hshift : ∀ t, avgWalk G v₀ t ω - vecMean v₀ = avgWalk G (v₀ - vecMean v₀) t ω := by
    intro t
    have hmean : avgWalk G (vecMean v₀) t ω = vecMean v₀ := by
      rw [vecMean_def]
      exact avgWalk_const G ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, v₀ i) t ω
    rw [avgWalk_sub, hmean]
  intro s t hst
  dsimp only
  rw [hshift s, hshift t]
  have h := lpNorm_pow_antitone G (le_refl 1) (v₀ - vecMean v₀) ω hst
  simpa [lpNorm_one] using h

/-- Pointwise monotonicity of `‖v(t) - v̄‖₂²`. -/
theorem l2NormSq_sub_vecMean_antitone [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₀ : V → ℝ) (ω : ℕ → G.edgeFinset) :
    Antitone (fun t ↦ l2NormSq (avgWalk G v₀ t ω - vecMean v₀)) := by
  have hshift : ∀ t, avgWalk G v₀ t ω - vecMean v₀ = avgWalk G (v₀ - vecMean v₀) t ω := by
    intro t
    have hmean : avgWalk G (vecMean v₀) t ω = vecMean v₀ := by
      rw [vecMean_def]
      exact avgWalk_const G ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, v₀ i) t ω
    rw [avgWalk_sub, hmean]
  intro s t hst
  dsimp only
  rw [hshift s, hshift t]
  have h := lpNorm_pow_antitone G (by norm_num : (1 : ℝ) ≤ 2) (v₀ - vecMean v₀) ω hst
  simpa [lpNorm_two, Real.rpow_two, l2Norm_sq] using h

/-- Expected `L¹` distance to the mean is non-increasing in `t`. -/
theorem avgExpect_l1Norm_sub_vecMean_antitone [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) :
    Antitone (fun t ↦ avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀))) := by
  intro s t hst
  dsimp only
  let g₁ : (Fin t → G.edgeFinset) → ℝ :=
    fun σ ↦ l1Norm (avgWalkFin G v₀ σ - vecMean v₀)
  let g₂ : (Fin t → G.edgeFinset) → ℝ :=
    fun σ ↦
      l1Norm (avgWalkFin G v₀ (fun i : Fin s ↦ σ ⟨i.val, lt_of_lt_of_le i.isLt hst⟩) - vecMean v₀)
  have hprefix_s : (fun ω : ℕ → G.edgeFinset ↦ l1Norm (avgWalk G v₀ s ω - vecMean v₀)) =
      fun ω ↦ g₂ (fun j : Fin t ↦ ω j.val) := by
    funext ω
    simp [g₂, avgWalk_eq_avgWalkFin]
  have hprefix_t : (fun ω : ℕ → G.edgeFinset ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) =
      fun ω ↦ g₁ (fun j : Fin t ↦ ω j.val) := by
    funext ω
    simp [g₁, avgWalk_eq_avgWalkFin]
  rw [hprefix_s, hprefix_t]
  refine avgExpect_prefix_mono G hE t (g₁ := g₁) (g₂ := g₂) fun σ ↦ ?_
  let ω : ℕ → G.edgeFinset :=
    fun k ↦ if hk : k < t then σ ⟨k, hk⟩ else ⟨hE.choose, hE.choose_spec⟩
  have hσt : avgWalkFin G v₀ σ = avgWalk G v₀ t ω := by
    rw [avgWalk_eq_avgWalkFin]
    congr 1; funext j; simp [ω, j.isLt]
  have hσs : avgWalkFin G v₀ (fun i : Fin s ↦ σ ⟨i.val, lt_of_lt_of_le i.isLt hst⟩) =
      avgWalk G v₀ s ω := by
    rw [avgWalk_eq_avgWalkFin]
    congr 1; funext i; simp [ω, lt_of_lt_of_le i.isLt hst]
  dsimp only [g₁, g₂]
  rw [hσt, hσs]
  exact l1Norm_sub_vecMean_antitone G v₀ ω hst

/-! ### `L¹` unit ball, sign symmetry, convexity, and corner maximizers (`sec: convergence`) -/

/-- The `L¹` unit ball `◇_n = {v ∈ ℝ^V | ‖v‖₁ ≤ 1}`. -/
def l1UnitBall (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {v : V → ℝ | l1Norm v ≤ 1}

lemma mem_l1UnitBall_iff [Fintype V] {v : V → ℝ} : v ∈ l1UnitBall V ↔ l1Norm v ≤ 1 := Iff.rfl

/-- Proposition `prop:diam`: for nonempty finite `V`, the `L¹` unit ball `◇_n` is the convex hull
of `{e₁, …, eₙ, -e₁, …, -eₙ}`. -/
theorem l1UnitBall_eq_convexHull [Fintype V] [DecidableEq V] [Nonempty V] :
    l1UnitBall V =
      convexHull ℝ (Set.range (stdBasis (V := V)) ∪ Set.range (fun i : V ↦ -stdBasis i)) := by
  apply Set.Subset.antisymm
  · intro v hv
    rw [mem_l1UnitBall_iff] at hv
    obtain ⟨i₀⟩ := ‹Nonempty V›
    let r : ℝ := 1 - l1Norm v
    have hr : 0 ≤ r := sub_nonneg.mpr hv
    let S := Set.range (stdBasis (V := V)) ∪ Set.range (fun i : V ↦ -stdBasis i)
    -- Index the convex combination by `V ⊕ Bool` (one term per coordinate plus `±e_{i₀}` slack).
    let w : V ⊕ Bool → ℝ := fun x ↦
      match x with
      | Sum.inl i => |v i|
      | Sum.inr _ => r / 2
    let z : V ⊕ Bool → (V → ℝ) := fun x ↦
      match x with
      | Sum.inl i => if 0 ≤ v i then stdBasis i else -stdBasis i
      | Sum.inr true => stdBasis i₀
      | Sum.inr false => -stdBasis i₀
    have hw_nonneg : ∀ x ∈ (Finset.univ : Finset (V ⊕ Bool)), 0 ≤ w x := by
      intro x _
      cases x with
      | inl i => exact abs_nonneg _
      | inr b => exact div_nonneg hr (by norm_num)
    have hw_sum : ∑ x ∈ (Finset.univ : Finset (V ⊕ Bool)), w x = 1 := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      change (∑ i : V, |v i|) + (r / 2 + r / 2) = 1
      rw [← l1Norm_def]
      dsimp only [r]
      ring
    have hz_mem : ∀ x ∈ (Finset.univ : Finset (V ⊕ Bool)), z x ∈ S := by
      intro x _
      cases x with
      | inl i =>
        dsimp only [z]
        split_ifs
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
      | inr b =>
        cases b
        · exact Or.inr ⟨i₀, rfl⟩
        · exact Or.inl ⟨i₀, rfl⟩
    have hv_eq : ∑ x ∈ (Finset.univ : Finset (V ⊕ Bool)), w x • z x = v := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      have hslack : w (Sum.inr true) * z (Sum.inr true) k +
          w (Sum.inr false) * z (Sum.inr false) k = 0 := by
        simp [w, z]
      rw [hslack, add_zero]
      have hcoord : ∀ i : V, w (Sum.inl i) * z (Sum.inl i) k = if k = i then v i else 0 := by
        intro i
        dsimp only [w, z]
        by_cases hvi : 0 ≤ v i
        · simp only [hvi, ↓reduceIte, stdBasis_apply]
          by_cases hki : k = i
          · simp [hki, abs_of_nonneg hvi]
          · simp [hki]
        · simp only [hvi, ↓reduceIte, Pi.neg_apply, stdBasis_apply]
          by_cases hki : k = i
          · simp [hki, abs_of_neg (lt_of_not_ge hvi)]
          · simp [hki]
      simp_rw [hcoord]
      simp
    rw [← hv_eq]
    exact convex_convexHull ℝ S |>.sum_mem hw_nonneg hw_sum fun x hx ↦
      subset_convexHull ℝ S (hz_mem x hx)
  · refine convexHull_min ?_ ?_
    · rintro v (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · rw [mem_l1UnitBall_iff, l1Norm_stdBasis]
      · rw [mem_l1UnitBall_iff, l1Norm_neg, l1Norm_stdBasis]
    · intro u hu v hv a b ha hb hab
      rw [mem_l1UnitBall_iff] at hu hv ⊢
      calc l1Norm (a • u + b • v) ≤ l1Norm (a • u) + l1Norm (b • v) := l1Norm_add_le _ _
        _ = |a| * l1Norm u + |b| * l1Norm v := by rw [l1Norm_smul, l1Norm_smul]
        _ = a * l1Norm u + b * l1Norm v := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by gcongr
        _ = 1 := by linarith

/-- Lemma `lem:neg`: negating the initial vector preserves the `L¹` distance to the mean along
every path, its expectation, and the fixed-initialization mixing time. -/
theorem l1Norm_avgWalk_neg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V → ℝ) (t : ℕ) (ω : ℕ → G.edgeFinset) :
    l1Norm (avgWalk G (-v₀) t ω - vecMean (-v₀)) = l1Norm (avgWalk G v₀ t ω - vecMean v₀) := by
  rw [avgWalk_neg, vecMean_neg]
  have h : -avgWalk G v₀ t ω - -vecMean v₀ = -(avgWalk G v₀ t ω - vecMean v₀) := by abel
  rw [h, l1Norm_neg]

theorem avgExpect_l1Norm_neg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (t : ℕ) :
    avgExpect G hE (fun ω ↦ l1Norm (avgWalk G (-v₀) t ω - vecMean (-v₀))) =
      avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) := by
  refine congrArg (avgExpect G hE) ?_
  funext ω
  exact l1Norm_avgWalk_neg G v₀ t ω

theorem mixingTimeInit_neg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (ε : ℝ) :
    mixingTimeInit G hE (-v₀) ε = mixingTimeInit G hE v₀ ε := by
  simp only [mixingTimeInit_def, avgExpect_l1Norm_neg]

private lemma vecMean_finset_sum [Fintype V] {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (vs : ι → V → ℝ) :
    vecMean (∑ i ∈ s, w i • vs i) = ∑ i ∈ s, w i • vecMean (vs i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext k; simp [vecMean_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, vecMean_add, vecMean_smul, ih]

private lemma l1Norm_finset_sum_le [Fintype V] {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (xs : ι → V → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    l1Norm (∑ i ∈ s, w i • xs i) ≤ ∑ i ∈ s, w i * l1Norm (xs i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [l1Norm_def]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    calc l1Norm (w a • xs a + ∑ i ∈ s, w i • xs i)
        ≤ l1Norm (w a • xs a) + l1Norm (∑ i ∈ s, w i • xs i) := l1Norm_add_le _ _
      _ = w a * l1Norm (xs a) + l1Norm (∑ i ∈ s, w i • xs i) := by
          rw [l1Norm_smul, abs_of_nonneg hwa]
      _ ≤ w a * l1Norm (xs a) + ∑ i ∈ s, w i * l1Norm (xs i) := by
          gcongr; exact ih hws

/-- Proposition `prop:convex_combination`: expected `L¹` distance to the mean is convex in the
initial vector via synchronous edge coupling. -/
theorem avgExpect_l1Norm_convex_comb [Fintype V] [DecidableEq V] {ι : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (s : Finset ι) (w : ι → ℝ) (vs : ι → V → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (t : ℕ) :
    let v : V → ℝ := ∑ i ∈ s, w i • vs i
    avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v t ω - vecMean v)) ≤
      ∑ i ∈ s, w i * avgExpect G hE (fun ω ↦ l1Norm (avgWalk G (vs i) t ω - vecMean (vs i))) := by
  intro v
  have hmean : vecMean v = ∑ i ∈ s, w i • vecMean (vs i) := vecMean_finset_sum s w vs
  have hpt : ∀ ω : ℕ → G.edgeFinset,
      l1Norm (avgWalk G v t ω - vecMean v) ≤
        ∑ i ∈ s, w i * l1Norm (avgWalk G (vs i) t ω - vecMean (vs i)) := by
    intro ω
    rw [avgWalk_finset_sum, hmean, ← Finset.sum_sub_distrib]
    have hsmul : ∀ i ∈ s,
        w i • avgWalk G (vs i) t ω - w i • vecMean (vs i) =
          w i • (avgWalk G (vs i) t ω - vecMean (vs i)) := fun i _ ↦ (smul_sub _ _ _).symm
    rw [Finset.sum_congr rfl hsmul]
    exact l1Norm_finset_sum_le s w (fun i ↦ avgWalk G (vs i) t ω - vecMean (vs i)) hw
  let g₁ : (Fin t → G.edgeFinset) → ℝ := fun σ ↦ l1Norm (avgWalkFin G v σ - vecMean v)
  let g₂ : (Fin t → G.edgeFinset) → ℝ :=
    fun σ ↦ ∑ i ∈ s, w i * l1Norm (avgWalkFin G (vs i) σ - vecMean (vs i))
  have h1 : avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v t ω - vecMean v)) =
      avgExpect G hE (fun ω ↦ g₁ (fun j : Fin t ↦ ω j.val)) := by
    refine congrArg (avgExpect G hE) ?_
    funext ω; simp [g₁, avgWalk_eq_avgWalkFin]
  have hle_prefix : ∀ σ : Fin t → G.edgeFinset, g₁ σ ≤ g₂ σ := by
    intro σ
    let ω : ℕ → G.edgeFinset :=
      fun k ↦ if hk : k < t then σ ⟨k, hk⟩ else ⟨hE.choose, hE.choose_spec⟩
    have hσv : avgWalkFin G v σ = avgWalk G v t ω := by
      rw [avgWalk_eq_avgWalkFin]; congr 1; funext j; simp [ω, j.isLt]
    have hσi : ∀ i ∈ s, avgWalkFin G (vs i) σ = avgWalk G (vs i) t ω := by
      intro i _; rw [avgWalk_eq_avgWalkFin]; congr 1; funext j; simp [ω, j.isLt]
    dsimp only [g₁, g₂]
    rw [hσv]
    have hsum_eq : ∑ i ∈ s, w i * l1Norm (avgWalkFin G (vs i) σ - vecMean (vs i)) =
        ∑ i ∈ s, w i * l1Norm (avgWalk G (vs i) t ω - vecMean (vs i)) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hσi i hi]
    rw [hsum_eq]
    exact hpt ω
  calc avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v t ω - vecMean v))
      = avgExpect G hE (fun ω ↦ g₁ (fun j : Fin t ↦ ω j.val)) := h1
    _ ≤ avgExpect G hE (fun ω ↦ g₂ (fun j : Fin t ↦ ω j.val)) :=
        avgExpect_prefix_mono G hE t hle_prefix
    _ = ((G.edgeFinset.card : ℝ)⁻¹ ^ t) * ∑ σ : Fin t → G.edgeFinset, g₂ σ :=
        avgExpect_prefix_eq_finset_avg G hE t g₂
    _ = ∑ i ∈ s, w i *
          (((G.edgeFinset.card : ℝ)⁻¹ ^ t) *
            ∑ σ : Fin t → G.edgeFinset, l1Norm (avgWalkFin G (vs i) σ - vecMean (vs i))) := by
        dsimp only [g₂]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum]
        ring
    _ = ∑ i ∈ s, w i * avgExpect G hE (fun ω ↦ l1Norm (avgWalk G (vs i) t ω - vecMean (vs i))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [avgExpect_state_eq_finset_avg G hE (vs i) t (fun u ↦ l1Norm (u - vecMean (vs i)))]

/-- Theorem `thm: L1, slowest initialization`: for every graph `G` on a nonempty finite vertex set
`V` and every time `t`, the maximum of `𝔼[‖v(t) - v̄‖₁]` over the `L¹` unit ball (and sphere) is
attained at a standard basis corner `eᵢ`. -/
theorem exists_corner_maximizer_l1 [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (t : ℕ) :
    ∃ i : V, ∀ v₀ : V → ℝ, l1Norm v₀ ≤ 1 →
      avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) ≤
        avgExpect G hE (fun ω ↦ l1Norm (avgWalk G (stdBasis i) t ω - vecMean (stdBasis i))) := by
  let g : V → ℝ := fun i ↦
    avgExpect G hE (fun ω ↦ l1Norm (avgWalk G (stdBasis i) t ω - vecMean (stdBasis i)))
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  refine ⟨i_max, fun v₀ hv₀ ↦ ?_⟩
  have hmem : v₀ ∈ convexHull ℝ
      (Set.range (stdBasis (V := V)) ∪ Set.range (fun i : V ↦ -stdBasis i)) := by
    rw [← l1UnitBall_eq_convexHull]; exact hv₀
  rw [convexHull_eq] at hmem
  obtain ⟨ι, s, w, z, hw, hsum, hz, rfl⟩ := hmem
  have hcm : s.centerMass w z = ∑ j ∈ s, w j • z j := s.centerMass_eq_of_sum_1 z hsum
  calc avgExpect G hE
        (fun ω ↦ l1Norm (avgWalk G (s.centerMass w z) t ω - vecMean (s.centerMass w z)))
      = avgExpect G hE (fun ω ↦ l1Norm (avgWalk G (∑ j ∈ s, w j • z j) t ω -
          vecMean (∑ j ∈ s, w j • z j))) := by rw [hcm]
    _ ≤ ∑ j ∈ s, w j * avgExpect G hE (fun ω ↦ l1Norm (avgWalk G (z j) t ω - vecMean (z j))) :=
        avgExpect_l1Norm_convex_comb G hE s w z hw t
    _ ≤ ∑ j ∈ s, w j * g i_max := by
        refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (hw j hj)
        rcases hz j hj with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [← hk]
          exact hi_max k (Finset.mem_univ k)
        · rw [← hk, avgExpect_l1Norm_neg]
          exact hi_max k (Finset.mem_univ k)
    _ = g i_max := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Characterization of `mixingTimeL1` solely via standard basis corner initializations `eᵢ`. -/
theorem mixingTimeL1_eq_sInf_corners [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (ε : ℝ) :
    mixingTimeL1 G hE ε =
      sInf {t : ℕ | ∀ i : V,
        avgExpect G hE
          (fun ω ↦ l1Norm (avgWalk G (stdBasis i) t ω - vecMean (stdBasis i))) ≤ ε} := by
  rw [mixingTimeL1_def]
  congr 1
  ext t
  constructor
  · intro h i
    exact h (stdBasis i) (l1Norm_stdBasis i)
  · intro h v₀ hv₀
    obtain ⟨i_max, hi_max⟩ := exists_corner_maximizer_l1 G hE t
    exact (hi_max v₀ (le_of_eq hv₀)).trans (h i_max)

end

end Papers.arxiv_2205_04535
