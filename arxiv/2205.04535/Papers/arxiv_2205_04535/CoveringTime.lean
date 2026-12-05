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

public import Papers.arxiv_2205_04535.SpectralBounds
public import PaperLib.Combinatorics.SpectralGraph.SpectralExpander
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Repeated Averages on Graphs: `α`-Covering Time and Expander Bounds

Formalization of Section 3.2.2 (`def:covering`, `prop: t_1, alternative bound`,
`prop: nearly regular graph, covering time`, `prop:expander`) and Section 6.3 of
Movassagh–Szegedy–Wang (`arXiv:2205.04535`):

- `supportCard`, `coverTailProb`, `coverTimeFrom`, `coverTime`, `l1HitTailProb`, `expectL1HitTime`:
  support cardinality `n(v) = #{i : V | vᵢ ≠ 0}` and tail-sum expected `α`-covering and `L¹`-hitting
  times (`def:covering`).
- `l1Norm_sub_vecMean_ge_of_supportCard_lt`, `coverTimeFrom_le_expectL1HitTime`, and
  `half_coverTime_le_mixingTimeL1` (`prop: t_1, alternative bound`, exact stopping-time bound and
  repaired `(1 / 2) t_cov(1 - ε) ≤ t_{ε, 1}(G)` mixing-time bound; see
  `README.md#formalization-notes`).
- `coverTime_ge_of_nearly_regular` (`prop: nearly regular graph, covering time`): potential-drift
  coupon-collector bound `t_cov(1 - ε) ≥ (n / (2 C)) log((1 - ε) n)`.
- `algebraicConnectivity_ge_of_isSpectralExpander`, `gammaParam_le_of_isSpectralExpander`, and
  `expander_mixingTimeL1_and_coverTime_bounds` (`prop:expander`): two-sided `Θ_ε(n log n)` bounds on
  both `t_cov(1 - ε, G)` and `t_{ε, 1}(G)` for `(d, μ)`-spectral expanders.
-/

namespace Papers.arxiv_2205_04535

open MeasureTheory
open scoped ENNReal BigOperators Matrix

public section

variable {V : Type*}

/-! ### Internal prefix-extension and basis helpers -/

private lemma stdBasis_nonneg [DecidableEq V] (i x : V) : 0 ≤ stdBasis i x := by
  simp only [stdBasis_apply]
  split_ifs <;> norm_num

private noncomputable def extendEdgeSeq [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) {t : ℕ} (σ : Fin t → G.edgeFinset) :
    ℕ → G.edgeFinset :=
  fun m ↦ if hm : m < t then σ ⟨m, hm⟩ else ⟨hE.choose, hE.choose_spec⟩

private lemma avgWalk_extendEdgeSeq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) {t : ℕ}
    (σ : Fin t → G.edgeFinset) :
    avgWalk G v₀ t (extendEdgeSeq G hE σ) = avgWalkFin G v₀ σ := by
  rw [avgWalk_eq_avgWalkFin]
  congr 1
  funext m
  dsimp only [extendEdgeSeq]
  split_ifs with h
  · rfl
  · exact absurd m.isLt h

private lemma avgWalkFin_cons [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V → ℝ) (e : G.edgeFinset) {t : ℕ} (σ : Fin t → G.edgeFinset) :
    avgWalkFin G v (Fin.cons e σ) = avgWalkFin G (avgStep e.1 v) σ := by
  induction t with
  | zero =>
    rw [avgWalkFin_succ, avgWalkFin_zero, avgWalkFin_zero]
    rfl
  | succ m ih =>
    have hlast :
        (Fin.cons e σ : Fin (m + 2) → G.edgeFinset) (Fin.last (m + 1)) = σ (Fin.last m) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    have hinit :
        (fun i : Fin (m + 1) ↦ (Fin.cons e σ : Fin (m + 2) → G.edgeFinset) i.castSucc) =
          Fin.cons e (fun j : Fin m ↦ σ j.castSucc) := by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simp
    conv_lhs => rw [avgWalkFin_succ]
    conv_rhs => rw [avgWalkFin_succ]
    rw [hlast, hinit, ih (fun j ↦ σ j.castSucc)]

/-! ### Support cardinality and `α`-covering time (`def:covering`) -/

/-- Number of nonzero coordinates `n(v) = #{i : V | vᵢ ≠ 0}` (`def:covering`). -/
noncomputable def supportCard [Fintype V] (v : V → ℝ) : ℕ :=
  (Finset.univ.filter (fun i : V ↦ v i ≠ 0)).card

lemma supportCard_def [Fintype V] (v : V → ℝ) :
    supportCard v = (Finset.univ.filter (fun i : V ↦ v i ≠ 0)).card := by rfl

lemma supportCard_le_card [Fintype V] (v : V → ℝ) :
    supportCard v ≤ Fintype.card V :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

@[simp]
lemma supportCard_stdBasis [Fintype V] [DecidableEq V] (i : V) :
    supportCard (stdBasis i) = 1 := by
  have hfil : Finset.univ.filter (fun j : V ↦ stdBasis i j ≠ 0) = {i} := by
    ext j
    simp [stdBasis_apply]
  rw [supportCard_def, hfil, Finset.card_singleton]

lemma supportCard_le_of_mul_le [Fintype V] {u w : V → ℝ} (hu : ∀ i, 0 ≤ u i)
    {c : ℝ} (hc : 0 < c) (hle : ∀ i, c * u i ≤ w i) :
    supportCard u ≤ supportCard w := by
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ i, ?_⟩
  have hupos : 0 < u i := lt_of_le_of_ne (hu i) (Ne.symm hi.2)
  have hwpos : 0 < w i := lt_of_lt_of_le (mul_pos hc hupos) (hle i)
  exact hwpos.ne'

lemma supportCard_avgStep_ge [Fintype V] [DecidableEq V] (e : Sym2 V) {v : V → ℝ}
    (hv : ∀ i, 0 ≤ v i) :
    supportCard v ≤ supportCard (avgStep e v) := by
  induction e using Sym2.ind with
  | _ a b =>
    refine Finset.card_le_card fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ k, ?_⟩
    rw [avgStep_mk]
    split_ifs with hkab
    · have hkpos : 0 < v k := lt_of_le_of_ne (hv k) (Ne.symm hk.2)
      rcases hkab with rfl | rfl
      · linarith [hv b]
      · linarith [hv a]
    · exact hk.2

lemma supportCard_avgWalk_mono [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {v₀ : V → ℝ} (hv₀ : ∀ i, 0 ≤ v₀ i) (ω : ℕ → G.edgeFinset) :
    Monotone (fun t ↦ supportCard (avgWalk G v₀ t ω)) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [avgWalk_succ]
  exact supportCard_avgStep_ge (ω t).1 (avgWalk_nonneg G hv₀ t ω)

lemma supportCard_avgStep_eq_or_succ [Fintype V] [DecidableEq V] {a b : V} (hab : a ≠ b)
    {v : V → ℝ} (hv : ∀ i, 0 ≤ v i) :
    supportCard (avgStep s(a, b) v) =
      if (v a ≠ 0 ∧ v b = 0) ∨ (v a = 0 ∧ v b ≠ 0) then supportCard v + 1 else supportCard v := by
  let S : Finset V := Finset.univ.filter (fun k : V ↦ v k ≠ 0)
  let S' : Finset V := Finset.univ.filter (fun k : V ↦ avgStep s(a, b) v k ≠ 0)
  change S'.card = if (v a ≠ 0 ∧ v b = 0) ∨ (v a = 0 ∧ v b ≠ 0) then S.card + 1 else S.card
  split_ifs with hsplit
  · rcases hsplit with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hb_not : b ∉ S := by simp [S, hb]
      have hS' : S' = insert b S := by
        ext k
        simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          avgStep_mk]
        by_cases hka : k = a
        · subst hka
          have hkpos : 0 < v k := lt_of_le_of_ne (hv k) (Ne.symm ha)
          simp [hab, ha, show (v k + v b) / 2 ≠ 0 by linarith [hv b]]
        · by_cases hkb : k = b
          · subst hkb
            have hapos : 0 < v a := lt_of_le_of_ne (hv a) (Ne.symm ha)
            simp [show (v a + v k) / 2 ≠ 0 by linarith [hv k]]
          · simp [hka, hkb]
      rw [hS', Finset.card_insert_of_notMem hb_not]
    · have ha_not : a ∉ S := by simp [S, ha]
      have hS' : S' = insert a S := by
        ext k
        simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          avgStep_mk]
        by_cases hka : k = a
        · subst hka
          have hbpos : 0 < v b := lt_of_le_of_ne (hv b) (Ne.symm hb)
          simp [show (v k + v b) / 2 ≠ 0 by linarith [hv k]]
        · by_cases hkb : k = b
          · subst hkb
            have hkpos : 0 < v k := lt_of_le_of_ne (hv k) (Ne.symm hb)
            simp [hab.symm, hb, show (v a + v k) / 2 ≠ 0 by linarith [hv a]]
          · simp [hka, hkb]
      rw [hS', Finset.card_insert_of_notMem ha_not]
  · have hS' : S' = S := by
      ext k
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, avgStep_mk]
      by_cases hkab : k = a ∨ k = b
      · simp only [hkab, ↓reduceIte]
        by_cases hva : v a = 0
        · have hvb : v b = 0 := by
            by_contra hvb
            exact hsplit (Or.inr ⟨hva, hvb⟩)
          rcases hkab with rfl | rfl <;> simp [hva, hvb]
        · have hvb : v b ≠ 0 := fun hvb ↦ hsplit (Or.inl ⟨hva, hvb⟩)
          have hapos : 0 < v a := lt_of_le_of_ne (hv a) (Ne.symm hva)
          have hbpos : 0 < v b := lt_of_le_of_ne (hv b) (Ne.symm hvb)
          have hsum_ne : (v a + v b) / 2 ≠ 0 := by linarith
          rcases hkab with rfl | rfl <;> simp [hva, hvb, hsum_ne]
      · simp [hkab]
    rw [hS']

/-- Tail probability `ℙ_{eᵢ}[n(v(t)) < α n] = 𝔼_{eᵢ}[𝟙_{n(v(t)) < α n}]` that fewer than `α n`
coordinates are nonzero at time `t` when starting at `eᵢ` (`def:covering`). -/
noncomputable def coverTailProb [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (α : ℝ) (i : V) (t : ℕ) : ℝ := by
  classical
  exact avgExpect G hE (fun ω ↦
    if (supportCard (avgWalk G (stdBasis i) t ω) : ℝ) < α * (Fintype.card V : ℝ) then 1 else 0)

lemma coverTailProb_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (α : ℝ) (i : V) (t : ℕ) :
    coverTailProb G hE α i t = by
      classical
      exact avgExpect G hE (fun ω ↦
        if (supportCard (avgWalk G (stdBasis i) t ω) : ℝ) < α * (Fintype.card V : ℝ)
        then 1 else 0) := by
  rfl

/-- Exact finite-horizon average formula for `coverTailProb`. -/
theorem coverTailProb_eq_finset_avg [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (α : ℝ) (i : V) (t : ℕ) :
    coverTailProb G hE α i t =
      ((G.edgeFinset.card : ℝ)⁻¹ ^ t) *
        ((Finset.univ.filter fun σ : Fin t → G.edgeFinset ↦
          (supportCard (avgWalkFin G (stdBasis i) σ) : ℝ) <
            α * (Fintype.card V : ℝ)).card : ℝ) := by
  classical
  dsimp only [coverTailProb]
  rw [avgExpect_state_eq_finset_avg G hE (stdBasis i) t
    (fun w ↦ if (supportCard w : ℝ) < α * (Fintype.card V : ℝ) then (1 : ℝ) else 0)]
  congr 1
  simp [Finset.sum_boole]

lemma coverTailProb_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (α : ℝ) (i : V) (t : ℕ) :
    0 ≤ coverTailProb G hE α i t := by
  rw [coverTailProb_eq_finset_avg]
  positivity

lemma coverTailProb_le_one [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (α : ℝ) (i : V) (t : ℕ) :
    coverTailProb G hE α i t ≤ 1 := by
  rw [coverTailProb_eq_finset_avg]
  have hEpos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have hpow : (0 : ℝ) < (G.edgeFinset.card : ℝ) ^ t := pow_pos hEpos t
  have hcard :
      ((Finset.univ.filter fun σ : Fin t → G.edgeFinset ↦
        (supportCard (avgWalkFin G (stdBasis i) σ) : ℝ) < α * (Fintype.card V : ℝ)).card : ℝ) ≤
      (G.edgeFinset.card : ℝ) ^ t := by
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin t → G.edgeFinset))
      (fun σ ↦ (supportCard (avgWalkFin G (stdBasis i) σ) : ℝ) < α * (Fintype.card V : ℝ))
    have hcast : ((Finset.univ.filter fun σ : Fin t → G.edgeFinset ↦
        (supportCard (avgWalkFin G (stdBasis i) σ) : ℝ) < α * (Fintype.card V : ℝ)).card : ℝ) ≤
        ((Finset.univ : Finset (Fin t → G.edgeFinset)).card : ℝ) := Nat.cast_le.mpr hle
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe G.edgeFinset, Fintype.card_fin,
      Nat.cast_pow] at hcast
    exact hcast
  calc ((G.edgeFinset.card : ℝ)⁻¹ ^ t) *
        ((Finset.univ.filter fun σ : Fin t → G.edgeFinset ↦
          (supportCard (avgWalkFin G (stdBasis i) σ) : ℝ) < α * (Fintype.card V : ℝ)).card : ℝ)
      ≤ ((G.edgeFinset.card : ℝ)⁻¹ ^ t) * (G.edgeFinset.card : ℝ) ^ t :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = 1 := by rw [inv_pow]; field_simp [hpow.ne']

/-- Expected `α`-covering time `t_cov(α, i) = 𝔼_{eᵢ}[T_cov(α, i)] = ∑_{t=0}^∞ ℙ_{eᵢ}[n(v(t)) < α n]`
(`def:covering`). -/
noncomputable def coverTimeFrom [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (α : ℝ) (i : V) : ℝ :=
  ∑' t : ℕ, coverTailProb G hE α i t

lemma coverTimeFrom_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (α : ℝ) (i : V) :
    coverTimeFrom G hE α i = ∑' t : ℕ, coverTailProb G hE α i t := by rfl

/-- Worst-case `α`-covering time `t_cov(α) = max_{i ∈ V} t_cov(α, i)` (`def:covering`). -/
noncomputable def coverTime [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (α : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ coverTimeFrom G hE α i)

lemma coverTime_def [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (α : ℝ) :
    coverTime G hE α = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ coverTimeFrom G hE α i) := by
  rfl

lemma coverTimeFrom_le_coverTime [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (α : ℝ) (i : V) :
    coverTimeFrom G hE α i ≤ coverTime G hE α :=
  Finset.le_sup' (fun j ↦ coverTimeFrom G hE α j) (Finset.mem_univ i)

/-- Tail probability `ℙ_{eᵢ}[‖v(t) - v̄‖₁ ≥ ε] = 𝔼_{eᵢ}[𝟙_{‖v(t) - v̄‖₁ ≥ ε}]` of the `L¹`
`ε`-hitting time starting from `eᵢ`. -/
noncomputable def l1HitTailProb [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (i : V) (ε : ℝ) (t : ℕ) : ℝ := by
  classical
  exact avgExpect G hE (fun ω ↦
    if ε ≤ l1Norm (avgWalk G (stdBasis i) t ω - vecMean (stdBasis i)) then 1 else 0)

lemma l1HitTailProb_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (i : V) (ε : ℝ) (t : ℕ) :
    l1HitTailProb G hE i ε t = by
      classical
      exact avgExpect G hE (fun ω ↦
        if ε ≤ l1Norm (avgWalk G (stdBasis i) t ω - vecMean (stdBasis i)) then 1 else 0) := by
  rfl

/-- Expected `L¹` `ε`-hitting time `𝔼_{eᵢ}[τ_ε(i)] = ∑_{t=0}^∞ ℙ_{eᵢ}[‖v(t) - v̄‖₁ ≥ ε]`
starting from `eᵢ`. -/
noncomputable def expectL1HitTime [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (i : V) (ε : ℝ) : ℝ :=
  ∑' t : ℕ, l1HitTailProb G hE i ε t

lemma expectL1HitTime_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (i : V) (ε : ℝ) :
    expectL1HitTime G hE i ε = ∑' t : ℕ, l1HitTailProb G hE i ε t := by rfl

lemma l1HitTailProb_eq_finset_avg [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (i : V) (ε : ℝ) (t : ℕ) :
    l1HitTailProb G hE i ε t =
      ((G.edgeFinset.card : ℝ)⁻¹ ^ t) *
        ((Finset.univ.filter fun σ : Fin t → G.edgeFinset ↦
          ε ≤ l1Norm (avgWalkFin G (stdBasis i) σ - vecMean (stdBasis i))).card : ℝ) := by
  classical
  dsimp only [l1HitTailProb]
  rw [avgExpect_state_eq_finset_avg G hE (stdBasis i) t
    (fun w ↦ if ε ≤ l1Norm (w - vecMean (stdBasis i)) then (1 : ℝ) else 0)]
  congr 1
  simp [Finset.sum_boole]

lemma l1HitTailProb_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (i : V) (ε : ℝ) (t : ℕ) :
    0 ≤ l1HitTailProb G hE i ε t := by
  rw [l1HitTailProb_eq_finset_avg]
  positivity

/-- In a connected graph, any nonempty proper vertex subset has an incident boundary edge. -/
private lemma exists_boundary_edge_of_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {S : Finset V} (hSne : S.Nonempty)
    (hSlt : S.card < Fintype.card V) :
    ∃ a b : V, G.Adj a b ∧ a ∈ S ∧ b ∉ S := by
  classical
  have hcomp : (Finset.univ \ S).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
      Finset.card_univ]
    omega
  obtain ⟨u, hu⟩ := hSne
  obtain ⟨w, hw⟩ := hcomp
  have hw_not : w ∉ S := (Finset.mem_sdiff.mp hw).2
  obtain ⟨p⟩ := hconn u w
  induction p with
  | nil => exact absurd hu hw_not
  | @cons x y z hadj q ih =>
    by_cases hy : y ∈ S
    · exact ih hy hw hw_not
    · exact ⟨x, y, hadj, hu, hy⟩

/-- Starting from any nonnegative vector with at least one nonzero entry, there exists a finite
`k`-step edge sequence reaching support `min n (supportCard v + k)`. -/
private lemma exists_walk_full_support [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hE : G.edgeFinset.Nonempty) :
    ∀ (k : ℕ) (v : V → ℝ), (∀ x, 0 ≤ v x) → 1 ≤ supportCard v →
      ∃ σ : Fin k → G.edgeFinset, min (Fintype.card V) (supportCard v + k) ≤
        supportCard (avgWalkFin G v σ) := by
  intro k
  induction k with
  | zero =>
    intro v _ _
    exact ⟨Fin.elim0, by rw [Nat.add_zero, avgWalkFin_zero]; exact Nat.min_le_right _ _⟩
  | succ k ih =>
    intro v hv hsupp
    by_cases hfull : supportCard v < Fintype.card V
    · let S : Finset V := Finset.univ.filter (fun x : V ↦ v x ≠ 0)
      have hSne : S.Nonempty :=
        Finset.card_pos.mp (by dsimp only [S, supportCard] at hsupp ⊢; omega)
      obtain ⟨a, b, hadj, haS, hbS⟩ := exists_boundary_edge_of_connected hconn hSne hfull
      have ha : v a ≠ 0 := (Finset.mem_filter.mp haS).2
      have hb : v b = 0 := by
        by_contra hb
        exact hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
      let e : G.edgeFinset := ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hadj⟩
      have hstep : supportCard (avgStep e.1 v) = supportCard v + 1 := by
        rw [supportCard_avgStep_eq_or_succ (G.ne_of_adj hadj) hv]
        simp [ha, hb]
      obtain ⟨σ', hσ'⟩ := ih (avgStep e.1 v) (avgStep_nonneg e.1 hv) (by omega)
      refine ⟨Fin.cons e σ', ?_⟩
      rw [avgWalkFin_cons G v e σ']
      rw [hstep] at hσ'
      have hmin : min (Fintype.card V) (supportCard v + (k + 1)) =
          min (Fintype.card V) (supportCard v + 1 + k) := by omega
      rwa [hmin]
    · have hge : Fintype.card V ≤ supportCard v := Nat.not_lt.mp hfull
      let e : G.edgeFinset := ⟨hE.choose, hE.choose_spec⟩
      obtain ⟨σ', hσ'⟩ := ih (avgStep e.1 v) (avgStep_nonneg e.1 hv)
        (hsupp.trans (supportCard_avgStep_ge e.1 hv))
      refine ⟨Fin.cons e σ', ?_⟩
      rw [avgWalkFin_cons G v e σ']
      have h1 : Fintype.card V ≤ supportCard (avgStep e.1 v) :=
        hge.trans (supportCard_avgStep_ge e.1 hv)
      have h2 : Fintype.card V ≤ min (Fintype.card V) (supportCard (avgStep e.1 v) + k) :=
        le_min le_rfl (by omega)
      exact (Nat.min_le_left _ _).trans (h2.trans hσ')

/-- Submultiplicativity of `coverTailProb` via Markov time-splitting and coordinatewise basis
domination. -/
lemma coverTailProb_add_le [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (α : ℝ) (i : V) (s t : ℕ) {p : ℝ}
    (hbound : ∀ k : V, coverTailProb G hE α k t ≤ p) :
    coverTailProb G hE α i (s + t) ≤ coverTailProb G hE α i s * p := by
  classical
  let ind : (V → ℝ) → ℝ :=
    fun w ↦ if (supportCard w : ℝ) < α * (Fintype.card V : ℝ) then 1 else 0
  have hconv : ∀ (k : V) (r : ℕ),
      coverTailProb G hE α k r = avgExpect G hE (fun ω ↦ ind (avgWalk G (stdBasis k) r ω)) := by
    intro k r
    rw [coverTailProb_eq_finset_avg,
      avgExpect_state_eq_finset_avg G hE (stdBasis k) r ind]
    congr 1
    simp [ind, Finset.sum_boole]
  rw [hconv i (s + t), avgExpect_state_split G hE (stdBasis i) s t ind]
  have hinner : ∀ w : V → ℝ, (∀ x, 0 ≤ w x) → (∑ x : V, w x = 1) →
      avgExpect G hE (fun ω' ↦ ind (avgWalk G w t ω')) ≤ ind w * p := by
    intro w hw hsum
    by_cases hlt : (supportCard w : ℝ) < α * (Fintype.card V : ℝ)
    · have hindw : ind w = 1 := by simp [ind, hlt]
      rw [hindw, one_mul]
      have hne : ∑ x : V, w x ≠ 0 := by rw [hsum]; exact one_ne_zero
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hjpos : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm hj)
      have hdom : ∀ x : V, w j * stdBasis j x ≤ w x := by
        intro x
        by_cases hxj : x = j
        · subst hxj; simp
        · simp [hxj, hw x]
      have hstep_dom : ∀ (ω' : ℕ → G.edgeFinset) (x : V),
          w j * avgWalk G (stdBasis j) t ω' x ≤ avgWalk G w t ω' x := by
        intro ω' x
        have hdecomp : w = w j • stdBasis j + (w - w j • stdBasis j) := by ext y; simp
        have hrem_nn : ∀ y : V, 0 ≤ (w - w j • stdBasis j) y := by
          intro y
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
          exact hdom y
        have hwalk_rem := avgWalk_nonneg G hrem_nn t ω' x
        conv_rhs => rw [hdecomp, avgWalk_add, avgWalk_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      have hmono : avgExpect G hE (fun ω' ↦ ind (avgWalk G w t ω')) ≤
          avgExpect G hE (fun ω' ↦ ind (avgWalk G (stdBasis j) t ω')) := by
        have h1 : (fun ω' : ℕ → G.edgeFinset ↦ ind (avgWalk G w t ω')) =
            fun ω' ↦ ind (avgWalkFin G w (fun m : Fin t ↦ ω' m.val)) := by
          funext ω'; simp [avgWalk_eq_avgWalkFin]
        have h2 : (fun ω' : ℕ → G.edgeFinset ↦ ind (avgWalk G (stdBasis j) t ω')) =
            fun ω' ↦ ind (avgWalkFin G (stdBasis j) (fun m : Fin t ↦ ω' m.val)) := by
          funext ω'; simp [avgWalk_eq_avgWalkFin]
        rw [h1, h2]
        refine avgExpect_prefix_mono G hE t
          (g₁ := fun σ ↦ ind (avgWalkFin G w σ))
          (g₂ := fun σ ↦ ind (avgWalkFin G (stdBasis j) σ)) fun σ ↦ ?_
        rw [← avgWalk_extendEdgeSeq G hE w σ, ← avgWalk_extendEdgeSeq G hE (stdBasis j) σ]
        have hsc :
            supportCard (avgWalk G (stdBasis j) t (extendEdgeSeq G hE σ)) ≤
              supportCard (avgWalk G w t (extendEdgeSeq G hE σ)) :=
          supportCard_le_of_mul_le (avgWalk_nonneg G (stdBasis_nonneg j) t _)
            hjpos (hstep_dom _)
        dsimp only [ind]
        split_ifs with h1' h2'
        · exact le_rfl
        · exact absurd ((Nat.cast_le.mpr hsc).trans_lt h1') h2'
        · exact zero_le_one
        · exact le_rfl
      rw [← hconv j t] at hmono
      exact hmono.trans (hbound j)
    · have hindw : ind w = 0 := by simp [ind, hlt]
      rw [hindw, zero_mul]
      have hzero : avgExpect G hE (fun ω' ↦ ind (avgWalk G w t ω')) = 0 := by
        rw [avgExpect_state_eq_finset_avg G hE w t ind]
        have hsum0 : ∑ σ : Fin t → G.edgeFinset, ind (avgWalkFin G w σ) = 0 := by
          refine Finset.sum_eq_zero fun σ _ ↦ ?_
          rw [← avgWalk_extendEdgeSeq G hE w σ]
          have hsc : supportCard w ≤ supportCard (avgWalk G w t (extendEdgeSeq G hE σ)) := by
            simpa only [avgWalk_zero] using
              supportCard_avgWalk_mono G hw (extendEdgeSeq G hE σ) (Nat.zero_le t)
          have hge :
              α * (Fintype.card V : ℝ) ≤
                (supportCard (avgWalk G w t (extendEdgeSeq G hE σ)) : ℝ) :=
            (not_lt.mp hlt).trans (Nat.cast_le.mpr hsc)
          simp [ind, not_lt.mpr hge]
        rw [hsum0, mul_zero]
      exact le_of_eq hzero
  have hpre :
      avgExpect G hE
        (fun ω ↦ avgExpect G hE (fun ω' ↦ ind (avgWalk G (avgWalk G (stdBasis i) s ω) t ω'))) ≤
        avgExpect G hE (fun ω ↦ ind (avgWalk G (stdBasis i) s ω) * p) := by
    have h1 :
        (fun ω : ℕ → G.edgeFinset ↦
          avgExpect G hE (fun ω' ↦ ind (avgWalk G (avgWalk G (stdBasis i) s ω) t ω'))) =
        fun ω ↦ avgExpect G hE (fun ω' ↦
          ind (avgWalk G (avgWalkFin G (stdBasis i) (fun m : Fin s ↦ ω m.val)) t ω')) := by
      funext ω; simp [avgWalk_eq_avgWalkFin]
    have h2 : (fun ω : ℕ → G.edgeFinset ↦ ind (avgWalk G (stdBasis i) s ω) * p) =
        fun ω ↦ ind (avgWalkFin G (stdBasis i) (fun m : Fin s ↦ ω m.val)) * p := by
      funext ω; simp [avgWalk_eq_avgWalkFin]
    rw [h1, h2]
    refine avgExpect_prefix_mono G hE s
      (g₁ := fun σ ↦ avgExpect G hE (fun ω' ↦ ind (avgWalk G (avgWalkFin G (stdBasis i) σ) t ω')))
      (g₂ := fun σ ↦ ind (avgWalkFin G (stdBasis i) σ) * p) fun σ ↦ ?_
    rw [← avgWalk_extendEdgeSeq G hE (stdBasis i) σ]
    exact hinner _ (avgWalk_nonneg G (stdBasis_nonneg i) s _)
      (by rw [sum_avgWalk]; simp [stdBasis_apply])
  calc avgExpect G hE
        (fun ω ↦ avgExpect G hE (fun ω' ↦ ind (avgWalk G (avgWalk G (stdBasis i) s ω) t ω')))
      ≤ avgExpect G hE (fun ω ↦ ind (avgWalk G (stdBasis i) s ω) * p) := hpre
    _ = p * avgExpect G hE (fun ω ↦ ind (avgWalk G (stdBasis i) s ω)) := by
        simpa [mul_comm] using avgExpect_state_smul G hE (stdBasis i) s p ind
    _ = coverTailProb G hE α i s * p := by rw [← hconv i s, mul_comm]

/-- Geometric block decay from a uniform `t₀`-step tail bound `p < 1` implies summability and the
bound `coverTimeFrom G hE α i ≤ t₀ / (1 - p)`. -/
private lemma summable_and_coverTimeFrom_le_of_step [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (α : ℝ) (i : V)
    {t₀ : ℕ} (ht₀ : 0 < t₀) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hbound : ∀ k : V, coverTailProb G hE α k t₀ ≤ p) :
    Summable (coverTailProb G hE α i) ∧
      coverTimeFrom G hE α i ≤ (t₀ : ℝ) * (1 - p)⁻¹ := by
  have hblock : ∀ (m r : ℕ), coverTailProb G hE α i (m * t₀ + r) ≤ p ^ m := by
    intro m r
    induction m with
    | zero =>
      simp only [zero_mul, zero_add, pow_zero]
      exact coverTailProb_le_one G hE α i r
    | succ m ih =>
      have heq : (m + 1) * t₀ + r = (m * t₀ + r) + t₀ := by ring
      rw [heq, pow_succ]
      calc coverTailProb G hE α i ((m * t₀ + r) + t₀)
          ≤ coverTailProb G hE α i (m * t₀ + r) * p :=
            coverTailProb_add_le G hE α i (m * t₀ + r) t₀ hbound
        _ ≤ p ^ m * p := mul_le_mul_of_nonneg_right ih hp0
  have hsum_range : ∀ M : ℕ,
      ∑ t ∈ Finset.range (M * t₀), coverTailProb G hE α i t ≤ (t₀ : ℝ) * (1 - p)⁻¹ := by
    intro M
    have hsplit : ∑ t ∈ Finset.range (M * t₀), coverTailProb G hE α i t =
        ∑ m ∈ Finset.range M, ∑ r ∈ Finset.range t₀, coverTailProb G hE α i (m * t₀ + r) := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    rw [hsplit]
    have hinner : ∀ m ∈ Finset.range M,
        ∑ r ∈ Finset.range t₀, coverTailProb G hE α i (m * t₀ + r) ≤ (t₀ : ℝ) * p ^ m := by
      intro m _
      calc ∑ r ∈ Finset.range t₀, coverTailProb G hE α i (m * t₀ + r)
          ≤ ∑ _r ∈ Finset.range t₀, p ^ m := Finset.sum_le_sum fun r _ ↦ hblock m r
        _ = (t₀ : ℝ) * p ^ m := by simp
    have hgeom : ∑ m ∈ Finset.range M, p ^ m ≤ (1 - p)⁻¹ :=
      sum_le_hasSum (Finset.range M) (fun _ _ ↦ pow_nonneg hp0 _)
        (hasSum_geometric_of_lt_one hp0 hp1)
    calc ∑ m ∈ Finset.range M, ∑ r ∈ Finset.range t₀, coverTailProb G hE α i (m * t₀ + r)
        ≤ ∑ m ∈ Finset.range M, (t₀ : ℝ) * p ^ m := Finset.sum_le_sum hinner
      _ = (t₀ : ℝ) * ∑ m ∈ Finset.range M, p ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ (t₀ : ℝ) * (1 - p)⁻¹ := mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg t₀)
  have hsum_all : ∀ N : ℕ,
      ∑ t ∈ Finset.range N, coverTailProb G hE α i t ≤ (t₀ : ℝ) * (1 - p)⁻¹ := by
    intro N
    have hle : N ≤ (N + 1) * t₀ := by nlinarith
    calc ∑ t ∈ Finset.range N, coverTailProb G hE α i t
        ≤ ∑ t ∈ Finset.range ((N + 1) * t₀), coverTailProb G hE α i t :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
            (fun t _ _ ↦ coverTailProb_nonneg G hE α i t)
      _ ≤ (t₀ : ℝ) * (1 - p)⁻¹ := hsum_range (N + 1)
  have hsummable : Summable (coverTailProb G hE α i) :=
    summable_of_sum_range_le (fun t ↦ coverTailProb_nonneg G hE α i t) hsum_all
  refine ⟨hsummable, ?_⟩
  rw [coverTimeFrom_def]
  exact hsummable.tsum_le_of_sum_range_le hsum_all

/-- Summability of `coverTailProb` on any connected graph for every `α ≤ 1`. -/
theorem summable_coverTailProb [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) {α : ℝ} (hα : α ≤ 1) (i : V) :
    Summable (coverTailProb G hE α i) := by
  classical
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos
  have hEpos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have hpow_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) ^ n := pow_pos hEpos n
  let p : ℝ := 1 - ((G.edgeFinset.card : ℝ)⁻¹ ^ n)
  have hp0 : 0 ≤ p := by
    dsimp only [p]
    have h1 : (1 : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hE
    have hinv : (G.edgeFinset.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have hpow1 : (G.edgeFinset.card : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) hinv
    linarith
  have hp1 : p < 1 := by
    dsimp only [p]
    have : 0 < (G.edgeFinset.card : ℝ)⁻¹ ^ n := by positivity
    linarith
  refine (summable_and_coverTimeFrom_le_of_step G hE α i hn_pos hp0 hp1 fun k ↦ ?_).1
  rw [coverTailProb_eq_finset_avg]
  obtain ⟨σ₀, hσ₀⟩ := exists_walk_full_support hconn hE n (stdBasis k) (stdBasis_nonneg k)
    (by simp [supportCard_stdBasis])
  have hσ₀_full : supportCard (avgWalkFin G (stdBasis k) σ₀) = n := by
    have hmin : min n (supportCard (stdBasis k) + n) = n := by
      simp [supportCard_stdBasis, n]
    rw [hmin] at hσ₀
    exact le_antisymm (supportCard_le_card _) hσ₀
  let bad := Finset.univ.filter fun σ : Fin n → G.edgeFinset ↦
    (supportCard (avgWalkFin G (stdBasis k) σ) : ℝ) < α * (n : ℝ)
  have hnot_mem : σ₀ ∉ bad := by
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, hσ₀_full, not_lt]
    calc α * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg n)
      _ = (n : ℝ) := one_mul _
  have hsub : bad ⊆ Finset.univ.erase σ₀ :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ _, hnot_mem⟩
  have hcard_le : (bad.card : ℝ) ≤ (G.edgeFinset.card : ℝ) ^ n - 1 := by
    have h1 : bad.card ≤ (Finset.univ.erase σ₀).card := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ σ₀), Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe G.edgeFinset, Fintype.card_fin] at h1
    have hpos1 : 1 ≤ G.edgeFinset.card ^ n := Nat.one_le_pow n _ (Finset.card_pos.mpr hE)
    have hcast : (bad.card : ℝ) ≤ ((G.edgeFinset.card ^ n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
    rw [Nat.cast_sub hpos1, Nat.cast_pow, Nat.cast_one] at hcast
    exact hcast
  calc ((G.edgeFinset.card : ℝ)⁻¹ ^ n) * (bad.card : ℝ)
      ≤ ((G.edgeFinset.card : ℝ)⁻¹ ^ n) * ((G.edgeFinset.card : ℝ) ^ n - 1) :=
        mul_le_mul_of_nonneg_left hcard_le (by positivity)
    _ = 1 - ((G.edgeFinset.card : ℝ)⁻¹ ^ n) := by
        rw [inv_pow]
        field_simp [hpow_pos.ne']

/-! ### Proposition `prop: t_1, alternative bound` (stopping-time & `1/2` mixing-time forms) -/

/-- Support-to-`L¹` lower bound: if a nonnegative probability vector `v` has fewer than `(1 - ε) n`
nonzero entries, then `‖v - v̄‖₁ > 2 ε` (hence `‖v - v̄‖₁ ≥ ε`). -/
theorem l1Norm_sub_vecMean_ge_of_supportCard_lt [Fintype V] {v : V → ℝ}
    (_hv_nn : ∀ j : V, 0 ≤ v j) (hv_sum : ∑ j : V, v j = 1) {ε : ℝ}
    (hsupp : (supportCard v : ℝ) < (1 - ε) * (Fintype.card V : ℝ)) :
    2 * ε < l1Norm (v - vecMean v) := by
  classical
  have hcard_pos : 0 < Fintype.card V := by
    by_contra h0
    rw [not_lt, Nat.le_zero, Fintype.card_eq_zero_iff] at h0
    simp at hv_sum
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hcard_pos
  let S : Finset V := Finset.univ.filter (fun j : V ↦ v j ≠ 0)
  let Z : Finset V := Finset.univ.filter (fun j : V ↦ ¬ v j ≠ 0)
  have hSZ_nat : S.card + Z.card = Fintype.card V := by
    simpa [S, Z] using
      Finset.card_filter_add_card_filter_not (fun j : V ↦ v j ≠ 0) (s := Finset.univ)
  have hSZ : (S.card : ℝ) + (Z.card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hSZ_nat
  have hmean : ∀ j : V, vecMean v j = (Fintype.card V : ℝ)⁻¹ := fun j ↦ by
    simp [vecMean_apply, hv_sum]
  have hsplit : l1Norm (v - vecMean v) =
      (∑ j ∈ S, |v j - vecMean v j|) + (∑ j ∈ Z, |v j - vecMean v j|) := by
    rw [l1Norm_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : V ↦ v j ≠ 0)]
    rfl
  have hZ_sum : ∑ j ∈ Z, |v j - vecMean v j| = (Z.card : ℝ) * (Fintype.card V : ℝ)⁻¹ := by
    have hterm : ∀ j ∈ Z, |v j - vecMean v j| = (Fintype.card V : ℝ)⁻¹ := by
      intro j hj
      have hvj : v j = 0 := not_not.mp (Finset.mem_filter.mp hj).2
      rw [hvj, hmean j, zero_sub, abs_neg, abs_of_pos (inv_pos.mpr hn_pos)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hS_sum : (Z.card : ℝ) * (Fintype.card V : ℝ)⁻¹ ≤ ∑ j ∈ S, |v j - vecMean v j| := by
    have hvS : ∑ j ∈ S, v j = 1 := by
      rw [← hv_sum]
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
      by_contra hvj
      exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩)
    have hZ_eq : (Z.card : ℝ) = (Fintype.card V : ℝ) - (S.card : ℝ) := by linarith
    calc (Z.card : ℝ) * (Fintype.card V : ℝ)⁻¹
        = ((Fintype.card V : ℝ) - (S.card : ℝ)) * (Fintype.card V : ℝ)⁻¹ := by rw [hZ_eq]
      _ = 1 - (S.card : ℝ) * (Fintype.card V : ℝ)⁻¹ := by field_simp [hn_pos.ne']
      _ = ∑ j ∈ S, (v j - vecMean v j) := by
          rw [Finset.sum_sub_distrib, hvS]
          simp_rw [hmean]
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, |v j - vecMean v j| := Finset.sum_le_sum fun j _ ↦ le_abs_self _
  have hZ_gt : ε * (Fintype.card V : ℝ) < (Z.card : ℝ) := by
    change (S.card : ℝ) < (1 - ε) * (Fintype.card V : ℝ) at hsupp
    linarith
  have hdiv := (lt_div_iff₀ hn_pos).mpr hZ_gt
  rw [div_eq_mul_inv] at hdiv
  calc 2 * ε
      < 2 * ((Z.card : ℝ) * (Fintype.card V : ℝ)⁻¹) := mul_lt_mul_of_pos_left hdiv zero_lt_two
    _ ≤ (∑ j ∈ S, |v j - vecMean v j|) + (∑ j ∈ Z, |v j - vecMean v j|) := by linarith
    _ = l1Norm (v - vecMean v) := hsplit.symm

/-- Summability of the `L¹` `ε`-hitting time tail probabilities on any connected graph for
`ε > 0`. -/
theorem summable_l1HitTailProb [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) (i : V) {ε : ℝ} (hε : 0 < ε) :
    Summable (l1HitTailProb G hE i ε) := by
  classical
  have hg : 0 < gammaParam G := gammaParam_pos hconn
  have hg1 : 1 ≤ 2 * gammaParam G := one_le_two_mul_gammaParam hconn
  let r : ℝ := Real.exp (-(4 * gammaParam G)⁻¹)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  let C : ℝ := ε⁻¹ * Real.sqrt (Fintype.card V : ℝ) * l2Norm (stdBasis i - vecMean (stdBasis i))
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (inv_nonneg.mpr hε.le) (Real.sqrt_nonneg _))
    (l2Norm_nonneg _)
  refine Summable.of_nonneg_of_le (fun t ↦ l1HitTailProb_nonneg G hE i ε t) (fun t ↦ ?_)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left C)
  have hmarkov : ε * l1HitTailProb G hE i ε t ≤
      avgExpect G hE (fun ω ↦ l1Norm (avgWalk G (stdBasis i) t ω - vecMean (stdBasis i))) := by
    rw [l1HitTailProb_eq_finset_avg,
      avgExpect_state_eq_finset_avg G hE (stdBasis i) t (fun w ↦ l1Norm (w - vecMean (stdBasis i)))]
    have hsum :
        ε * ((Finset.univ.filter fun σ : Fin t → G.edgeFinset ↦
          ε ≤ l1Norm (avgWalkFin G (stdBasis i) σ - vecMean (stdBasis i))).card : ℝ) ≤
        ∑ σ : Fin t → G.edgeFinset,
          l1Norm (avgWalkFin G (stdBasis i) σ - vecMean (stdBasis i)) := by
      have h1 :
          ε * ((Finset.univ.filter fun σ : Fin t → G.edgeFinset ↦
            ε ≤ l1Norm (avgWalkFin G (stdBasis i) σ - vecMean (stdBasis i))).card : ℝ) =
          ∑ σ : Fin t → G.edgeFinset,
            if ε ≤ l1Norm (avgWalkFin G (stdBasis i) σ - vecMean (stdBasis i)) then ε else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [h1]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      split_ifs with hσ
      · exact hσ
      · exact l1Norm_nonneg _
    calc ε * (((G.edgeFinset.card : ℝ)⁻¹ ^ t) *
          ((Finset.univ.filter fun σ : Fin t → G.edgeFinset ↦
            ε ≤ l1Norm (avgWalkFin G (stdBasis i) σ - vecMean (stdBasis i))).card : ℝ))
        = ((G.edgeFinset.card : ℝ)⁻¹ ^ t) *
            (ε * ((Finset.univ.filter fun σ : Fin t → G.edgeFinset ↦
              ε ≤ l1Norm (avgWalkFin G (stdBasis i) σ - vecMean (stdBasis i))).card : ℝ)) := by ring
      _ ≤ ((G.edgeFinset.card : ℝ)⁻¹ ^ t) *
            ∑ σ : Fin t → G.edgeFinset,
              l1Norm (avgWalkFin G (stdBasis i) σ - vecMean (stdBasis i)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  have hup := l21_convergence_upper hconn hE (stdBasis i) t
  have hexp_le : (1 - (2 * gammaParam G)⁻¹) ^ ((t : ℝ) / 2) ≤ r ^ t := by
    calc (1 - (2 * gammaParam G)⁻¹) ^ ((t : ℝ) / 2)
        ≤ Real.exp (-(t : ℝ) / (4 * gammaParam G)) := by
          have hrate0 : 0 ≤ 1 - (2 * gammaParam G)⁻¹ := by
            have : (2 * gammaParam G)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg1
            linarith
          have h1 : 1 - (2 * gammaParam G)⁻¹ ≤ Real.exp (-(2 * gammaParam G)⁻¹) := by
            have := Real.add_one_le_exp (-(2 * gammaParam G)⁻¹)
            linarith
          calc (1 - (2 * gammaParam G)⁻¹) ^ ((t : ℝ) / 2)
              ≤ (Real.exp (-(2 * gammaParam G)⁻¹)) ^ ((t : ℝ) / 2) :=
                Real.rpow_le_rpow hrate0 h1 (by positivity)
            _ = Real.exp (-(2 * gammaParam G)⁻¹ * ((t : ℝ) / 2)) := (Real.exp_mul _ _).symm
            _ = Real.exp (-(t : ℝ) / (4 * gammaParam G)) := by congr 1; field_simp [hg.ne']; ring
      _ = r ^ t := by
          dsimp only [r]
          rw [← Real.exp_nat_mul]
          congr 1; field_simp [hg.ne']
  have hprod : ε * l1HitTailProb G hE i ε t ≤
      r ^ t * (Real.sqrt (Fintype.card V : ℝ) * l2Norm (stdBasis i - vecMean (stdBasis i))) := by
    have hnn2 : 0 ≤ l2Norm (stdBasis i - vecMean (stdBasis i)) := l2Norm_nonneg _
    calc ε * l1HitTailProb G hE i ε t
        ≤ avgExpect G hE (fun ω ↦ l1Norm (avgWalk G (stdBasis i) t ω - vecMean (stdBasis i))) :=
          hmarkov
      _ ≤ (1 - (2 * gammaParam G)⁻¹) ^ ((t : ℝ) / 2) * Real.sqrt (Fintype.card V : ℝ) *
            l2Norm (stdBasis i - vecMean (stdBasis i)) := hup
      _ ≤ r ^ t * Real.sqrt (Fintype.card V : ℝ) *
            l2Norm (stdBasis i - vecMean (stdBasis i)) := by gcongr
      _ = r ^ t *
            (Real.sqrt (Fintype.card V : ℝ) * l2Norm (stdBasis i - vecMean (stdBasis i))) := by
          ring
  calc l1HitTailProb G hE i ε t
      = ε⁻¹ * (ε * l1HitTailProb G hE i ε t) := by field_simp [hε.ne']
    _ ≤ ε⁻¹ * (r ^ t * (Real.sqrt (Fintype.card V : ℝ) *
          l2Norm (stdBasis i - vecMean (stdBasis i)))) :=
        mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hε.le)
    _ = C * r ^ t := by dsimp only [C]; ring

/-- Proposition `prop: t_1, alternative bound` (exact stopping-time form): for every vertex `i`,
the expected `(1 - ε)`-covering time starting at `eᵢ` is at most the expected `L¹` `ε`-hitting
time starting at `eᵢ`. -/
theorem coverTimeFrom_le_expectL1HitTime [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) (i : V) {ε : ℝ} (hε0 : 0 < ε) :
    coverTimeFrom G hE (1 - ε) i ≤ expectL1HitTime G hE i ε := by
  classical
  have hterm : ∀ t : ℕ, coverTailProb G hE (1 - ε) i t ≤ l1HitTailProb G hE i ε t := by
    intro t
    rw [coverTailProb_eq_finset_avg, l1HitTailProb_eq_finset_avg]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Nat.cast_le.mpr (Finset.card_le_card fun σ hσ ↦ ?_)
    rw [Finset.mem_filter] at hσ ⊢
    refine ⟨Finset.mem_univ σ, ?_⟩
    rw [← avgWalk_extendEdgeSeq G hE (stdBasis i) σ] at hσ ⊢
    have hv_nn : ∀ x : V, 0 ≤ avgWalk G (stdBasis i) t (extendEdgeSeq G hE σ) x :=
      avgWalk_nonneg G (stdBasis_nonneg i) t _
    have hv_sum : ∑ x : V, avgWalk G (stdBasis i) t (extendEdgeSeq G hE σ) x = 1 := by
      rw [sum_avgWalk]; simp [stdBasis_apply]
    have hgt := l1Norm_sub_vecMean_ge_of_supportCard_lt hv_nn hv_sum hσ.2
    rw [vecMean_avgWalk] at hgt
    linarith
  have hα : 1 - ε ≤ 1 := by linarith
  exact (summable_coverTailProb hconn hE hα i).tsum_le_tsum hterm
    (summable_l1HitTailProb hconn hE i hε0)

/-- Proposition `prop: t_1, alternative bound` (repaired `1/2` mixing-time bound; see
`README.md#formalization-notes`
item 3): `(1 / 2) t_cov(1 - ε) ≤ t_{ε, 1}(G)`. -/
theorem half_coverTime_le_mixingTimeL1 [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 / 2 : ℝ) * coverTime G hE (1 - ε) ≤ (mixingTimeL1 G hE ε : ℝ) := by
  classical
  let t₀ : ℕ := mixingTimeL1 G hE ε
  let S : Set ℕ := {t : ℕ | ∀ v₀ : V → ℝ, l1Norm v₀ = 1 →
    avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) ≤ ε}
  let T : ℕ := ⌈4 * gammaParam G * (Real.log (Real.sqrt (Fintype.card V : ℝ)) + Real.log ε⁻¹)⌉₊
  have hT_mem : T ∈ S := by
    intro v₀ hv₀
    have hg : 0 < gammaParam G := gammaParam_pos hconn
    have hg1 : 1 ≤ 2 * gammaParam G := one_le_two_mul_gammaParam hconn
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card V : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hv_le : l2Norm (v₀ - vecMean v₀) ≤ 1 := by
      have h2 : l2Norm v₀ ≤ 1 := by rw [← hv₀]; exact l2Norm_le_l1Norm v₀
      exact (l2Norm_sub_vecMean_le v₀).trans h2
    have hT_ge : 4 * gammaParam G * (Real.log (Real.sqrt (Fintype.card V : ℝ)) + Real.log ε⁻¹) ≤
        (T : ℝ) := Nat.le_ceil _
    have hlog_eq : Real.log (Real.sqrt (Fintype.card V : ℝ)) + Real.log ε⁻¹ =
        -Real.log (ε / Real.sqrt (Fintype.card V : ℝ)) := by
      rw [← Real.log_mul hsqrt_pos.ne' (inv_ne_zero hε0.ne'), ← Real.log_inv]
      congr 1; field_simp [hε0.ne', hsqrt_pos.ne']
    have harg : -(T : ℝ) / (4 * gammaParam G) ≤
        Real.log (ε / Real.sqrt (Fintype.card V : ℝ)) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * gammaParam G)]
      nlinarith
    have hrate0 : 0 ≤ 1 - (2 * gammaParam G)⁻¹ := by
      have : (2 * gammaParam G)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg1
      linarith
    have hexp1 : (1 - (2 * gammaParam G)⁻¹) ^ ((T : ℝ) / 2) ≤
        Real.exp (-(T : ℝ) / (4 * gammaParam G)) := by
      have h1 : 1 - (2 * gammaParam G)⁻¹ ≤ Real.exp (-(2 * gammaParam G)⁻¹) := by
        have := Real.add_one_le_exp (-(2 * gammaParam G)⁻¹)
        linarith
      calc (1 - (2 * gammaParam G)⁻¹) ^ ((T : ℝ) / 2)
          ≤ (Real.exp (-(2 * gammaParam G)⁻¹)) ^ ((T : ℝ) / 2) :=
            Real.rpow_le_rpow hrate0 h1 (by positivity)
        _ = Real.exp (-(2 * gammaParam G)⁻¹ * ((T : ℝ) / 2)) := (Real.exp_mul _ _).symm
        _ = Real.exp (-(T : ℝ) / (4 * gammaParam G)) := by congr 1; field_simp [hg.ne']; ring
    have hexp2 : Real.exp (-(T : ℝ) / (4 * gammaParam G)) * Real.sqrt (Fintype.card V : ℝ) ≤
        ε := by
      calc Real.exp (-(T : ℝ) / (4 * gammaParam G)) * Real.sqrt (Fintype.card V : ℝ)
          ≤ Real.exp (Real.log (ε / Real.sqrt (Fintype.card V : ℝ))) *
              Real.sqrt (Fintype.card V : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) hsqrt_pos.le
        _ = ε := by
            rw [Real.exp_log (div_pos hε0 hsqrt_pos)]
            field_simp [hsqrt_pos.ne']
    calc avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ T ω - vecMean v₀))
        ≤ (1 - (2 * gammaParam G)⁻¹) ^ ((T : ℝ) / 2) * Real.sqrt (Fintype.card V : ℝ) *
            l2Norm (v₀ - vecMean v₀) := l21_convergence_upper hconn hE v₀ T
      _ ≤ (Real.exp (-(T : ℝ) / (4 * gammaParam G)) * Real.sqrt (Fintype.card V : ℝ)) * 1 := by
          have hv_nn : 0 ≤ l2Norm (v₀ - vecMean v₀) := l2Norm_nonneg _
          gcongr
      _ ≤ ε := by linarith
  have ht₀_mem : t₀ ∈ S := by
    dsimp only [t₀]
    rw [mixingTimeL1_def]
    exact Nat.sInf_mem ⟨T, hT_mem⟩
  have htail_half : ∀ k : V, coverTailProb G hE (1 - ε) k t₀ ≤ 1 / 2 := by
    intro k
    have hmarkov : (2 * ε) * coverTailProb G hE (1 - ε) k t₀ ≤
        avgExpect G hE (fun ω ↦ l1Norm (avgWalk G (stdBasis k) t₀ ω - vecMean (stdBasis k))) := by
      rw [coverTailProb_eq_finset_avg,
        avgExpect_state_eq_finset_avg G hE (stdBasis k) t₀
          (fun w ↦ l1Norm (w - vecMean (stdBasis k)))]
      have hsum :
          (2 * ε) * ((Finset.univ.filter fun σ : Fin t₀ → G.edgeFinset ↦
            (supportCard (avgWalkFin G (stdBasis k) σ) : ℝ) <
              (1 - ε) * (Fintype.card V : ℝ)).card : ℝ) ≤
          ∑ σ : Fin t₀ → G.edgeFinset,
            l1Norm (avgWalkFin G (stdBasis k) σ - vecMean (stdBasis k)) := by
        have h1 :
            (2 * ε) * ((Finset.univ.filter fun σ : Fin t₀ → G.edgeFinset ↦
              (supportCard (avgWalkFin G (stdBasis k) σ) : ℝ) <
                (1 - ε) * (Fintype.card V : ℝ)).card : ℝ) =
            ∑ σ : Fin t₀ → G.edgeFinset,
              if (supportCard (avgWalkFin G (stdBasis k) σ) : ℝ) <
                  (1 - ε) * (Fintype.card V : ℝ) then 2 * ε else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [h1]
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        split_ifs with hσ
        · rw [← avgWalk_extendEdgeSeq G hE (stdBasis k) σ] at hσ ⊢
          have hv_nn : ∀ x : V, 0 ≤ avgWalk G (stdBasis k) t₀ (extendEdgeSeq G hE σ) x :=
            avgWalk_nonneg G (stdBasis_nonneg k) t₀ _
          have hv_sum : ∑ x : V, avgWalk G (stdBasis k) t₀ (extendEdgeSeq G hE σ) x = 1 := by
            rw [sum_avgWalk]; simp [stdBasis_apply]
          have hgt := l1Norm_sub_vecMean_ge_of_supportCard_lt hv_nn hv_sum hσ
          rw [vecMean_avgWalk] at hgt
          exact hgt.le
        · exact l1Norm_nonneg _
      calc (2 * ε) * (((G.edgeFinset.card : ℝ)⁻¹ ^ t₀) *
            ((Finset.univ.filter fun σ : Fin t₀ → G.edgeFinset ↦
              (supportCard (avgWalkFin G (stdBasis k) σ) : ℝ) <
                (1 - ε) * (Fintype.card V : ℝ)).card : ℝ))
          = ((G.edgeFinset.card : ℝ)⁻¹ ^ t₀) *
              ((2 * ε) * ((Finset.univ.filter fun σ : Fin t₀ → G.edgeFinset ↦
                (supportCard (avgWalkFin G (stdBasis k) σ) : ℝ) <
                  (1 - ε) * (Fintype.card V : ℝ)).card : ℝ)) := by ring
        _ ≤ ((G.edgeFinset.card : ℝ)⁻¹ ^ t₀) *
              ∑ σ : Fin t₀ → G.edgeFinset,
                l1Norm (avgWalkFin G (stdBasis k) σ - vecMean (stdBasis k)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
    have hexp_le :
        avgExpect G hE (fun ω ↦ l1Norm (avgWalk G (stdBasis k) t₀ ω - vecMean (stdBasis k))) ≤ ε :=
      ht₀_mem (stdBasis k) (l1Norm_stdBasis k)
    have h2ε : 0 < 2 * ε := by linarith
    have hcomb : (2 * ε) * coverTailProb G hE (1 - ε) k t₀ ≤ (2 * ε) * (1 / 2) := by linarith
    exact le_of_mul_le_mul_left hcomb h2ε
  have hcov_le : coverTime G hE (1 - ε) ≤ 2 * (t₀ : ℝ) := by
    rw [coverTime_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rcases Nat.eq_zero_or_pos t₀ with ht₀0 | ht₀pos
    · rw [ht₀0, Nat.cast_zero, mul_zero]
      have h0 := htail_half i
      rw [ht₀0, coverTailProb_eq_finset_avg] at h0
      simp only [pow_zero, one_mul, avgWalkFin_zero, supportCard_stdBasis, Nat.cast_one] at h0
      have hnot_lt : ¬ ((1 : ℝ) < (1 - ε) * (Fintype.card V : ℝ)) := by
        intro hlt
        have hcard1 :
            (Finset.univ.filter fun _ : Fin 0 → G.edgeFinset ↦
              (1 : ℝ) < (1 - ε) * (Fintype.card V : ℝ)).card = 1 := by
          simp [hlt]
        rw [hcard1, Nat.cast_one] at h0
        linarith
      have hterm0 : ∀ t : ℕ, coverTailProb G hE (1 - ε) i t = 0 := by
        intro t
        rw [coverTailProb_eq_finset_avg]
        have hempty :
            (Finset.univ.filter fun σ : Fin t → G.edgeFinset ↦
              (supportCard (avgWalkFin G (stdBasis i) σ) : ℝ) <
                (1 - ε) * (Fintype.card V : ℝ)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro σ _
          rw [← avgWalk_extendEdgeSeq G hE (stdBasis i) σ]
          have hsc :
              1 ≤ supportCard (avgWalk G (stdBasis i) t (extendEdgeSeq G hE σ)) := by
            simpa only [avgWalk_zero, supportCard_stdBasis] using
              supportCard_avgWalk_mono G (stdBasis_nonneg i) (extendEdgeSeq G hE σ) (Nat.zero_le t)
          have h1le :
              (1 : ℝ) ≤ (supportCard (avgWalk G (stdBasis i) t (extendEdgeSeq G hE σ)) : ℝ) := by
            exact_mod_cast hsc
          linarith [not_lt.mp hnot_lt]
        simp [hempty]
      rw [coverTimeFrom_def]
      simp [hterm0]
    · have hbd := (summable_and_coverTimeFrom_le_of_step G hE (1 - ε) i ht₀pos
        (by norm_num) (by norm_num) htail_half).2
      have hinv : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
      rw [hinv] at hbd
      linarith
  linarith

/-! ### Proposition `prop: nearly regular graph, covering time` -/

/-- Potential-drift helper: on a connected nearly-regular graph (`max d_u ≤ C min d_v`), the
expected decrease of the coupon-collector potential `Φ(supportCard v)` in one random edge step is
at most `1_{supportCard v < m}`. -/
private lemma singleStep_coverPotential_drift [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) {C : ℝ} (hC : 0 < C)
    (hreg : ∀ u v : V, (G.degree u : ℝ) ≤ C * (G.degree v : ℝ))
    (m : ℕ) (v : V → ℝ) (hv : ∀ x, 0 ≤ v x) (hsupp1 : 1 ≤ supportCard v) :
    let n : ℝ := Fintype.card V
    let Φ : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Ico k m, n / (2 * C * (j : ℝ))
    Φ (supportCard v) - (if supportCard v < m then 1 else 0) ≤
      (G.edgeFinset.card : ℝ)⁻¹ * ∑ e : G.edgeFinset, Φ (supportCard (avgStep e.1 v)) := by
  classical
  intro n Φ
  have hEpos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  set k : ℕ := supportCard v
  by_cases hkm : k < m
  · simp only [hkm, ↓reduceIte]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
    let B : Finset G.edgeFinset :=
      Finset.univ.filter (fun e : G.edgeFinset ↦ supportCard (avgStep e.1 v) = k + 1)
    have hstep_val : ∀ e : G.edgeFinset,
        Φ (supportCard (avgStep e.1 v)) =
          Φ k - (if e ∈ B then n / (2 * C * (k : ℝ)) else 0) := by
      intro e
      have he_mem : e.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp e.2
      induction e with
      | mk val prop =>
        induction val using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet] at he_mem
          have hab : a ≠ b := G.ne_of_adj he_mem
          have hsc := supportCard_avgStep_eq_or_succ hab hv
          change Φ (supportCard (avgStep s(a, b) v)) =
            Φ k - (if ⟨s(a, b), prop⟩ ∈ B then n / (2 * C * (k : ℝ)) else 0)
          by_cases hinc : (v a ≠ 0 ∧ v b = 0) ∨ (v a = 0 ∧ v b ≠ 0)
          · have hsc1 : supportCard (avgStep s(a, b) v) = k + 1 := by simp [hsc, hinc, k]
            have hmemB : (⟨s(a, b), prop⟩ : G.edgeFinset) ∈ B := by simp [B, hsc1]
            simp only [hmemB, ↓reduceIte, hsc1]
            have hico : Finset.Ico k m = insert k (Finset.Ico (k + 1) m) :=
              (Finset.insert_Ico_succ_left_eq_Ico hkm).symm
            dsimp only [Φ]
            rw [hico, Finset.sum_insert (fun h ↦ lt_irrefl k (Finset.mem_Ico.mp h).1)]
            ring
          · have hsc0 : supportCard (avgStep s(a, b) v) = k := by simp [hsc, hinc, k]
            have hnotB : (⟨s(a, b), prop⟩ : G.edgeFinset) ∉ B := by simp [B, hsc0]
            simp only [hnotB, ↓reduceIte, hsc0, sub_zero]
    simp_rw [hstep_val, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hprob_le : ((B.card : ℝ) / (G.edgeFinset.card : ℝ)) * (n / (2 * C * (k : ℝ))) ≤ 1 := by
      obtain ⟨umax, _, humax⟩ :=
        Finset.exists_max_image Finset.univ (fun u : V ↦ G.degree u) Finset.univ_nonempty
      obtain ⟨umin, _, humin⟩ :=
        Finset.exists_min_image Finset.univ (fun u : V ↦ G.degree u) Finset.univ_nonempty
      have hB_card : (B.card : ℝ) ≤ (k : ℝ) * (G.degree umax : ℝ) := by
        let F : V → V → ℝ :=
          fun a b ↦ if (v a ≠ 0 ∧ v b = 0) ∨ (v b ≠ 0 ∧ v a = 0) then 1 else 0
        have hsymm : ∀ a b, F a b = F b a := fun a b ↦ by dsimp only [F]; simp only [or_comm]
        have hB_eq : (B.card : ℝ) = ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hsymm⟩ e := by
          have h1 : (B.card : ℝ) = ∑ e : G.edgeFinset, if e ∈ B then (1 : ℝ) else 0 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
              Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [h1, Finset.sum_subtype G.edgeFinset (fun _ ↦ Iff.rfl)
            (fun e ↦ Sym2.lift ⟨F, hsymm⟩ e)]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          have he_adj := SimpleGraph.mem_edgeFinset.mp e.2
          rcases e with ⟨val, prop⟩
          induction val using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeSet] at he_adj
            have hsc := supportCard_avgStep_eq_or_succ (G.ne_of_adj he_adj) hv
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hsc, k, F, Sym2.lift_mk]
            by_cases hva : v a = 0 <;> by_cases hvb : v b = 0 <;> simp [hva, hvb]
        have h2 := two_mul_sum_edgeFinset_sym2Lift G F hsymm
        rw [← hB_eq] at h2
        have hbound_pairs :
            (∑ i : V, ∑ j : V, if G.Adj i j then F i j else (0 : ℝ)) ≤
              2 * ((k : ℝ) * (G.degree umax : ℝ)) := by
          have hterm : ∀ i j : V,
              (if G.Adj i j then F i j else (0 : ℝ)) ≤
                (if v i ≠ 0 ∧ G.Adj i j then (1 : ℝ) else 0) +
                (if v j ≠ 0 ∧ G.Adj j i then (1 : ℝ) else 0) := by
            intro i j
            dsimp only [F]
            by_cases hadj : G.Adj i j
            · have hadj' : G.Adj j i := hadj.symm
              simp only [hadj, hadj', ↓reduceIte, and_true]
              by_cases hvi : v i = 0 <;> by_cases hvj : v j = 0 <;> simp [hvi, hvj]
            · have hadj' : ¬ G.Adj j i := fun h ↦ hadj h.symm
              simp [hadj, hadj']
          have hsum1 :
              (∑ i : V, ∑ j : V, if v i ≠ 0 ∧ G.Adj i j then (1 : ℝ) else 0) ≤
                (k : ℝ) * (G.degree umax : ℝ) := by
            have hrow : ∀ i : V,
                (∑ j : V, if v i ≠ 0 ∧ G.Adj i j then (1 : ℝ) else 0) =
                  if v i ≠ 0 then (G.degree i : ℝ) else 0 := by
              intro i
              by_cases hvi : v i ≠ 0
              · simp only [hvi, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
                rw [← Finset.sum_filter]
                have hfil : Finset.univ.filter (fun j : V ↦ G.Adj i j) = G.neighborFinset i := by
                  ext j; simp [SimpleGraph.mem_neighborFinset]
                rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_one,
                  SimpleGraph.card_neighborFinset_eq_degree]
              · simp [hvi]
            simp_rw [hrow, ← Finset.sum_filter]
            calc ∑ i ∈ Finset.univ.filter (fun x : V ↦ v x ≠ 0), (G.degree i : ℝ)
                ≤ ∑ _i ∈ Finset.univ.filter (fun x : V ↦ v x ≠ 0), (G.degree umax : ℝ) :=
                  Finset.sum_le_sum fun i _ ↦
                    Nat.cast_le.mpr (humax i (Finset.mem_univ i))
              _ = (k : ℝ) * (G.degree umax : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  rfl
          have hsum2 :
              (∑ i : V, ∑ j : V, if v j ≠ 0 ∧ G.Adj j i then (1 : ℝ) else 0) ≤
                (k : ℝ) * (G.degree umax : ℝ) := by
            rw [Finset.sum_comm]
            exact hsum1
          calc (∑ i : V, ∑ j : V, if G.Adj i j then F i j else (0 : ℝ))
              ≤ ∑ i : V, ∑ j : V,
                  ((if v i ≠ 0 ∧ G.Adj i j then (1 : ℝ) else 0) +
                   (if v j ≠ 0 ∧ G.Adj j i then (1 : ℝ) else 0)) :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
            _ = (∑ i : V, ∑ j : V, if v i ≠ 0 ∧ G.Adj i j then (1 : ℝ) else 0) +
                (∑ i : V, ∑ j : V, if v j ≠ 0 ∧ G.Adj j i then (1 : ℝ) else 0) := by
                simp_rw [Finset.sum_add_distrib]
            _ ≤ 2 * ((k : ℝ) * (G.degree umax : ℝ)) := by linarith
        linarith
      have hE_ge : n * (G.degree umin : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
        have hsum_deg : (∑ w : V, (G.degree w : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
          exact_mod_cast G.sum_degrees_eq_twice_card_edges
        calc n * (G.degree umin : ℝ) = ∑ _w : V, (G.degree umin : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ ∑ w : V, (G.degree w : ℝ) :=
              Finset.sum_le_sum fun w _ ↦ Nat.cast_le.mpr (humin w (Finset.mem_univ w))
          _ = 2 * (G.edgeFinset.card : ℝ) := hsum_deg
      rw [div_mul_div_comm, div_le_one (by positivity)]
      calc (B.card : ℝ) * n
          ≤ ((k : ℝ) * (G.degree umax : ℝ)) * n :=
            mul_le_mul_of_nonneg_right hB_card hn_pos.le
        _ ≤ ((k : ℝ) * (C * (G.degree umin : ℝ))) * n := by
            have hdeg_C := hreg umax umin
            gcongr
        _ = (k : ℝ) * C * (n * (G.degree umin : ℝ)) := by ring
        _ ≤ (k : ℝ) * C * (2 * (G.edgeFinset.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hE_ge (by positivity)
        _ = (G.edgeFinset.card : ℝ) * (2 * C * (k : ℝ)) := by ring
    calc Φ k - 1
        ≤ Φ k - ((B.card : ℝ) / (G.edgeFinset.card : ℝ)) * (n / (2 * C * (k : ℝ))) := by linarith
      _ = (G.edgeFinset.card : ℝ)⁻¹ *
            ((G.edgeFinset.card : ℝ) * Φ k - (B.card : ℝ) * (n / (2 * C * (k : ℝ)))) := by
          field_simp [hEpos.ne']
  · simp only [hkm, ↓reduceIte, sub_zero]
    have hge : m ≤ k := Nat.not_lt.mp hkm
    have hΦk : Φ k = 0 := Finset.sum_eq_zero fun j hj ↦ by rw [Finset.mem_Ico] at hj; omega
    have hΦe : ∀ e : G.edgeFinset, Φ (supportCard (avgStep e.1 v)) = 0 := by
      intro e
      have hge' : m ≤ supportCard (avgStep e.1 v) := hge.trans (supportCard_avgStep_ge e.1 hv)
      exact Finset.sum_eq_zero fun j hj ↦ by rw [Finset.mem_Ico] at hj; omega
    simp [hΦk, hΦe]

/-- Proposition `prop: nearly regular graph, covering time`: if `G` is connected on `n ≥ 2`
vertices with `max_u d_u ≤ C min_v d_v` (`C > 0`), then for every `ε ∈ (0, 1)`,
`t_cov(1 - ε) ≥ (n / (2 C)) log((1 - ε) n)`. -/
theorem coverTime_ge_of_nearly_regular [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) {C : ℝ} (hC : 0 < C)
    (hreg : ∀ u v : V, (G.degree u : ℝ) ≤ C * (G.degree v : ℝ))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((Fintype.card V : ℝ) / (2 * C)) * Real.log ((1 - ε) * (Fintype.card V : ℝ)) ≤
      coverTime G hE (1 - ε) := by
  classical
  obtain ⟨i₀, _, _⟩ := exists_pair_ne V
  refine le_trans ?_ (coverTimeFrom_le_coverTime G hE (1 - ε) i₀)
  let n : ℝ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε1
  let m : ℕ := ⌈(1 - ε) * n⌉₊
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos h1mε hn_pos)).ne'
  let Φ : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Ico k m, n / (2 * C * (j : ℝ))
  have hΦ_le_one : ∀ k : ℕ, 1 ≤ k → Φ k ≤ Φ 1 * (if k < m then 1 else 0) := by
    intro k hk1
    by_cases hkm : k < m
    · simp only [hkm, ↓reduceIte, mul_one]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hk1 le_rfl) ?_
      intro j hj _
      rw [Finset.mem_Ico] at hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    · simp only [hkm, ↓reduceIte, mul_zero]
      have hge : m ≤ k := Nat.not_lt.mp hkm
      have h0 : Φ k = 0 := Finset.sum_eq_zero fun j hj ↦ by rw [Finset.mem_Ico] at hj; omega
      rw [h0]
  have hstep_exp : ∀ t : ℕ,
      avgExpect G hE (fun ω ↦ Φ (supportCard (avgWalk G (stdBasis i₀) t ω))) -
        coverTailProb G hE (1 - ε) i₀ t ≤
      avgExpect G hE (fun ω ↦ Φ (supportCard (avgWalk G (stdBasis i₀) (t + 1) ω))) := by
    intro t
    have htail_eq :
        coverTailProb G hE (1 - ε) i₀ t =
          avgExpect G hE (fun ω ↦
            if supportCard (avgWalk G (stdBasis i₀) t ω) < m then (1 : ℝ) else 0) := by
      rw [coverTailProb_eq_finset_avg,
        avgExpect_state_eq_finset_avg G hE (stdBasis i₀) t
          (fun w ↦ if supportCard w < m then (1 : ℝ) else 0)]
      congr 1
      have hfil :
          (Finset.univ.filter fun σ : Fin t → G.edgeFinset ↦
            (supportCard (avgWalkFin G (stdBasis i₀) σ) : ℝ) < (1 - ε) * n) =
          (Finset.univ.filter fun σ : Fin t → G.edgeFinset ↦
            supportCard (avgWalkFin G (stdBasis i₀) σ) < m) := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, m, Nat.lt_ceil]
      rw [hfil, Finset.sum_boole]
    rw [htail_eq,
      avgExpect_state_succ_last G hE (stdBasis i₀) t (fun w ↦ Φ (supportCard w)),
      ← avgExpect_state_sub G hE (stdBasis i₀) t
        (fun w ↦ Φ (supportCard w)) (fun w ↦ if supportCard w < m then (1 : ℝ) else 0)]
    have h1 :
        (fun ω : ℕ → G.edgeFinset ↦
          Φ (supportCard (avgWalk G (stdBasis i₀) t ω)) -
            (if supportCard (avgWalk G (stdBasis i₀) t ω) < m then (1 : ℝ) else 0)) =
        fun ω ↦ Φ (supportCard (avgWalkFin G (stdBasis i₀) (fun j : Fin t ↦ ω j.val))) -
          (if supportCard (avgWalkFin G (stdBasis i₀) (fun j : Fin t ↦ ω j.val)) < m
            then (1 : ℝ) else 0) := by
      funext ω; simp [avgWalk_eq_avgWalkFin]
    have h2 :
        (fun ω : ℕ → G.edgeFinset ↦
          (G.edgeFinset.card : ℝ)⁻¹ *
            ∑ e : G.edgeFinset, Φ (supportCard (avgStep e.1 (avgWalk G (stdBasis i₀) t ω)))) =
        fun ω ↦ (G.edgeFinset.card : ℝ)⁻¹ *
          ∑ e : G.edgeFinset,
            Φ (supportCard (avgStep e.1
              (avgWalkFin G (stdBasis i₀) (fun j : Fin t ↦ ω j.val)))) := by
      funext ω; simp [avgWalk_eq_avgWalkFin]
    rw [h1, h2]
    refine avgExpect_prefix_mono G hE t
      (g₁ := fun σ ↦
        Φ (supportCard (avgWalkFin G (stdBasis i₀) σ)) -
          (if supportCard (avgWalkFin G (stdBasis i₀) σ) < m then (1 : ℝ) else 0))
      (g₂ := fun σ ↦
        (G.edgeFinset.card : ℝ)⁻¹ *
          ∑ e : G.edgeFinset, Φ (supportCard (avgStep e.1 (avgWalkFin G (stdBasis i₀) σ))))
      fun σ ↦ ?_
    rw [← avgWalk_extendEdgeSeq G hE (stdBasis i₀) σ]
    have hv_nn : ∀ x : V, 0 ≤ avgWalk G (stdBasis i₀) t (extendEdgeSeq G hE σ) x :=
      avgWalk_nonneg G (stdBasis_nonneg i₀) t _
    have hsc1 : 1 ≤ supportCard (avgWalk G (stdBasis i₀) t (extendEdgeSeq G hE σ)) := by
      simpa only [avgWalk_zero, supportCard_stdBasis] using
        supportCard_avgWalk_mono G (stdBasis_nonneg i₀) (extendEdgeSeq G hE σ) (Nat.zero_le t)
    exact singleStep_coverPotential_drift hE hC hreg m _ hv_nn hsc1
  have htele : ∀ T : ℕ,
      Φ 1 - ∑ t ∈ Finset.range T, coverTailProb G hE (1 - ε) i₀ t ≤
        Φ 1 * coverTailProb G hE (1 - ε) i₀ T := by
    intro T
    have hrec :
        Φ 1 - ∑ t ∈ Finset.range T, coverTailProb G hE (1 - ε) i₀ t ≤
          avgExpect G hE (fun ω ↦ Φ (supportCard (avgWalk G (stdBasis i₀) T ω))) := by
      induction T with
      | zero =>
        rw [Finset.range_zero, Finset.sum_empty, sub_zero,
          avgExpect_state_zero G hE (stdBasis i₀) (fun w ↦ Φ (supportCard w)),
          supportCard_stdBasis]
      | succ T ih =>
        rw [Finset.sum_range_succ]
        have hT := hstep_exp T
        linarith
    have hend :
        avgExpect G hE (fun ω ↦ Φ (supportCard (avgWalk G (stdBasis i₀) T ω))) ≤
          Φ 1 * coverTailProb G hE (1 - ε) i₀ T := by
      have htail_eq :
          Φ 1 * coverTailProb G hE (1 - ε) i₀ T =
            avgExpect G hE (fun ω ↦
              Φ 1 * (if supportCard (avgWalk G (stdBasis i₀) T ω) < m then (1 : ℝ) else 0)) := by
        rw [avgExpect_state_smul G hE (stdBasis i₀) T (Φ 1)
            (fun w ↦ if supportCard w < m then (1 : ℝ) else 0),
          coverTailProb_eq_finset_avg,
          avgExpect_state_eq_finset_avg G hE (stdBasis i₀) T
            (fun w ↦ if supportCard w < m then (1 : ℝ) else 0)]
        congr 2
        have hfil :
            (Finset.univ.filter fun σ : Fin T → G.edgeFinset ↦
              (supportCard (avgWalkFin G (stdBasis i₀) σ) : ℝ) < (1 - ε) * n) =
            (Finset.univ.filter fun σ : Fin T → G.edgeFinset ↦
              supportCard (avgWalkFin G (stdBasis i₀) σ) < m) := by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, m, Nat.lt_ceil]
        rw [hfil, Finset.sum_boole]
      rw [htail_eq]
      have h1 :
          (fun ω : ℕ → G.edgeFinset ↦ Φ (supportCard (avgWalk G (stdBasis i₀) T ω))) =
          fun ω ↦ Φ (supportCard (avgWalkFin G (stdBasis i₀) (fun j : Fin T ↦ ω j.val))) := by
        funext ω; simp [avgWalk_eq_avgWalkFin]
      have h2 :
          (fun ω : ℕ → G.edgeFinset ↦
            Φ 1 * (if supportCard (avgWalk G (stdBasis i₀) T ω) < m then (1 : ℝ) else 0)) =
          fun ω ↦
            Φ 1 * (if supportCard (avgWalkFin G (stdBasis i₀) (fun j : Fin T ↦ ω j.val)) < m
              then (1 : ℝ) else 0) := by
        funext ω; simp [avgWalk_eq_avgWalkFin]
      rw [h1, h2]
      refine avgExpect_prefix_mono G hE T
        (g₁ := fun σ ↦ Φ (supportCard (avgWalkFin G (stdBasis i₀) σ)))
        (g₂ := fun σ ↦ Φ 1 * (if supportCard (avgWalkFin G (stdBasis i₀) σ) < m then 1 else 0))
        fun σ ↦ ?_
      rw [← avgWalk_extendEdgeSeq G hE (stdBasis i₀) σ]
      have hsc1 : 1 ≤ supportCard (avgWalk G (stdBasis i₀) T (extendEdgeSeq G hE σ)) := by
        simpa only [avgWalk_zero, supportCard_stdBasis] using
          supportCard_avgWalk_mono G (stdBasis_nonneg i₀) (extendEdgeSeq G hE σ) (Nat.zero_le T)
      exact hΦ_le_one _ hsc1
    exact hrec.trans hend
  have hΦ1_le : Φ 1 ≤ coverTimeFrom G hE (1 - ε) i₀ := by
    have hα : 1 - ε ≤ 1 := by linarith
    have hsum := summable_coverTailProb hconn hE hα i₀
    have hlim : Filter.Tendsto
        (fun T : ℕ ↦ ∑ t ∈ Finset.range T, coverTailProb G hE (1 - ε) i₀ t)
        Filter.atTop (nhds (coverTimeFrom G hE (1 - ε) i₀)) :=
      hsum.hasSum.tendsto_sum_nat
    have htail0 : Filter.Tendsto (coverTailProb G hE (1 - ε) i₀) Filter.atTop (nhds 0) :=
      hsum.tendsto_atTop_zero
    have hrhs_lim : Filter.Tendsto
        (fun T : ℕ ↦
          (∑ t ∈ Finset.range T, coverTailProb G hE (1 - ε) i₀ t) +
            Φ 1 * coverTailProb G hE (1 - ε) i₀ T)
        Filter.atTop (nhds (coverTimeFrom G hE (1 - ε) i₀ + Φ 1 * 0)) :=
      hlim.add (htail0.const_mul (Φ 1))
    rw [mul_zero, add_zero] at hrhs_lim
    refine ge_of_tendsto hrhs_lim (Filter.Eventually.of_forall fun T ↦ ?_)
    exact sub_le_iff_le_add'.mp (htele T)
  have hharm : Real.log ((1 - ε) * n) ≤ ∑ j ∈ Finset.Ico 1 m, (j : ℝ)⁻¹ := by
    have hstep_log : ∀ j ∈ Finset.Ico 1 m,
        Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) ≤ (j : ℝ)⁻¹ := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hj1_pos hj_pos)
      rw [Real.log_div hj1_pos.ne' hj_pos.ne'] at hlog
      have hsub : ((j + 1 : ℕ) : ℝ) / (j : ℝ) - 1 = (j : ℝ)⁻¹ := by
        rw [Nat.cast_add, Nat.cast_one]
        field_simp [hj_pos.ne']
        ring
      linarith
    have htele_log :
        ∑ j ∈ Finset.Ico 1 m, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) =
          Real.log (m : ℝ) := by
      rw [Finset.sum_Ico_sub (fun j : ℕ ↦ Real.log (j : ℝ)) hm_pos]
      simp
    have hlog_le : Real.log ((1 - ε) * n) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (mul_pos h1mε hn_pos) (Nat.le_ceil _)
    calc Real.log ((1 - ε) * n)
        ≤ Real.log (m : ℝ) := hlog_le
      _ = ∑ j ∈ Finset.Ico 1 m, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) :=
          htele_log.symm
      _ ≤ ∑ j ∈ Finset.Ico 1 m, (j : ℝ)⁻¹ := Finset.sum_le_sum hstep_log
  have hΦ1_eq : Φ 1 = (n / (2 * C)) * ∑ j ∈ Finset.Ico 1 m, (j : ℝ)⁻¹ := by
    dsimp only [Φ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  calc (n / (2 * C)) * Real.log ((1 - ε) * n)
      ≤ (n / (2 * C)) * ∑ j ∈ Finset.Ico 1 m, (j : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = Φ 1 := hΦ1_eq.symm
    _ ≤ coverTimeFrom G hE (1 - ε) i₀ := hΦ1_le

/-! ### Proposition `prop:expander` -/

/-- Spectral gap lower bound `d - μ ≤ λ₂(G)` for any `(d, μ)`-spectral expander. -/
theorem algebraicConnectivity_ge_of_isSpectralExpander [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ) :
    (d : ℝ) - μ ≤ G.algebraicConnectivity := by
  classical
  obtain ⟨u, hunorm, husum, hueig⟩ := SimpleGraph.exists_unit_eigenvector_algebraicConnectivity G
  have hbil := hG.toDigraph_isSpectralExpander.bilinear_bound_real husum husum
  have hbil_eq :
      (∑ x : V, ∑ y : V, G.toDigraph.adjMatrix ℝ x y * u x * u y) =
        u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hadj : G.toDigraph.adjMatrix ℝ x y = G.adjMatrix ℝ x y := by
      simp [Digraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    rw [hadj]
    ring
  rw [hbil_eq, hunorm, Real.sqrt_one, mul_one, mul_one] at hbil
  have hlap : G.lapMatrix ℝ *ᵥ u = (d : ℝ) • u - G.adjMatrix ℝ *ᵥ u := by
    funext x
    rw [SimpleGraph.lapMatrix_mulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hG.isRegularOfDegree.degree_eq x, Matrix.mulVec, dotProduct]
    have hsum_adj : (∑ y : V, G.adjMatrix ℝ x y * u y) =
        ∑ y ∈ G.neighborFinset x, u y := by
      have hrewrite : ∀ y : V,
          G.adjMatrix ℝ x y * u y = if y ∈ G.neighborFinset x then u y else 0 := by
        intro y
        simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.mem_neighborFinset]
        split_ifs <;> ring
      simp_rw [hrewrite, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext y; simp
    rw [hsum_adj]
  have hdot_lap : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = G.algebraicConnectivity := by
    rw [hueig, dotProduct_smul, smul_eq_mul]
    have hdot1 : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hunorm
    rw [hdot1, mul_one]
  have hdot_sub : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = (d : ℝ) - u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) := by
    rw [hlap, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hdot1 : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hunorm
    rw [hdot1, mul_one]
  have hadj_le : u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) ≤ μ := (le_abs_self _).trans hbil
  linarith

/-- Spectral parameter bound `γ(G) ≤ d n / (2 (d - μ))` for a `(d, μ)`-spectral expander with
`μ < d`. -/
theorem gammaParam_le_of_isSpectralExpander [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {μ : ℝ}
    (hG : G.IsSpectralExpander d μ) (hμd : μ < (d : ℝ)) :
    gammaParam G ≤ ((d : ℝ) * (Fintype.card V : ℝ)) / (2 * ((d : ℝ) - μ)) := by
  classical
  have hgap : 0 < (d : ℝ) - μ := sub_pos.mpr hμd
  have hlam : (d : ℝ) - μ ≤ G.algebraicConnectivity :=
    algebraicConnectivity_ge_of_isSpectralExpander hG
  have hE_eq : 2 * (G.edgeFinset.card : ℝ) = (d : ℝ) * (Fintype.card V : ℝ) := by
    have hnat : 2 * G.edgeFinset.card = Fintype.card V * d := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      simpa using Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) ↦
        hG.isRegularOfDegree.degree_eq v
    have hcast : (2 * G.edgeFinset.card : ℝ) = ((Fintype.card V * d : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul] at hcast
    linarith
  rw [gammaParam_def, div_le_div_iff₀ (hgap.trans_le hlam) (by positivity)]
  calc (G.edgeFinset.card : ℝ) * (2 * ((d : ℝ) - μ))
      = (2 * (G.edgeFinset.card : ℝ)) * ((d : ℝ) - μ) := by ring
    _ = ((d : ℝ) * (Fintype.card V : ℝ)) * ((d : ℝ) - μ) := by rw [hE_eq]
    _ ≤ ((d : ℝ) * (Fintype.card V : ℝ)) * G.algebraicConnectivity :=
        mul_le_mul_of_nonneg_left hlam (by positivity)

/-- Proposition `prop:expander`: for any `(d, μ)`-spectral expander `G` on `n ≥ 2` vertices with
`μ < d`, both `t_cov(1 - ε, G)` and `t_{ε, 1}(G)` are `Θ_ε(n log n)`. -/
theorem expander_mixingTimeL1_and_coverTime_bounds [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {μ : ℝ}
    (hG : G.IsSpectralExpander d μ) (hμd : μ < (d : ℝ))
    (hE : G.edgeFinset.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((Fintype.card V : ℝ) / 2) * Real.log ((1 - ε) * (Fintype.card V : ℝ)) ≤
        coverTime G hE (1 - ε) ∧
      coverTime G hE (1 - ε) ≤ 2 * (mixingTimeL1 G hE ε : ℝ) ∧
      ((Fintype.card V : ℝ) / 4) * Real.log ((1 - ε) * (Fintype.card V : ℝ)) ≤
        (mixingTimeL1 G hE ε : ℝ) ∧
      mixingTimeL1 G hE ε ≤
        ⌈(2 * (d : ℝ) * (Fintype.card V : ℝ) / ((d : ℝ) - μ)) *
          (Real.log (Real.sqrt (Fintype.card V : ℝ)) + Real.log ε⁻¹)⌉₊ := by
  have hgap : 0 < (d : ℝ) - μ := sub_pos.mpr hμd
  have hcov_lb :
      ((Fintype.card V : ℝ) / 2) * Real.log ((1 - ε) * (Fintype.card V : ℝ)) ≤
        coverTime G hE (1 - ε) := by
    have h := coverTime_ge_of_nearly_regular hG.connected hE zero_lt_one
      (fun u v ↦ by
        rw [hG.isRegularOfDegree.degree_eq u, hG.isRegularOfDegree.degree_eq v, one_mul])
      hε0 hε1
    simpa [mul_one] using h
  have hcov_ub : coverTime G hE (1 - ε) ≤ 2 * (mixingTimeL1 G hE ε : ℝ) := by
    linarith [half_coverTime_le_mixingTimeL1 hG.connected hE hε0 hε1]
  have hmix_lb :
      ((Fintype.card V : ℝ) / 4) * Real.log ((1 - ε) * (Fintype.card V : ℝ)) ≤
        (mixingTimeL1 G hE ε : ℝ) := by
    linarith
  have hmix_ub :
      mixingTimeL1 G hE ε ≤
        ⌈(2 * (d : ℝ) * (Fintype.card V : ℝ) / ((d : ℝ) - μ)) *
          (Real.log (Real.sqrt (Fintype.card V : ℝ)) + Real.log ε⁻¹)⌉₊ := by
    have h1 := (mixingTimeL1_bounds hG.connected hE hε0).2
    have hγ := gammaParam_le_of_isSpectralExpander hG hμd
    have hlog_nn : 0 ≤ Real.log (Real.sqrt (Fintype.card V : ℝ)) + Real.log ε⁻¹ := by
      have hsqrt_ge : 1 ≤ Real.sqrt (Fintype.card V : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
      have hinv_ge : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1.le
      exact add_nonneg (Real.log_nonneg hsqrt_ge) (Real.log_nonneg hinv_ge)
    have hcoef :
        4 * gammaParam G * (Real.log (Real.sqrt (Fintype.card V : ℝ)) + Real.log ε⁻¹) ≤
          (2 * (d : ℝ) * (Fintype.card V : ℝ) / ((d : ℝ) - μ)) *
            (Real.log (Real.sqrt (Fintype.card V : ℝ)) + Real.log ε⁻¹) := by
      have h4 :
          4 * gammaParam G ≤ 2 * (d : ℝ) * (Fintype.card V : ℝ) / ((d : ℝ) - μ) := by
        calc 4 * gammaParam G
            ≤ 4 * (((d : ℝ) * (Fintype.card V : ℝ)) / (2 * ((d : ℝ) - μ))) :=
              mul_le_mul_of_nonneg_left hγ (by norm_num)
          _ = 2 * (d : ℝ) * (Fintype.card V : ℝ) / ((d : ℝ) - μ) := by
              field_simp [hgap.ne']; ring
      exact mul_le_mul_of_nonneg_right h4 hlog_nn
    exact h1.trans (Nat.ceil_mono hcoef)
  exact ⟨hcov_lb, hcov_ub, hmix_lb, hmix_ub⟩

end

end Papers.arxiv_2205_04535
