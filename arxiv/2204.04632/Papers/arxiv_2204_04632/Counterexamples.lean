module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari-Pekka Perkkiö, Erick Treviño-Aguilar,
   "Michael selections and Castaing representations with cadlag functions", arXiv:2204.04632,
   https://arxiv.org/abs/2204.04632v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2204_04632.RepairedNecessity

/-!
# Dyadic Counterexamples to Unrestricted Necessity and Non-Vacuity Witness

This module constructs the dyadic partition endpoints $a_n = 1 - 2^{-n}$ and bin indexing on
$[0, 1)$, proves compiling counterexamples in dimensions $d = 2$ and $d = 1$ refuting unrestricted
necessity of `IsNonOscillatingFromLeft` (Proposition 3 and the necessity direction of Theorem 2),
and constructs a non-degenerate dimension-$2$ jump correspondence simultaneously witnessing all
hypotheses and conclusions of the càdlàg representation theorem.

## Main declarations

- `Papers.arxiv_2204_04632.dyadicEndpoint`, `Papers.arxiv_2204_04632.dyadicBin`,
  `Papers.arxiv_2204_04632.dyadicMidpoint`: dyadic partition endpoints $1 - 2^{-n}$, bin index
  finder, and bin midpoints on $[0, 1)$.
- `Papers.arxiv_2204_04632.counterexampleProp3Dim2`,
  `Papers.arxiv_2204_04632.hasCadlagRepresentation_counterexampleProp3Dim2`,
  `Papers.arxiv_2204_04632.not_isNonOscillatingFromLeftBalls_counterexampleProp3Dim2`,
  `Papers.arxiv_2204_04632.not_isNonOscillatingFromLeft_counterexampleProp3Dim2`,
  `Papers.arxiv_2204_04632.counterexampleProp3Dim1`,
  `Papers.arxiv_2204_04632.hasCadlagRepresentation_counterexampleProp3Dim1`,
  `Papers.arxiv_2204_04632.not_isNonOscillatingFromLeft_counterexampleProp3Dim1`: dyadic
  alternating correspondences satisfying all standing hypotheses and admitting càdlàg
  representations while failing `IsNonOscillatingFromLeft` (even on a single open Euclidean ball
  in dimension $d = 2$, and on $(-2, -1) \cup (1, 2)$ in dimension $d = 1$).
- `Papers.arxiv_2204_04632.intendedDomainWitness`,
  `Papers.arxiv_2204_04632.nonempty_interior_intendedDomainWitness`,
  `Papers.arxiv_2204_04632.intendedDomainWitness_joint_properties`: concrete dimension-$2$
  correspondence on $[0, 1]$ with solid closed-ball fibers and a jump discontinuity at $t = 1/2$
  simultaneously witnessing all hypotheses and conclusions of Theorem 2.

## Source correspondence

- Source file: `MichaelSelections_11feb2022.tex`
  (`arXiv:2204.04632v1`)
- Section 2:
  - Necessity direction of Theorem 2:
    `Papers.arxiv_2204_04632.not_isNonOscillatingFromLeft_counterexampleProp3Dim2`,
    `Papers.arxiv_2204_04632.not_isNonOscillatingFromLeft_counterexampleProp3Dim1`.
- Section 3:
  - Proposition 3:
    `Papers.arxiv_2204_04632.counterexampleProp3Dim2`,
    `Papers.arxiv_2204_04632.hasCadlagRepresentation_counterexampleProp3Dim2`,
    `Papers.arxiv_2204_04632.not_isNonOscillatingFromLeftBalls_counterexampleProp3Dim2`,
    `Papers.arxiv_2204_04632.not_isNonOscillatingFromLeft_counterexampleProp3Dim2`,
    `Papers.arxiv_2204_04632.counterexampleProp3Dim1`,
    `Papers.arxiv_2204_04632.hasCadlagRepresentation_counterexampleProp3Dim1`,
    `Papers.arxiv_2204_04632.not_isNonOscillatingFromLeft_counterexampleProp3Dim1`.

## Formalization Notes

- Statement discrepancy in Proposition 3 and the necessity direction
  of Theorem 2:
  - In dimension $d \ge 2$, `Papers.arxiv_2204_04632.counterexampleProp3Dim2` satisfies all
    standing hypotheses (full domain, closed convex fibers, $\tau_r$-inner-semicontinuity, full
    domain of $\vec{\Gamma}$, and càdlàg representation) yet fails `IsNonOscillatingFromLeft`
    even when $O$ is the convex bounded open unit ball $\mathbb{B}$.
  - In dimension $d = 1$, `Papers.arxiv_2204_04632.counterexampleProp3Dim1` satisfies the same
    standing hypotheses and admits a càdlàg representation yet fails `IsNonOscillatingFromLeft` for
    the disconnected bounded open set $(-2, -1) \cup (1, 2)$.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace

namespace Papers.arxiv_2204_04632

/-! ### Private helpers -/

section PrivateHelpers

private lemma euclideanDim1Equiv_apply_ofLp_zero (v : EuclideanSpace ℝ (Fin 1)) :
    euclideanDim1Equiv (v 0) = v := by
  rw [← euclideanDim1Equiv_symm_apply, euclideanDim1Equiv.apply_symm_apply]

private lemma mem_image_euclideanDim1Equiv {S : Set ℝ} {v : EuclideanSpace ℝ (Fin 1)} :
    v ∈ euclideanDim1Equiv '' S ↔ v 0 ∈ S := by
  refine ⟨?_, fun hv ↦ ⟨v 0, hv, euclideanDim1Equiv_apply_ofLp_zero v⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact hx

private lemma exists_mem_Ioo_left {T : ℝ} {t : Set.Icc (0 : ℝ) T} (ht : 0 < t.1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ : Set.Icc (0 : ℝ) T, t.1 - δ < s₀.1 ∧ s₀.1 < t.1 := by
  let η : ℝ := min (δ / 2) (t.1 / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le_t : η ≤ t.1 / 2 := min_le_right _ _
  have hη_le_δ : η ≤ δ / 2 := min_le_left _ _
  exact ⟨⟨t.1 - η, by linarith, by linarith [t.2.2]⟩, by dsimp; linarith, by dsimp; linarith⟩

private lemma mem_leftLimitSetMap_of_forall_pos {d : ℕ} {T : ℝ}
    {Φ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    {t : Set.Icc (0 : ℝ) T} (ht : 0 < t.1) {v : EuclideanSpace ℝ (Fin d)}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) T,
      t.1 - δ < s.1 → s.1 < t.1 → ∃ z ∈ Φ s, dist z v < ε) :
    v ∈ leftLimitSetMap Φ t := by
  rw [mem_leftLimitSetMap_iff_of_pos ht]
  intro s hs_mono hs_lim
  rw [TopologicalSpace.mem_seqSetLiminf_iff]
  intro V hV
  rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hball⟩
  rcases h ε hε with ⟨δ, hδ, hδ_spec⟩
  have hev : ∀ᶠ n in atTop, t.1 - δ < (s n).1 := by
    have hval : Tendsto (fun n ↦ (s n).1) atTop (𝓝 t.1) :=
      (continuous_subtype_val.tendsto t).comp hs_lim
    exact hval.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hev] with n hn
  rcases hδ_spec (s n) hn (Subtype.coe_lt_coe.mpr (strictMono_lt_of_tendsto hs_mono hs_lim n))
    with ⟨z, hzΦ, hzdist⟩
  exact ⟨z, hball hzdist, hzΦ⟩

private lemma ite_of_true {α : Sort*} {P : Prop} {inst : Decidable P} (h : P) {a b : α} :
    @ite α P inst a b = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private lemma ite_of_false {α : Sort*} {P : Prop} {inst : Decidable P} (h : ¬ P) {a b : α} :
    @ite α P inst a b = b := by
  cases inst with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private lemma dite_of_true {α : Sort*} {P : Prop} {inst : Decidable P} (h : P)
    {a : P → α} {b : ¬ P → α} : @dite α P inst a b = a h := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private lemma dite_of_false {α : Sort*} {P : Prop} {inst : Decidable P} (h : ¬ P)
    {a : P → α} {b : ¬ P → α} : @dite α P inst a b = b h := by
  cases inst with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

end PrivateHelpers

/-! ### Dyadic partition of $[0, 1)$ and counterexamples to unrestricted necessity -/

section Counterexamples

/-- Dyadic partition endpoints $a_n = 1 - 2^{-n}$ on $[0, 1)$, strictly increasing from $0$ to
$1$. -/
noncomputable def dyadicEndpoint (n : ℕ) : ℝ :=
  1 - (1 / 2 : ℝ) ^ n

lemma dyadicEndpoint_def (n : ℕ) : dyadicEndpoint n = 1 - (1 / 2 : ℝ) ^ n := rfl

@[simp]
lemma dyadicEndpoint_zero : dyadicEndpoint 0 = 0 := by
  norm_num [dyadicEndpoint]

lemma dyadicEndpoint_nonneg (n : ℕ) : 0 ≤ dyadicEndpoint n := by
  rw [dyadicEndpoint_def]
  have hle : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

lemma dyadicEndpoint_lt_one (n : ℕ) : dyadicEndpoint n < 1 := by
  rw [dyadicEndpoint_def]
  have hpos : (0 : ℝ) < (1 / 2) ^ n := pow_pos (by norm_num) n
  linarith

lemma strictMono_dyadicEndpoint : StrictMono dyadicEndpoint := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [dyadicEndpoint_def, dyadicEndpoint_def, pow_succ]
  have hpos : (0 : ℝ) < (1 / 2) ^ n := pow_pos (by norm_num) n
  linarith

lemma tendsto_dyadicEndpoint : Tendsto dyadicEndpoint atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 / 2 : ℝ) ^ n) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h0
  norm_num at hsub
  exact hsub

lemma exists_lt_dyadicEndpoint_succ {t : ℝ} (ht : t < 1) :
    ∃ k : ℕ, t < dyadicEndpoint (k + 1) :=
  (((tendsto_dyadicEndpoint.comp (tendsto_add_atTop_nat 1)).eventually (Ioi_mem_nhds ht))).exists

/-- Unique dyadic bin index $n \in \mathbb{N}$ such that $a_n \le t < a_{n + 1}$ for
$t \in [0, 1)$ (defined for any $t < 1$ as the least $n$ with $t < a_{n + 1}$). -/
noncomputable def dyadicBin (t : ℝ) (ht : t < 1) : ℕ :=
  @Nat.find (fun k ↦ t < dyadicEndpoint (k + 1)) (Classical.decPred _)
    (exists_lt_dyadicEndpoint_succ ht)

lemma dyadicBin_def (t : ℝ) (ht : t < 1) :
    dyadicBin t ht =
      @Nat.find (fun k ↦ t < dyadicEndpoint (k + 1)) (Classical.decPred _)
        (exists_lt_dyadicEndpoint_succ ht) := rfl

lemma lt_dyadicEndpoint_dyadicBin_succ {t : ℝ} (ht : t < 1) :
    t < dyadicEndpoint (dyadicBin t ht + 1) :=
  @Nat.find_spec (fun k ↦ t < dyadicEndpoint (k + 1)) (Classical.decPred _)
    (exists_lt_dyadicEndpoint_succ ht)

lemma dyadicEndpoint_dyadicBin_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) :
    dyadicEndpoint (dyadicBin t ht) ≤ t := by
  rcases eq_or_ne (dyadicBin t ht) 0 with h0 | hne
  · rw [h0, dyadicEndpoint_zero]
    exact ht0
  · obtain ⟨m, hm⟩ : ∃ m, dyadicBin t ht = m + 1 := Nat.exists_eq_succ_of_ne_zero hne
    have hlt_m : m < @Nat.find (fun k ↦ t < dyadicEndpoint (k + 1)) (Classical.decPred _)
        (exists_lt_dyadicEndpoint_succ ht) := by
      rw [← dyadicBin_def t ht, hm]
      omega
    have hmin : ¬ t < dyadicEndpoint (m + 1) :=
      @Nat.find_min (fun k ↦ t < dyadicEndpoint (k + 1)) (Classical.decPred _)
        (exists_lt_dyadicEndpoint_succ ht) m hlt_m
    rw [hm]
    exact not_lt.mp hmin

lemma dyadicBin_eq_iff {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) (n : ℕ) :
    dyadicBin t ht = n ↔ dyadicEndpoint n ≤ t ∧ t < dyadicEndpoint (n + 1) := by
  refine ⟨fun h ↦ h ▸ ⟨dyadicEndpoint_dyadicBin_le ht0 ht, lt_dyadicEndpoint_dyadicBin_succ ht⟩,
    fun ⟨hle, hlt⟩ ↦ ?_⟩
  have hm_le : dyadicEndpoint (dyadicBin t ht) ≤ t := dyadicEndpoint_dyadicBin_le ht0 ht
  have hm_lt : t < dyadicEndpoint (dyadicBin t ht + 1) := lt_dyadicEndpoint_dyadicBin_succ ht
  have h1 : dyadicBin t ht < n + 1 :=
    strictMono_dyadicEndpoint.lt_iff_lt.mp (lt_of_le_of_lt hm_le hlt)
  have h2 : n < dyadicBin t ht + 1 :=
    strictMono_dyadicEndpoint.lt_iff_lt.mp (lt_of_le_of_lt hle hm_lt)
  omega

/-- Midpoint of the $n$-th dyadic interval $[a_n, a_{n+1})$ inside `Set.Icc (0 : ℝ) 1`. -/
noncomputable def dyadicMidpoint (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨(dyadicEndpoint n + dyadicEndpoint (n + 1)) / 2, by
    have h0 : 0 ≤ dyadicEndpoint n := dyadicEndpoint_nonneg n
    have h1 : 0 ≤ dyadicEndpoint (n + 1) := dyadicEndpoint_nonneg (n + 1)
    have h2 : dyadicEndpoint n < 1 := dyadicEndpoint_lt_one n
    have h3 : dyadicEndpoint (n + 1) < 1 := dyadicEndpoint_lt_one (n + 1)
    exact ⟨by linarith, by linarith⟩⟩

lemma dyadicMidpoint_def (n : ℕ) :
    dyadicMidpoint n =
      ⟨(dyadicEndpoint n + dyadicEndpoint (n + 1)) / 2,
        (dyadicMidpoint n).2⟩ := rfl

lemma dyadicMidpoint_lt_one (n : ℕ) : (dyadicMidpoint n).1 < 1 := by
  change (dyadicEndpoint n + dyadicEndpoint (n + 1)) / 2 < 1
  linarith [dyadicEndpoint_lt_one n, dyadicEndpoint_lt_one (n + 1)]

@[simp]
lemma dyadicBin_dyadicMidpoint (n : ℕ) :
    dyadicBin (dyadicMidpoint n).1 (dyadicMidpoint_lt_one n) = n := by
  rw [dyadicBin_eq_iff (dyadicMidpoint n).2.1 (dyadicMidpoint_lt_one n)]
  have hlt : dyadicEndpoint n < dyadicEndpoint (n + 1) :=
    strictMono_dyadicEndpoint (Nat.lt_succ_self n)
  change dyadicEndpoint n ≤ (dyadicEndpoint n + dyadicEndpoint (n + 1)) / 2 ∧
    (dyadicEndpoint n + dyadicEndpoint (n + 1)) / 2 < dyadicEndpoint (n + 1)
  exact ⟨by linarith, by linarith⟩

lemma strictMono_dyadicMidpoint : StrictMono dyadicMidpoint := by
  intro m n hmn
  rw [← Subtype.coe_lt_coe]
  have h1 : dyadicEndpoint m < dyadicEndpoint (m + 1) :=
    strictMono_dyadicEndpoint (Nat.lt_succ_self m)
  have h2 : dyadicEndpoint (m + 1) ≤ dyadicEndpoint n :=
    strictMono_dyadicEndpoint.monotone (Nat.succ_le_of_lt hmn)
  have h3 : dyadicEndpoint n < dyadicEndpoint (n + 1) :=
    strictMono_dyadicEndpoint (Nat.lt_succ_self n)
  change (dyadicEndpoint m + dyadicEndpoint (m + 1)) / 2 <
    (dyadicEndpoint n + dyadicEndpoint (n + 1)) / 2
  linarith

lemma tendsto_dyadicMidpoint :
    Tendsto dyadicMidpoint atTop (𝓝 ⟨1, zero_le_one, le_rfl⟩) := by
  rw [tendsto_subtype_rng]
  have h1 : Tendsto dyadicEndpoint atTop (𝓝 1) := tendsto_dyadicEndpoint
  have h2 : Tendsto (fun n ↦ dyadicEndpoint (n + 1)) atTop (𝓝 1) :=
    tendsto_dyadicEndpoint.comp (tendsto_add_atTop_nat 1)
  have havg : Tendsto (fun n ↦ (dyadicEndpoint n + dyadicEndpoint (n + 1)) / 2)
      atTop (𝓝 ((1 + 1) / 2)) := (h1.add h2).div_const 2
  norm_num at havg
  exact havg

private lemma strictMono_tendsto_dyadicMidpoint_even :
    StrictMono (fun k ↦ dyadicMidpoint (2 * k)) ∧
      Tendsto (fun k ↦ dyadicMidpoint (2 * k)) atTop (𝓝 ⟨1, zero_le_one, le_rfl⟩) := by
  refine ⟨strictMono_dyadicMidpoint.comp fun a b hab ↦ by omega,
    tendsto_dyadicMidpoint.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)⟩

private lemma strictMono_tendsto_dyadicMidpoint_odd :
    StrictMono (fun k ↦ dyadicMidpoint (2 * k + 1)) ∧
      Tendsto (fun k ↦ dyadicMidpoint (2 * k + 1)) atTop (𝓝 ⟨1, zero_le_one, le_rfl⟩) := by
  refine ⟨strictMono_dyadicMidpoint.comp fun a b hab ↦ by omega,
    tendsto_dyadicMidpoint.comp
      ((tendsto_add_atTop_nat 1).comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩))⟩

private lemma hasCadlagRepresentation_of_dyadicAlternating {d : ℕ}
    {Γ : Set.Icc (0 : ℝ) 1 → Set (EuclideanSpace ℝ (Fin d))}
    {S₀ S₁ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d)}
    (hΓ : ∀ t : Set.Icc (0 : ℝ) 1,
      Γ t = if ht : t.1 < 1 then (if Even (dyadicBin t.1 ht) then S₀ else S₁) else {p})
    (hp₀ : p ∈ S₀) (hp₁ : p ∈ S₁) (hcl₀ : IsClosed S₀) (hcl₁ : IsClosed S₁) :
    HasCadlagRepresentation Γ := by
  rw [hasCadlagRepresentation_iff]
  intro t
  have hclosed : IsClosed (Γ t) := by
    rw [hΓ t]
    split_ifs
    · exact hcl₀
    · exact hcl₁
    · exact isClosed_singleton
  have hp_mem : ∀ s : Set.Icc (0 : ℝ) 1, p ∈ Γ s := by
    intro s
    rw [hΓ s]
    split_ifs
    · exact hp₀
    · exact hp₁
    · exact Set.mem_singleton p
  refine Set.Subset.antisymm (fun v hv ↦ subset_closure ?_) (hclosed.closure_subset_iff.mpr ?_)
  · by_cases ht : t.1 < 1
    · let n : ℕ := dyadicBin t.1 ht
      let y : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) := fun s ↦
        if dyadicEndpoint n ≤ s.1 ∧ s.1 < dyadicEndpoint (n + 1) then v else p
      refine ⟨y, ⟨isCadlag_ite_Ico _ _ v p, fun s ↦ ?_⟩, ?_⟩
      · dsimp only [y]
        split_ifs with hs
        · have hs_lt : s.1 < 1 := lt_trans hs.2 (dyadicEndpoint_lt_one (n + 1))
          have hbin : dyadicBin s.1 hs_lt = n :=
            (dyadicBin_eq_iff s.2.1 hs_lt n).mpr hs
          have hΓeq : Γ s = Γ t := by
            rw [hΓ s, hΓ t, dite_of_true hs_lt, dite_of_true ht, hbin]
          exact hΓeq ▸ hv
        · exact hp_mem s
      · dsimp only [y]
        have ht_in : dyadicEndpoint n ≤ t.1 ∧ t.1 < dyadicEndpoint (n + 1) :=
          ⟨dyadicEndpoint_dyadicBin_le t.2.1 ht, lt_dyadicEndpoint_dyadicBin_succ ht⟩
        exact ite_of_true ht_in
    · rw [hΓ t, dite_of_false ht, Set.mem_singleton_iff] at hv
      exact ⟨fun _ ↦ p, ⟨by simp, hp_mem⟩, hv.symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hy.2 t

private lemma norm_sq_toLp2 (x y : ℝ) :
    ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i ↦ if i = 0 then x else y)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Anchor vertex $(0, 2) \in \mathbb{R}^2$ of `counterexampleProp3Dim2`. -/
noncomputable def pTop : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ if i = 0 then 0 else 2

lemma pTop_def : pTop = (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i ↦ if i = 0 then 0 else 2) := rfl

/-- Even-bin lower vertex $(1/2, 0) \in \mathbb{R}^2$ of `counterexampleProp3Dim2`. -/
noncomputable def pEven : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ if i = 0 then 1 / 2 else 0

lemma pEven_def :
    pEven = (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i ↦ if i = 0 then 1 / 2 else 0) := rfl

/-- Odd-bin lower vertex $(-1/2, 0) \in \mathbb{R}^2$ of `counterexampleProp3Dim2`. -/
noncomputable def pOdd : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ if i = 0 then -1 / 2 else 0

lemma pOdd_def :
    pOdd = (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i ↦ if i = 0 then -1 / 2 else 0) := rfl

/-- Dimension-$2$ dyadic segment correspondence on $[0, 1]$ alternating between the closed segment
$[(0, 2), (1/2, 0)]$ on even dyadic bins and $[(0, 2), (-1/2, 0)]$ on odd dyadic bins, with fiber
$\{(0, 2)\}$ at $t = 1$. -/
noncomputable def counterexampleProp3Dim2 (t : Set.Icc (0 : ℝ) 1) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  if ht : t.1 < 1 then
    segment ℝ pTop (if Even (dyadicBin t.1 ht) then pEven else pOdd)
  else
    {pTop}

lemma counterexampleProp3Dim2_def (t : Set.Icc (0 : ℝ) 1) :
    counterexampleProp3Dim2 t =
      if ht : t.1 < 1 then
        segment ℝ pTop (if Even (dyadicBin t.1 ht) then pEven else pOdd)
      else
        {pTop} := rfl

/-- `counterexampleProp3Dim2` has full domain on $[0, 1]$. -/
theorem hasFullDomain_counterexampleProp3Dim2 : HasFullDomain counterexampleProp3Dim2 := by
  rw [hasFullDomain_iff]
  intro t
  rw [counterexampleProp3Dim2_def]
  by_cases ht : t.1 < 1
  · rw [dite_of_true ht]
    exact ⟨pTop, left_mem_segment ℝ _ _⟩
  · rw [dite_of_false ht]
    exact Set.singleton_nonempty pTop

/-- Every fiber of `counterexampleProp3Dim2` is convex. -/
theorem convex_counterexampleProp3Dim2 (t : Set.Icc (0 : ℝ) 1) :
    Convex ℝ (counterexampleProp3Dim2 t) := by
  rw [counterexampleProp3Dim2_def]
  by_cases ht : t.1 < 1
  · rw [dite_of_true ht]
    exact convex_segment _ _
  · rw [dite_of_false ht]
    exact convex_singleton pTop

/-- Every fiber of `counterexampleProp3Dim2` is closed. -/
theorem isClosed_counterexampleProp3Dim2 (t : Set.Icc (0 : ℝ) 1) :
    IsClosed (counterexampleProp3Dim2 t) := by
  rw [counterexampleProp3Dim2_def]
  by_cases ht : t.1 < 1
  · rw [dite_of_true ht, segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  · rw [dite_of_false ht]
    exact isClosed_singleton

/-- `counterexampleProp3Dim2` admits a càdlàg representation on $[0, 1]$. -/
theorem hasCadlagRepresentation_counterexampleProp3Dim2 :
    HasCadlagRepresentation counterexampleProp3Dim2 := by
  have hclEven : IsClosed (segment ℝ pTop pEven) := by
    rw [segment_eq_image]; exact (isCompact_Icc.image (by fun_prop)).isClosed
  have hclOdd : IsClosed (segment ℝ pTop pOdd) := by
    rw [segment_eq_image]; exact (isCompact_Icc.image (by fun_prop)).isClosed
  refine hasCadlagRepresentation_of_dyadicAlternating (S₀ := segment ℝ pTop pEven)
    (S₁ := segment ℝ pTop pOdd) (p := pTop) (fun t ↦ ?_)
    (left_mem_segment ℝ pTop pEven) (left_mem_segment ℝ pTop pOdd) hclEven hclOdd
  rw [counterexampleProp3Dim2_def]
  by_cases ht : t.1 < 1
  · rw [dite_of_true ht, dite_of_true ht]
    exact apply_ite (segment ℝ pTop) _ _ _
  · rw [dite_of_false ht, dite_of_false ht]

/-- `counterexampleProp3Dim2` is $\tau_r$-inner-semicontinuous on $[0, 1]$. -/
theorem isTauRIsc_counterexampleProp3Dim2 : IsTauRIsc counterexampleProp3Dim2 :=
  isTauRIsc_of_hasCadlagRepresentation hasCadlagRepresentation_counterexampleProp3Dim2

/-- The left-limit mapping $\vec{\Gamma}$ of `counterexampleProp3Dim2` has full domain on
$[0, 1]$. -/
theorem hasFullDomain_leftLimitSetMap_counterexampleProp3Dim2 :
    HasFullDomain (leftLimitSetMap counterexampleProp3Dim2) :=
  hasFullDomain_leftLimitSetMap_of_hasCadlagRepresentation
    hasCadlagRepresentation_counterexampleProp3Dim2 hasFullDomain_counterexampleProp3Dim2

/-- `counterexampleProp3Dim2` fails `IsNonOscillatingFromLeftBalls`, witnessed at $t = 1$ by the
open unit ball $\mathbb{B}(0, 1) \subseteq \mathbb{R}^2$. -/
theorem not_isNonOscillatingFromLeftBalls_counterexampleProp3Dim2 :
    ¬ IsNonOscillatingFromLeftBalls counterexampleProp3Dim2 := by
  rw [isNonOscillatingFromLeftBalls_def]
  intro hballs
  let topPt : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hpre : ∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) 1, topPt.1 - δ < s.1 → s.1 < topPt.1 →
      s ∈ SetValuedMap.preimage counterexampleProp3Dim2 (Metric.ball 0 1) := by
    refine ⟨1, zero_lt_one, fun s _ hs_lt ↦ ?_⟩
    have hs1 : s.1 < 1 := hs_lt
    rw [SetValuedMap.mem_preimage_iff, counterexampleProp3Dim2_def, dite_of_true hs1]
    split_ifs
    · refine ⟨pEven, right_mem_segment ℝ pTop pEven, ?_⟩
      rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, pEven_def,
        norm_sq_toLp2]
      norm_num
    · refine ⟨pOdd, right_mem_segment ℝ pTop pOdd, ?_⟩
      rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, pOdd_def,
        norm_sq_toLp2]
      norm_num
  rcases hballs topPt zero_lt_one 0 1 zero_lt_one hpre with ⟨v, hv⟩
  rcases strictMono_tendsto_dyadicMidpoint_even with ⟨hsEven_mono, hsEven_lim⟩
  rcases strictMono_tendsto_dyadicMidpoint_odd with ⟨hsOdd_mono, hsOdd_lim⟩
  have hvEven := (mem_leftLimitSetMap_iff_of_pos (t := topPt) zero_lt_one).mp hv
    _ hsEven_mono hsEven_lim
  have hvOdd := (mem_leftLimitSetMap_iff_of_pos (t := topPt) zero_lt_one).mp hv
    _ hsOdd_mono hsOdd_lim
  rcases TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hvEven with ⟨u, hu_lim, hu_mem⟩
  rcases TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hvOdd with ⟨w, hw_lim, hw_mem⟩
  have hv_ge : 1 / 4 ≤ v 0 := by
    have hu0_lim : Tendsto (fun k ↦ (u k) 0) atTop (𝓝 (v 0)) :=
      ((PiLp.continuous_apply 2 _ 0).tendsto v).comp hu_lim
    refine ge_of_tendsto hu0_lim (hu_mem.mono fun k ⟨hseg, hball⟩ ↦ ?_)
    have hk_lt : (dyadicMidpoint (2 * k)).1 < 1 := dyadicMidpoint_lt_one (2 * k)
    have hk_even : Even (dyadicBin (dyadicMidpoint (2 * k)).1 hk_lt) := by
      rw [dyadicBin_dyadicMidpoint]; exact ⟨k, by ring⟩
    rw [counterexampleProp3Dim2_def, dite_of_true hk_lt, ite_of_true hk_even] at hseg
    rcases hseg with ⟨a, b, ha, hb, hab, huk⟩
    rw [← huk] at hball ⊢
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hball
    have hc0 : (a • pTop + b • pEven) 0 = b / 2 := by
      change a * 0 + b * (1 / 2) = b / 2; ring
    have hc1 : (a • pTop + b • pEven) 1 = 2 * a := by
      change a * 2 + b * 0 = 2 * a; ring
    simp only [Real.norm_eq_abs, sq_abs, hc0, hc1] at hball
    rw [hc0]
    nlinarith [sq_nonneg (b / 2)]
  have hv_le : v 0 ≤ -1 / 4 := by
    have hw0_lim : Tendsto (fun k ↦ (w k) 0) atTop (𝓝 (v 0)) :=
      ((PiLp.continuous_apply 2 _ 0).tendsto v).comp hw_lim
    refine le_of_tendsto hw0_lim (hw_mem.mono fun k ⟨hseg, hball⟩ ↦ ?_)
    have hk_lt : (dyadicMidpoint (2 * k + 1)).1 < 1 := dyadicMidpoint_lt_one (2 * k + 1)
    have hk_not_even : ¬ Even (dyadicBin (dyadicMidpoint (2 * k + 1)).1 hk_lt) := by
      rw [dyadicBin_dyadicMidpoint]; rintro ⟨m, hm⟩; omega
    rw [counterexampleProp3Dim2_def, dite_of_true hk_lt, ite_of_false hk_not_even] at hseg
    rcases hseg with ⟨a, b, ha, hb, hab, hwk⟩
    rw [← hwk] at hball ⊢
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hball
    have hc0 : (a • pTop + b • pOdd) 0 = -b / 2 := by
      change a * 0 + b * (-1 / 2) = -b / 2; ring
    have hc1 : (a • pTop + b • pOdd) 1 = 2 * a := by
      change a * 2 + b * 0 = 2 * a; ring
    simp only [Real.norm_eq_abs, sq_abs, hc0, hc1] at hball
    rw [hc0]
    nlinarith [sq_nonneg (-b / 2)]
  linarith

/-- `counterexampleProp3Dim2` fails `IsNonOscillatingFromLeftOnConvex`. -/
theorem not_isNonOscillatingFromLeftOnConvex_counterexampleProp3Dim2 :
    ¬ IsNonOscillatingFromLeftOnConvex counterexampleProp3Dim2 :=
  fun h ↦ not_isNonOscillatingFromLeftBalls_counterexampleProp3Dim2 h.balls

/-- `counterexampleProp3Dim2` fails `IsNonOscillatingFromLeft`, refuting unrestricted necessity in
dimension $d = 2$ even on convex bounded open balls. -/
theorem not_isNonOscillatingFromLeft_counterexampleProp3Dim2 :
    ¬ IsNonOscillatingFromLeft counterexampleProp3Dim2 :=
  fun h ↦ not_isNonOscillatingFromLeftBalls_counterexampleProp3Dim2 h.balls

/-- Dimension-$1$ dyadic interval correspondence on $[0, 1]$ alternating between $[0, 3/2]$ on even
dyadic bins and $[-3/2, 0]$ on odd dyadic bins, with fiber $\{0\}$ at $t = 1$. -/
noncomputable def counterexampleProp3Dim1 (t : Set.Icc (0 : ℝ) 1) :
    Set (EuclideanSpace ℝ (Fin 1)) :=
  if ht : t.1 < 1 then
    if Even (dyadicBin t.1 ht) then euclideanDim1Equiv '' Set.Icc 0 (3 / 2)
    else euclideanDim1Equiv '' Set.Icc (-3 / 2) 0
  else
    {euclideanDim1Equiv 0}

lemma counterexampleProp3Dim1_def (t : Set.Icc (0 : ℝ) 1) :
    counterexampleProp3Dim1 t =
      if ht : t.1 < 1 then
        if Even (dyadicBin t.1 ht) then euclideanDim1Equiv '' Set.Icc 0 (3 / 2)
        else euclideanDim1Equiv '' Set.Icc (-3 / 2) 0
      else
        {euclideanDim1Equiv 0} := rfl

/-- `counterexampleProp3Dim1` has full domain on $[0, 1]$. -/
theorem hasFullDomain_counterexampleProp3Dim1 : HasFullDomain counterexampleProp3Dim1 := by
  rw [hasFullDomain_iff]
  intro t
  rw [counterexampleProp3Dim1_def]
  split_ifs
  · exact ⟨euclideanDim1Equiv 0, 0, ⟨le_rfl, by norm_num⟩, rfl⟩
  · exact ⟨euclideanDim1Equiv 0, 0, ⟨by norm_num, le_rfl⟩, rfl⟩
  · exact Set.singleton_nonempty _

/-- Every fiber of `counterexampleProp3Dim1` is convex. -/
theorem convex_counterexampleProp3Dim1 (t : Set.Icc (0 : ℝ) 1) :
    Convex ℝ (counterexampleProp3Dim1 t) := by
  rw [counterexampleProp3Dim1_def]
  split_ifs
  · exact (convex_Icc _ _).linear_image euclideanDim1Equiv.toLinearMap
  · exact (convex_Icc _ _).linear_image euclideanDim1Equiv.toLinearMap
  · exact convex_singleton _

/-- Every fiber of `counterexampleProp3Dim1` is closed. -/
theorem isClosed_counterexampleProp3Dim1 (t : Set.Icc (0 : ℝ) 1) :
    IsClosed (counterexampleProp3Dim1 t) := by
  rw [counterexampleProp3Dim1_def]
  split_ifs
  · exact (isCompact_Icc.image euclideanDim1Equiv.continuous).isClosed
  · exact (isCompact_Icc.image euclideanDim1Equiv.continuous).isClosed
  · exact isClosed_singleton

/-- `counterexampleProp3Dim1` admits a càdlàg representation on $[0, 1]$. -/
theorem hasCadlagRepresentation_counterexampleProp3Dim1 :
    HasCadlagRepresentation counterexampleProp3Dim1 :=
  hasCadlagRepresentation_of_dyadicAlternating counterexampleProp3Dim1_def
    ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
    ⟨0, ⟨by norm_num, le_rfl⟩, rfl⟩
    ((isCompact_Icc.image euclideanDim1Equiv.continuous).isClosed)
    ((isCompact_Icc.image euclideanDim1Equiv.continuous).isClosed)

/-- `counterexampleProp3Dim1` is $\tau_r$-inner-semicontinuous on $[0, 1]$. -/
theorem isTauRIsc_counterexampleProp3Dim1 : IsTauRIsc counterexampleProp3Dim1 :=
  isTauRIsc_of_hasCadlagRepresentation hasCadlagRepresentation_counterexampleProp3Dim1

/-- The left-limit mapping $\vec{\Gamma}$ of `counterexampleProp3Dim1` has full domain on
$[0, 1]$. -/
theorem hasFullDomain_leftLimitSetMap_counterexampleProp3Dim1 :
    HasFullDomain (leftLimitSetMap counterexampleProp3Dim1) :=
  hasFullDomain_leftLimitSetMap_of_hasCadlagRepresentation
    hasCadlagRepresentation_counterexampleProp3Dim1 hasFullDomain_counterexampleProp3Dim1

/-- `counterexampleProp3Dim1` fails `IsNonOscillatingFromLeft` at $t = 1$ for the disconnected
bounded open set $(-2, -1) \cup (1, 2) \subseteq \mathbb{R}$. -/
theorem not_isNonOscillatingFromLeft_counterexampleProp3Dim1 :
    ¬ IsNonOscillatingFromLeft counterexampleProp3Dim1 := by
  rw [isNonOscillatingFromLeft_def]
  intro hass
  let topPt : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let O : Set (EuclideanSpace ℝ (Fin 1)) :=
    euclideanDim1Equiv '' (Set.Ioo (-2) (-1) ∪ Set.Ioo 1 2)
  have hO_open : IsOpen O :=
    euclideanDim1Equiv.toHomeomorph.isOpen_image.mpr (isOpen_Ioo.union isOpen_Ioo)
  have hO_bdd : Bornology.IsBounded O := by
    refine (isCompact_Icc (a := (-2 : ℝ)) (b := 2).image euclideanDim1Equiv.continuous).isBounded
      |>.subset (Set.image_mono ?_)
    rintro x (hx | hx)
    · exact ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩
    · exact ⟨(by norm_num : (-2 : ℝ) ≤ 1).trans hx.1.le, hx.2.le⟩
  have hpre : ∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) 1, topPt.1 - δ < s.1 → s.1 < topPt.1 →
      s ∈ SetValuedMap.preimage counterexampleProp3Dim1 O := by
    refine ⟨1, zero_lt_one, fun s _ hs_lt ↦ ?_⟩
    have hs1 : s.1 < 1 := hs_lt
    rw [SetValuedMap.mem_preimage_iff, counterexampleProp3Dim1_def, dite_of_true hs1]
    split_ifs
    · refine ⟨euclideanDim1Equiv (5 / 4), ?_, ?_⟩
      · rw [mem_image_euclideanDim1Equiv]; norm_num
      · rw [mem_image_euclideanDim1Equiv]; right; norm_num
    · refine ⟨euclideanDim1Equiv (-5 / 4), ?_, ?_⟩
      · rw [mem_image_euclideanDim1Equiv]; norm_num
      · rw [mem_image_euclideanDim1Equiv]; left; norm_num
  rcases hass topPt zero_lt_one O hO_open hO_bdd hpre with ⟨v, hv⟩
  rcases strictMono_tendsto_dyadicMidpoint_even with ⟨hsEven_mono, hsEven_lim⟩
  rcases strictMono_tendsto_dyadicMidpoint_odd with ⟨hsOdd_mono, hsOdd_lim⟩
  have hvEven := (mem_leftLimitSetMap_iff_of_pos (t := topPt) zero_lt_one).mp hv
    _ hsEven_mono hsEven_lim
  have hvOdd := (mem_leftLimitSetMap_iff_of_pos (t := topPt) zero_lt_one).mp hv
    _ hsOdd_mono hsOdd_lim
  rcases TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hvEven with ⟨u, hu_lim, hu_mem⟩
  rcases TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hvOdd with ⟨w, hw_lim, hw_mem⟩
  have hv_ge : 1 ≤ v 0 := by
    have hu0_lim : Tendsto (fun k ↦ (u k) 0) atTop (𝓝 (v 0)) :=
      ((PiLp.continuous_apply 2 _ 0).tendsto v).comp hu_lim
    refine ge_of_tendsto hu0_lim (hu_mem.mono fun k ⟨hI, hO_mem⟩ ↦ ?_)
    have hk_lt : (dyadicMidpoint (2 * k)).1 < 1 := dyadicMidpoint_lt_one (2 * k)
    have hk_even : Even (dyadicBin (dyadicMidpoint (2 * k)).1 hk_lt) := by
      rw [dyadicBin_dyadicMidpoint]; exact ⟨k, by ring⟩
    rw [counterexampleProp3Dim1_def, dite_of_true hk_lt, ite_of_true hk_even,
      mem_image_euclideanDim1Equiv] at hI
    rw [mem_image_euclideanDim1Equiv] at hO_mem
    rcases hO_mem with hleft | hright
    · linarith [hI.1, hleft.2]
    · exact hright.1.le
  have hv_le : v 0 ≤ -1 := by
    have hw0_lim : Tendsto (fun k ↦ (w k) 0) atTop (𝓝 (v 0)) :=
      ((PiLp.continuous_apply 2 _ 0).tendsto v).comp hw_lim
    refine le_of_tendsto hw0_lim (hw_mem.mono fun k ⟨hI, hO_mem⟩ ↦ ?_)
    have hk_lt : (dyadicMidpoint (2 * k + 1)).1 < 1 := dyadicMidpoint_lt_one (2 * k + 1)
    have hk_not_even : ¬ Even (dyadicBin (dyadicMidpoint (2 * k + 1)).1 hk_lt) := by
      rw [dyadicBin_dyadicMidpoint]; rintro ⟨m, hm⟩; omega
    rw [counterexampleProp3Dim1_def, dite_of_true hk_lt, ite_of_false hk_not_even,
      mem_image_euclideanDim1Equiv] at hI
    rw [mem_image_euclideanDim1Equiv] at hO_mem
    rcases hO_mem with hleft | hright
    · exact hleft.2.le
    · linarith [hI.2, hright.1]
  linarith

end Counterexamples

/-! ### Joint intended-domain non-vacuity witness -/

section IntendedDomainWitness

/-- Shifted ball center $(2, 0) \in \mathbb{R}^2$ used in `intendedDomainWitness`. -/
noncomputable def witnessJumpCenter : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ if i = 0 then 2 else 0

lemma witnessJumpCenter_def :
    witnessJumpCenter = (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i ↦ if i = 0 then 2 else 0) := rfl

/-- Non-degenerate dimension-$2$ correspondence on $[0, 1]$ with solid closed-ball fibers and a
jump discontinuity at $t = 1/2$, equal to $\overline{\mathbb{B}}(0, 1)$ on $[0, 1/2)$ and
$\overline{\mathbb{B}}((2, 0), 1)$ on $[1/2, 1]$. -/
noncomputable def intendedDomainWitness (t : Set.Icc (0 : ℝ) 1) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  if t.1 < 1 / 2 then Metric.closedBall 0 1
  else Metric.closedBall witnessJumpCenter 1

lemma intendedDomainWitness_def (t : Set.Icc (0 : ℝ) 1) :
    intendedDomainWitness t =
      if t.1 < 1 / 2 then Metric.closedBall 0 1
      else Metric.closedBall witnessJumpCenter 1 := rfl

/-- `intendedDomainWitness` has full domain on $[0, 1]$. -/
theorem hasFullDomain_intendedDomainWitness : HasFullDomain intendedDomainWitness := by
  rw [hasFullDomain_iff]
  intro t
  rw [intendedDomainWitness_def]
  split_ifs <;> exact ⟨_, Metric.mem_closedBall_self zero_le_one⟩

/-- Every fiber of `intendedDomainWitness` is closed. -/
theorem isClosed_intendedDomainWitness (t : Set.Icc (0 : ℝ) 1) :
    IsClosed (intendedDomainWitness t) := by
  rw [intendedDomainWitness_def]
  split_ifs <;> exact Metric.isClosed_closedBall

/-- Every fiber of `intendedDomainWitness` is convex. -/
theorem convex_intendedDomainWitness (t : Set.Icc (0 : ℝ) 1) :
    Convex ℝ (intendedDomainWitness t) := by
  rw [intendedDomainWitness_def]
  split_ifs <;> exact convex_closedBall _ _

/-- `intendedDomainWitness` admits a càdlàg representation on $[0, 1]$, witnessed by step paths
jumping at $t = 1/2$. -/
theorem hasCadlagRepresentation_intendedDomainWitness :
    HasCadlagRepresentation intendedDomainWitness := by
  rw [hasCadlagRepresentation_iff]
  intro t
  refine Set.Subset.antisymm (fun v hv ↦ subset_closure ?_)
    ((isClosed_intendedDomainWitness t).closure_subset_iff.mpr ?_)
  · rw [intendedDomainWitness_def] at hv
    split_ifs at hv with ht
    · let y : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) := fun s ↦
        if 0 ≤ s.1 ∧ s.1 < 1 / 2 then v else witnessJumpCenter
      refine ⟨y, ⟨isCadlag_ite_Ico 0 (1 / 2) v witnessJumpCenter, fun s ↦ ?_⟩, ?_⟩
      · dsimp only [y]
        by_cases hs : s.1 < 1 / 2
        · have hcond : 0 ≤ s.1 ∧ s.1 < 1 / 2 := ⟨s.2.1, hs⟩
          rw [ite_of_true hcond, intendedDomainWitness_def, ite_of_true hs]
          exact hv
        · have hnot : ¬ (0 ≤ s.1 ∧ s.1 < 1 / 2) := fun h ↦ hs h.2
          rw [ite_of_false hnot, intendedDomainWitness_def, ite_of_false hs]
          exact Metric.mem_closedBall_self zero_le_one
      · dsimp only [y]
        have hcond : 0 ≤ t.1 ∧ t.1 < 1 / 2 := ⟨t.2.1, ht⟩
        exact ite_of_true hcond
    · let y : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) := fun s ↦
        if 0 ≤ s.1 ∧ s.1 < 1 / 2 then 0 else v
      refine ⟨y, ⟨isCadlag_ite_Ico 0 (1 / 2) 0 v, fun s ↦ ?_⟩, ?_⟩
      · dsimp only [y]
        by_cases hs : s.1 < 1 / 2
        · have hcond : 0 ≤ s.1 ∧ s.1 < 1 / 2 := ⟨s.2.1, hs⟩
          rw [ite_of_true hcond, intendedDomainWitness_def, ite_of_true hs]
          exact Metric.mem_closedBall_self zero_le_one
        · have hnot : ¬ (0 ≤ s.1 ∧ s.1 < 1 / 2) := fun h ↦ hs h.2
          rw [ite_of_false hnot, intendedDomainWitness_def, ite_of_false hs]
          exact hv
      · dsimp only [y]
        have hnot : ¬ (0 ≤ t.1 ∧ t.1 < 1 / 2) := fun h ↦ ht h.2
        exact ite_of_false hnot
  · rintro _ ⟨y, hy, rfl⟩
    exact hy.2 t

/-- `intendedDomainWitness` is $\tau_r$-inner-semicontinuous on $[0, 1]$. -/
theorem isTauRIsc_intendedDomainWitness : IsTauRIsc intendedDomainWitness :=
  isTauRIsc_of_hasCadlagRepresentation hasCadlagRepresentation_intendedDomainWitness

/-- The left-limit mapping $\vec{\Gamma}$ of `intendedDomainWitness` has full domain on $[0, 1]$. -/
theorem hasFullDomain_leftLimitSetMap_intendedDomainWitness :
    HasFullDomain (leftLimitSetMap intendedDomainWitness) :=
  hasFullDomain_leftLimitSetMap_of_hasCadlagRepresentation
    hasCadlagRepresentation_intendedDomainWitness hasFullDomain_intendedDomainWitness

/-- `intendedDomainWitness` satisfies `IsNonOscillatingFromLeft` on $[0, 1]$. -/
theorem isNonOscillatingFromLeft_intendedDomainWitness :
    IsNonOscillatingFromLeft intendedDomainWitness := by
  rw [isNonOscillatingFromLeft_def]
  intro t ht O _hO_open _hO_bdd ⟨δ, hδ, hpre⟩
  have hconst : ∃ C : Set (EuclideanSpace ℝ (Fin 2)), ∃ δ₀ > 0,
      ∀ s : Set.Icc (0 : ℝ) 1, t.1 - δ₀ < s.1 → s.1 < t.1 → intendedDomainWitness s = C := by
    by_cases ht_half : t.1 ≤ 1 / 2
    · refine ⟨Metric.closedBall 0 1, 1, zero_lt_one, fun s _ hs_lt ↦ ?_⟩
      rw [intendedDomainWitness_def, ite_of_true (lt_of_lt_of_le hs_lt ht_half)]
    · push Not at ht_half
      refine ⟨Metric.closedBall witnessJumpCenter 1, t.1 - 1 / 2, sub_pos.mpr ht_half,
        fun s hs_gt _ ↦ ?_⟩
      have hs_ge : 1 / 2 < s.1 := by linarith
      rw [intendedDomainWitness_def, ite_of_false (not_lt.mpr hs_ge.le)]
  rcases hconst with ⟨C, δ₀, hδ₀, hC⟩
  rcases exists_mem_Ioo_left ht (lt_min hδ hδ₀) with ⟨s₀, hs₀_gt, hs₀_lt⟩
  have hs₀_δ : t.1 - δ < s₀.1 := lt_of_le_of_lt (by linarith [min_le_left δ δ₀]) hs₀_gt
  have hs₀_δ₀ : t.1 - δ₀ < s₀.1 := lt_of_le_of_lt (by linarith [min_le_right δ δ₀]) hs₀_gt
  rcases hpre s₀ hs₀_δ hs₀_lt with ⟨u, huΓ, huO⟩
  rw [hC s₀ hs₀_δ₀ hs₀_lt] at huΓ
  refine ⟨u, mem_leftLimitSetMap_of_forall_pos ht fun ε hε ↦ ⟨δ₀, hδ₀, fun s hs_gt hs_lt ↦ ?_⟩⟩
  refine ⟨u, ?_, by simpa using hε⟩
  rw [hC s hs_gt hs_lt]
  exact ⟨huΓ, huO⟩

/-- `intendedDomainWitness` has a genuine jump discontinuity at $t = 1/2$: its fiber at $1/2$ does
not equal its left-limit fiber $\vec{\Gamma}_{1/2}$. -/
theorem intendedDomainWitness_jump_ne :
    intendedDomainWitness ⟨1 / 2, by norm_num, by norm_num⟩ ≠
      leftLimitSetMap intendedDomainWitness ⟨1 / 2, by norm_num, by norm_num⟩ := by
  let halfPt : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  intro heq
  have h0_left : (0 : EuclideanSpace ℝ (Fin 2)) ∈ leftLimitSetMap intendedDomainWitness halfPt := by
    rw [mem_leftLimitSetMap_iff_of_pos (t := halfPt) (by dsimp [halfPt]; norm_num)]
    intro s hs_mono hs_lim
    refine TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
      ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun n ↦ ?_⟩
    have hlt : (s n).1 < 1 / 2 :=
      Subtype.coe_lt_coe.mpr (strictMono_lt_of_tendsto hs_mono hs_lim n)
    rw [intendedDomainWitness_def, ite_of_true hlt]
    exact Metric.mem_closedBall_self zero_le_one
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ intendedDomainWitness halfPt :=
    heq.symm ▸ h0_left
  have hnot_lt : ¬ halfPt.1 < 1 / 2 := by dsimp [halfPt]; norm_num
  rw [intendedDomainWitness_def, ite_of_false hnot_lt,
    Metric.mem_closedBall, dist_zero_left] at h0_mem
  have hsq : ‖witnessJumpCenter‖ ^ 2 ≤ 1 ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h0_mem
  rw [witnessJumpCenter_def, norm_sq_toLp2] at hsq
  norm_num at hsq

/-- Every fiber of `intendedDomainWitness` has nonempty interior in $\mathbb{R}^2$. -/
theorem nonempty_interior_intendedDomainWitness (t : Set.Icc (0 : ℝ) 1) :
    (interior (intendedDomainWitness t)).Nonempty := by
  rw [intendedDomainWitness_def]
  split_ifs
  · exact ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)⟩
  · exact ⟨witnessJumpCenter, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)⟩

/-- Joint non-vacuity and non-degeneracy witness on the intended domain $[0, 1] \to \mathbb{R}^2$:
`intendedDomainWitness` simultaneously has full domain, closed convex fibers,
$\tau_r$-inner-semicontinuity, `IsNonOscillatingFromLeft`, a càdlàg representation, and a strict
jump discontinuity at $t = 1/2$ (with full domain of $\vec{\Gamma}$ and nonempty fiber interiors
given by `hasFullDomain_leftLimitSetMap_intendedDomainWitness` and
`nonempty_interior_intendedDomainWitness`). -/
theorem intendedDomainWitness_joint_properties :
    HasFullDomain intendedDomainWitness ∧
      (∀ t, IsClosed (intendedDomainWitness t)) ∧
      (∀ t, Convex ℝ (intendedDomainWitness t)) ∧
      IsTauRIsc intendedDomainWitness ∧
      IsNonOscillatingFromLeft intendedDomainWitness ∧
      HasCadlagRepresentation intendedDomainWitness ∧
      intendedDomainWitness ⟨1 / 2, by norm_num, by norm_num⟩ ≠
        leftLimitSetMap intendedDomainWitness ⟨1 / 2, by norm_num, by norm_num⟩ :=
  ⟨hasFullDomain_intendedDomainWitness, isClosed_intendedDomainWitness,
    convex_intendedDomainWitness, isTauRIsc_intendedDomainWitness,
    isNonOscillatingFromLeft_intendedDomainWitness,
    hasCadlagRepresentation_intendedDomainWitness,
    intendedDomainWitness_jump_ne⟩

end IntendedDomainWitness

end Papers.arxiv_2204_04632
