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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Lattice.Nat

/-!
# Repeated Averages on Graphs: Dumbbell Graph `L¹` Mixing (`thm: dumbbell`)

Formalization of the dumbbell graph `D_n` (two `n`-cliques joined by a single bridge) and the
sharp `Θ_ε(n³)` `L¹` mixing-time theorem from Movassagh–Szegedy–Wang (`arXiv:2205.04535`),
Section 3.2.2 and Section 6.3 (`thm: dumbbell`, `para:dumbbell`):

- `dumbbellGraph`, `dumbbellGraph_connected`, `card_edgeFinset_dumbbellGraph`: `D_n` on
  `Fin n ⊕ Fin n` with `n(n - 1) + 1` edges.
- `dumbbellLeftMean`, `dumbbellRightMean`, `dumbbellWithinVar`, `dumbbellBetweenVar`,
  `l2NormSq_sub_vecMean_dumbbell_eq`, `dumbbell_lapMatrix_quadForm`: orthogonal variance
  decomposition `‖v - v̄‖₂² = W(v) + B(v)` and Laplacian quadratic form
  `uᵀ L u = n W(u) + (u(inl 0) - u(inr 0))²`.
- `algebraicConnectivity_dumbbellGraph_le`, `algebraicConnectivity_dumbbellGraph_ge`,
  `gammaParam_dumbbellGraph_bounds`: two-sided spectral bounds `2 / (3n) ≤ λ₂(D_n) ≤ 2 / n` and
  `n (n(n - 1) + 1) / 2 ≤ γ(D_n) ≤ 3 n (n(n - 1) + 1) / 2`.
- `dumbbellWithinVar_singleStep_expect_le`, `expect_dumbbellWithinVar_le`,
  `expect_l2NormSq_dumbbell_stage1`, `expect_l1Norm_dumbbell_stage2`: two-stage mixing proof
  (fast within-clique equalization in `t₁ = O(n log n)` steps reducing `𝔼[‖v(t₁) - v̄‖₂²] ≤ 1/n`,
  followed by `L²` contraction over `t₂ = O_ε(n³)` steps where the `√(2n)` Cauchy–Schwarz factor
  cancels the `1/√n` variance factor with no `log n` overhead).
- `dumbbell_mixingTimeL1_bounds` and `dumbbell_mixingTimeL1_theta` (`thm: dumbbell`): explicit
  finite-`n` bounds and `t_{ε, 1}(D_n) = Θ_ε(n³)` for all `n ≥ 2` and `0 < ε < 1`.
-/

namespace Papers.arxiv_2205_04535

open scoped BigOperators Matrix

public section

/-! ### Definition, connectivity, and edge count of the dumbbell graph `D_n` -/

/-- The dumbbell graph `D_n` on `2n` vertices `Fin n ⊕ Fin n`: two complete graphs on
`Sum.inl` and `Sum.inr` joined by the single bridge edge between `Sum.inl 0` and `Sum.inr 0`. -/
def dumbbellGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inr i, Sum.inr j => i ≠ j
    | Sum.inl i, Sum.inr j => i.val = 0 ∧ j.val = 0
    | Sum.inr i, Sum.inl j => i.val = 0 ∧ j.val = 0
  symm.symm u v h := by
    cases u <;> cases v <;> simp_all [ne_comm]
  loopless.irrefl u h := by
    cases u <;> simp_all

lemma dumbbellGraph_def (n : ℕ) :
    (dumbbellGraph n).Adj = fun u v ↦
      match u, v with
      | Sum.inl i, Sum.inl j => i ≠ j
      | Sum.inr i, Sum.inr j => i ≠ j
      | Sum.inl i, Sum.inr j => i.val = 0 ∧ j.val = 0
      | Sum.inr i, Sum.inl j => i.val = 0 ∧ j.val = 0 := by
  unfold dumbbellGraph; rfl

@[simp]
lemma dumbbellGraph_adj_inl_inl {n : ℕ} (i j : Fin n) :
    (dumbbellGraph n).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := by
  rw [dumbbellGraph_def]

@[simp]
lemma dumbbellGraph_adj_inr_inr {n : ℕ} (i j : Fin n) :
    (dumbbellGraph n).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j := by
  rw [dumbbellGraph_def]

@[simp]
lemma dumbbellGraph_adj_inl_inr {n : ℕ} (i j : Fin n) :
    (dumbbellGraph n).Adj (Sum.inl i) (Sum.inr j) ↔ i.val = 0 ∧ j.val = 0 := by
  rw [dumbbellGraph_def]

@[simp]
lemma dumbbellGraph_adj_inr_inl {n : ℕ} (i j : Fin n) :
    (dumbbellGraph n).Adj (Sum.inr i) (Sum.inl j) ↔ i.val = 0 ∧ j.val = 0 := by
  rw [dumbbellGraph_def]

/-- Decidable adjacency relation for `dumbbellGraph n`. -/
instance instDecidableRelDumbbellGraphAdj (n : ℕ) :
    DecidableRel (dumbbellGraph n).Adj := fun u v ↦
  match u, v with
  | Sum.inl i, Sum.inl j =>
    decidable_of_iff (i ≠ j) (dumbbellGraph_adj_inl_inl i j).symm
  | Sum.inr i, Sum.inr j =>
    decidable_of_iff (i ≠ j) (dumbbellGraph_adj_inr_inr i j).symm
  | Sum.inl i, Sum.inr j =>
    decidable_of_iff (i.val = 0 ∧ j.val = 0) (dumbbellGraph_adj_inl_inr i j).symm
  | Sum.inr i, Sum.inl j =>
    decidable_of_iff (i.val = 0 ∧ j.val = 0) (dumbbellGraph_adj_inr_inl i j).symm

/-- For every `n ≥ 1`, `dumbbellGraph n` is connected. -/
theorem dumbbellGraph_connected {n : ℕ} (hn : 1 ≤ n) : (dumbbellGraph n).Connected := by
  let z : Fin n := ⟨0, by omega⟩
  have _ : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl z⟩
  have hbridge : (dumbbellGraph n).Adj (Sum.inl z) (Sum.inr z) :=
    (dumbbellGraph_adj_inl_inr z z).mpr ⟨rfl, rfl⟩
  have hreach : ∀ x : Fin n ⊕ Fin n, (dumbbellGraph n).Reachable (Sum.inl z) x := by
    intro x
    cases x with
    | inl i =>
      by_cases hi : i = z
      · subst hi; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ((dumbbellGraph_adj_inl_inl z i).mpr (Ne.symm hi))
    | inr j =>
      by_cases hj : j = z
      · subst hj; exact hbridge.reachable
      · exact hbridge.reachable.trans
          (SimpleGraph.Adj.reachable ((dumbbellGraph_adj_inr_inr z j).mpr (Ne.symm hj)))
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- For every `n ≥ 1`, `dumbbellGraph n` has at least one edge (the bridge). -/
lemma dumbbellGraph_edgeFinset_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (dumbbellGraph n).edgeFinset.Nonempty := by
  let z : Fin n := ⟨0, by omega⟩
  have hadj : (dumbbellGraph n).Adj (Sum.inl z) (Sum.inr z) :=
    (dumbbellGraph_adj_inl_inr z z).mpr ⟨rfl, rfl⟩
  exact ⟨s(Sum.inl z, Sum.inr z), SimpleGraph.mem_edgeFinset.mpr hadj⟩

/-- Double-sum decomposition over the edges of `dumbbellGraph n` into left-clique pairs,
right-clique pairs, and the single bridge edge. -/
theorem two_mul_sum_edgeFinset_dumbbellGraph {n : ℕ} (hn : 1 ≤ n)
    (F : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℝ) (hsymm : ∀ a b, F a b = F b a) :
    2 * ∑ e ∈ (dumbbellGraph n).edgeFinset, Sym2.lift ⟨F, hsymm⟩ e =
      (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then F (Sum.inl i) (Sum.inl j) else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then F (Sum.inr i) (Sum.inr j) else 0) +
      2 * F (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩) := by
  rw [two_mul_sum_edgeFinset_sym2Lift (dumbbellGraph n) F hsymm]
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib, dumbbellGraph_adj_inl_inl,
    dumbbellGraph_adj_inr_inr, dumbbellGraph_adj_inl_inr, dumbbellGraph_adj_inr_inl]
  let z : Fin n := ⟨0, by omega⟩
  have hlr : (∑ i : Fin n, ∑ j : Fin n,
      if i.val = 0 ∧ j.val = 0 then F (Sum.inl i) (Sum.inr j) else 0) =
      F (Sum.inl z) (Sum.inr z) := by
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single z]
      · simp [z]
      · intro j _ hj
        have : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ z) h
    · intro i _ hi
      have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ z) h
  have hrl : (∑ i : Fin n, ∑ j : Fin n,
      if i.val = 0 ∧ j.val = 0 then F (Sum.inr i) (Sum.inl j) else 0) =
      F (Sum.inr z) (Sum.inl z) := by
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single z]
      · simp [z]
      · intro j _ hj
        have : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ z) h
    · intro i _ hi
      have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ z) h
  rw [hlr, hrl, hsymm (Sum.inr z) (Sum.inl z)]
  ring

/-- Edge count of `dumbbellGraph n` (`n ≥ 1`): `|E(D_n)| = n (n - 1) + 1`. -/
theorem card_edgeFinset_dumbbellGraph {n : ℕ} (hn : 1 ≤ n) :
    (dumbbellGraph n).edgeFinset.card = n * (n - 1) + 1 := by
  have h2 := two_mul_sum_edgeFinset_dumbbellGraph hn (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
  have hones : ∀ e ∈ (dumbbellGraph n).edgeFinset,
      Sym2.lift ⟨fun _ _ ↦ (1 : ℝ), fun _ _ ↦ rfl⟩ e = 1 := by
    intro e _
    induction e using Sym2.ind with
    | _ _ _ => rfl
  rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  have hclique : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (1 : ℝ) else 0) =
      (n : ℝ) * ((n : ℝ) - 1) := by
    have hrow : ∀ i : Fin n, (∑ j : Fin n, if i ≠ j then (1 : ℝ) else 0) = (n : ℝ) - 1 := by
      intro i
      rw [← Finset.sum_filter]
      have hfil : Finset.univ.filter (fun j : Fin n ↦ i ≠ j) = Finset.univ.erase i := by
        ext j; simp [ne_comm]
      rw [hfil, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hn, Nat.cast_one]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hclique] at h2
  have hreal : ((dumbbellGraph n).edgeFinset.card : ℝ) = ((n * (n - 1) + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
    linarith
  exact_mod_cast hreal

/-! ### Within-clique / between-clique variance decomposition and spectral gap of `D_n` -/

/-- Average value of `v` on the left clique `L` of `D_n`. -/
noncomputable def dumbbellLeftMean {n : ℕ} (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, v (Sum.inl i)

/-- Average value of `v` on the right clique `R` of `D_n`. -/
noncomputable def dumbbellRightMean {n : ℕ} (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, v (Sum.inr i)

/-- Within-clique squared `L²` variance `W(v) = ∑ (v_{L,i} - μ_L)² + ∑ (v_{R,i} - μ_R)²`. -/
noncomputable def dumbbellWithinVar {n : ℕ} (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (v (Sum.inl i) - dumbbellLeftMean v) ^ 2) +
    (∑ i : Fin n, (v (Sum.inr i) - dumbbellRightMean v) ^ 2)

/-- Between-clique squared `L²` variance `B(v) = (n / 2) (μ_L - μ_R)²`. -/
noncomputable def dumbbellBetweenVar {n : ℕ} (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  ((n : ℝ) / 2) * (dumbbellLeftMean v - dumbbellRightMean v) ^ 2

lemma dumbbellLeftMean_def {n : ℕ} (v : Fin n ⊕ Fin n → ℝ) :
    dumbbellLeftMean v = (n : ℝ)⁻¹ * ∑ i : Fin n, v (Sum.inl i) := by
  unfold dumbbellLeftMean; rfl

lemma dumbbellRightMean_def {n : ℕ} (v : Fin n ⊕ Fin n → ℝ) :
    dumbbellRightMean v = (n : ℝ)⁻¹ * ∑ i : Fin n, v (Sum.inr i) := by
  unfold dumbbellRightMean; rfl

lemma dumbbellWithinVar_def {n : ℕ} (v : Fin n ⊕ Fin n → ℝ) :
    dumbbellWithinVar v =
      (∑ i : Fin n, (v (Sum.inl i) - dumbbellLeftMean v) ^ 2) +
        (∑ i : Fin n, (v (Sum.inr i) - dumbbellRightMean v) ^ 2) := by
  unfold dumbbellWithinVar; rfl

lemma dumbbellBetweenVar_def {n : ℕ} (v : Fin n ⊕ Fin n → ℝ) :
    dumbbellBetweenVar v = ((n : ℝ) / 2) * (dumbbellLeftMean v - dumbbellRightMean v) ^ 2 := by
  unfold dumbbellBetweenVar; rfl

lemma dumbbellWithinVar_nonneg {n : ℕ} (v : Fin n ⊕ Fin n → ℝ) : 0 ≤ dumbbellWithinVar v :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma dumbbellBetweenVar_nonneg {n : ℕ} (v : Fin n ⊕ Fin n → ℝ) : 0 ≤ dumbbellBetweenVar v :=
  mul_nonneg (by positivity) (sq_nonneg _)

private lemma sum_sq_sub_mean_fin {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) :
    ∑ i : Fin n, (a i - (n : ℝ)⁻¹ * ∑ j : Fin n, a j) ^ 2 =
      (∑ i : Fin n, a i ^ 2) - (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, a j) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set μ : ℝ := (n : ℝ)⁻¹ * ∑ j : Fin n, a j
  have hsum : ∑ i : Fin n, a i = (n : ℝ) * μ := by dsimp only [μ]; field_simp [hn_pos.ne']
  have hexp : ∀ i : Fin n, (a i - μ) ^ 2 = a i ^ 2 - 2 * μ * a i + μ ^ 2 := fun i ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
  ring

private lemma sum_sq_diff_eq_two_mul_card_mul_var {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 =
      2 * (n : ℝ) * ∑ i : Fin n, (a i - (n : ℝ)⁻¹ * ∑ j : Fin n, a j) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [sum_sq_sub_mean_fin hn a]
  set S : ℝ := ∑ i : Fin n, a i
  set Q : ℝ := ∑ i : Fin n, a i ^ 2
  have hexp : ∀ i j : Fin n, (a i - a j) ^ 2 = a i ^ 2 - 2 * a i * a j + a j ^ 2 := fun i j ↦ by
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcross : ∑ i : Fin n, ∑ j : Fin n, 2 * a i * a j = 2 * S ^ 2 := by
    have h1 : ∀ i : Fin n, ∑ j : Fin n, 2 * a i * a j = 2 * a i * S := fun i ↦ by
      rw [← Finset.mul_sum]
    simp_rw [h1, show ∀ i : Fin n, 2 * a i * S = 2 * S * a i by intro i; ring, ← Finset.mul_sum]
    dsimp only [S]; ring
  have hconst_left : ∑ i : Fin n, (n : ℝ) * a i ^ 2 = (n : ℝ) * Q := by
    rw [← Finset.mul_sum]
  rw [hcross, hconst_left]
  field_simp [hn_pos.ne']
  ring

/-- Orthogonal variance decomposition on `D_n`: `‖v - v̄‖₂² = W(v) + B(v)`. -/
theorem l2NormSq_sub_vecMean_dumbbell_eq {n : ℕ} (hn : 1 ≤ n) (v : Fin n ⊕ Fin n → ℝ) :
    l2NormSq (v - vecMean v) = dumbbellWithinVar v + dumbbellBetweenVar v := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set μL : ℝ := dumbbellLeftMean v
  set μR : ℝ := dumbbellRightMean v
  have hsumL : ∑ i : Fin n, v (Sum.inl i) = (n : ℝ) * μL := by
    dsimp only [μL]; rw [dumbbellLeftMean_def]; field_simp [hn_pos.ne']
  have hsumR : ∑ i : Fin n, v (Sum.inr i) = (n : ℝ) * μR := by
    dsimp only [μR]; rw [dumbbellRightMean_def]; field_simp [hn_pos.ne']
  have hmean : ∀ x : Fin n ⊕ Fin n, vecMean v x = (μL + μR) / 2 := by
    intro x
    rw [vecMean_apply, Fintype.card_sum, Fintype.card_fin, Fintype.sum_sum_type, hsumL, hsumR]
    push_cast
    field_simp [hn_pos.ne']
    ring
  rw [l2NormSq_def, Fintype.sum_sum_type]
  simp only [Pi.sub_apply, hmean]
  have hL : ∑ i : Fin n, (v (Sum.inl i) - (μL + μR) / 2) ^ 2 =
      (∑ i : Fin n, (v (Sum.inl i) - μL) ^ 2) + (n : ℝ) * ((μL - μR) / 2) ^ 2 := by
    have hexp : ∀ i : Fin n, (v (Sum.inl i) - (μL + μR) / 2) ^ 2 =
        (v (Sum.inl i) - μL) ^ 2 + (μL - μR) * (v (Sum.inl i) - μL) + ((μL - μR) / 2) ^ 2 :=
      fun i ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsumL]
    ring
  have hR : ∑ i : Fin n, (v (Sum.inr i) - (μL + μR) / 2) ^ 2 =
      (∑ i : Fin n, (v (Sum.inr i) - μR) ^ 2) + (n : ℝ) * ((μL - μR) / 2) ^ 2 := by
    have hexp : ∀ i : Fin n, (v (Sum.inr i) - (μL + μR) / 2) ^ 2 =
        (v (Sum.inr i) - μR) ^ 2 + (μR - μL) * (v (Sum.inr i) - μR) + ((μL - μR) / 2) ^ 2 :=
      fun i ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsumR]
    ring
  rw [hL, hR, dumbbellWithinVar_def, dumbbellBetweenVar_def]
  ring

/-- Exact Laplacian quadratic form of `D_n`:
`uᵀ L(D_n) u = n · W(u) + (u(inl 0) - u(inr 0))²`. -/
theorem dumbbell_lapMatrix_quadForm {n : ℕ} (hn : 1 ≤ n) (u : Fin n ⊕ Fin n → ℝ) :
    u ⬝ᵥ ((dumbbellGraph n).lapMatrix ℝ *ᵥ u) =
      (n : ℝ) * dumbbellWithinVar u +
        (u (Sum.inl ⟨0, by omega⟩) - u (Sum.inr ⟨0, by omega⟩)) ^ 2 := by
  let F : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℝ := fun a b ↦ (u a - u b) ^ 2
  have hsymm : ∀ a b, F a b = F b a := fun a b ↦ by dsimp only [F]; ring
  have hlap := SimpleGraph.lapMatrix_toLinearMap₂' ℝ (dumbbellGraph n) u
  rw [Matrix.toLinearMap₂'_apply'] at hlap
  have h2 := two_mul_sum_edgeFinset_sym2Lift (dumbbellGraph n) F hsymm
  have h2d := two_mul_sum_edgeFinset_dumbbellGraph hn F hsymm
  have hquad : 2 * (u ⬝ᵥ ((dumbbellGraph n).lapMatrix ℝ *ᵥ u)) =
      (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (u (Sum.inl i) - u (Sum.inl j)) ^ 2 else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (u (Sum.inr i) - u (Sum.inr j)) ^ 2 else 0) +
      2 * (u (Sum.inl ⟨0, by omega⟩) - u (Sum.inr ⟨0, by omega⟩)) ^ 2 := by
    dsimp only [F] at h2 h2d
    linarith
  have hdrop : ∀ a : Fin n → ℝ,
      (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (a i - a j) ^ 2 else 0) =
        ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 := by
    intro a
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hdrop (fun i ↦ u (Sum.inl i)), hdrop (fun i ↦ u (Sum.inr i)),
    sum_sq_diff_eq_two_mul_card_mul_var hn, sum_sq_diff_eq_two_mul_card_mul_var hn] at hquad
  rw [dumbbellWithinVar_def, dumbbellLeftMean_def, dumbbellRightMean_def]
  linarith

/-- Spectral gap upper bound on `D_n` (`n ≥ 1`): `λ₂(D_n) ≤ 2 / n`. -/
theorem algebraicConnectivity_dumbbellGraph_le {n : ℕ} (hn : 1 ≤ n) :
    (dumbbellGraph n).algebraicConnectivity ≤ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let u : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have hu_sum : ∑ x : Fin n ⊕ Fin n, u x = 0 := by
    simp [Fintype.sum_sum_type, u]
  have hu_sq : ∑ x : Fin n ⊕ Fin n, u x ^ 2 = 2 * (n : ℝ) := by
    rw [Fintype.sum_sum_type]; simp [u]; ring
  have hray := SimpleGraph.algebraicConnectivity_mul_sum_sq_le_lapMatrix (dumbbellGraph n) hu_sum
  rw [hu_sq, dumbbell_lapMatrix_quadForm hn u] at hray
  have hW0 : dumbbellWithinVar u = 0 := by
    rw [dumbbellWithinVar_def, dumbbellLeftMean_def, dumbbellRightMean_def]
    simp [u, inv_mul_cancel₀ hn_pos.ne']
  rw [hW0, mul_zero, zero_add] at hray
  have hbridge : (u (Sum.inl ⟨0, by omega⟩) - u (Sum.inr ⟨0, by omega⟩)) ^ 2 = 4 := by
    simp [u]; norm_num
  rw [hbridge] at hray
  rw [le_div_iff₀ hn_pos]
  linarith

/-- Spectral gap lower bound on `D_n` (`n ≥ 2`): `2 / (3n) ≤ λ₂(D_n)`. -/
theorem algebraicConnectivity_dumbbellGraph_ge {n : ℕ} (hn : 2 ≤ n) :
    2 / (3 * (n : ℝ)) ≤ (dumbbellGraph n).algebraicConnectivity := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have _ : Nontrivial (Fin n ⊕ Fin n) :=
    ⟨⟨Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩, by simp⟩⟩
  obtain ⟨u, hu_sq, hu_sum, hu_eig⟩ :=
    SimpleGraph.exists_unit_eigenvector_algebraicConnectivity (dumbbellGraph n)
  have hlam : (dumbbellGraph n).algebraicConnectivity =
      (n : ℝ) * dumbbellWithinVar u +
        (u (Sum.inl ⟨0, by omega⟩) - u (Sum.inr ⟨0, by omega⟩)) ^ 2 := by
    rw [← dumbbell_lapMatrix_quadForm (by omega) u, hu_eig, dotProduct_smul, smul_eq_mul]
    have hdot : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu_sq
    rw [hdot, mul_one]
  have hmean0 : vecMean u = 0 := by funext x; simp [vecMean_apply, hu_sum]
  have hdecomp : 1 = dumbbellWithinVar u + dumbbellBetweenVar u := by
    have h1 := l2NormSq_sub_vecMean_dumbbell_eq (by omega : 1 ≤ n) u
    rw [hmean0, sub_zero, l2NormSq_def, hu_sq] at h1
    exact h1
  set μL : ℝ := dumbbellLeftMean u
  set μR : ℝ := dumbbellRightMean u
  set a : ℝ := μL - u (Sum.inl ⟨0, by omega⟩)
  set b : ℝ := u (Sum.inl ⟨0, by omega⟩) - u (Sum.inr ⟨0, by omega⟩)
  set c : ℝ := u (Sum.inr ⟨0, by omega⟩) - μR
  have hcs : (μL - μR) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    have hsum_abc : a + b + c = μL - μR := by dsimp only [a, b, c]; ring
    rw [← hsum_abc]
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have ha_le : a ^ 2 ≤ ∑ i : Fin n, (u (Sum.inl i) - μL) ^ 2 := by
    have hterm : a ^ 2 = (u (Sum.inl ⟨0, by omega⟩) - μL) ^ 2 := by dsimp only [a]; ring
    rw [hterm]
    exact Finset.single_le_sum (fun i : Fin n ↦ fun _ ↦ sq_nonneg (u (Sum.inl i) - μL))
      (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
  have hc_le : c ^ 2 ≤ ∑ i : Fin n, (u (Sum.inr i) - μR) ^ 2 := by
    have hterm : c ^ 2 = (u (Sum.inr ⟨0, by omega⟩) - μR) ^ 2 := rfl
    rw [hterm]
    exact Finset.single_le_sum (fun i : Fin n ↦ fun _ ↦ sq_nonneg (u (Sum.inr i) - μR))
      (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
  have hB_le : dumbbellBetweenVar u ≤
      (3 * (n : ℝ) / 2) * (dumbbellWithinVar u + b ^ 2) := by
    rw [dumbbellBetweenVar_def, dumbbellWithinVar_def]
    have hle : (μL - μR) ^ 2 ≤ 3 * (((∑ i : Fin n, (u (Sum.inl i) - μL) ^ 2) +
        (∑ i : Fin n, (u (Sum.inr i) - μR) ^ 2)) + b ^ 2) := by linarith
    have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
    linarith
  have hW_nn : 0 ≤ dumbbellWithinVar u := dumbbellWithinVar_nonneg u
  have hcoef : 1 + 3 * (n : ℝ) / 2 ≤ (3 * (n : ℝ) / 2) * (n : ℝ) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have h1_le : 1 ≤ (3 * (n : ℝ) / 2) * (dumbbellGraph n).algebraicConnectivity := by
    rw [hlam]
    nlinarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (n : ℝ))]
  linarith

/-- Two-sided `Θ(n³)` bounds on `gammaParam (dumbbellGraph n)` for all `n ≥ 2`:
`n (n(n - 1) + 1) / 2 ≤ γ(D_n) ≤ 3 n (n(n - 1) + 1) / 2`. -/
theorem gammaParam_dumbbellGraph_bounds {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) + 1) / 2 ≤ gammaParam (dumbbellGraph n) ∧
      gammaParam (dumbbellGraph n) ≤ 3 * (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) + 1) / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard : ((dumbbellGraph n).edgeFinset.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) + 1 := by
    rw [card_edgeFinset_dumbbellGraph (by omega), Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hcard_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) + 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hlam_ub := algebraicConnectivity_dumbbellGraph_le (by omega : 1 ≤ n)
  have hlam_lb := algebraicConnectivity_dumbbellGraph_ge hn
  have hlam_pos : 0 < (dumbbellGraph n).algebraicConnectivity :=
    lt_of_lt_of_le (by positivity) hlam_lb
  rw [gammaParam_def, hcard]
  constructor
  · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hlam_pos]
    have hmul := mul_le_mul_of_nonneg_left hlam_ub (by positivity : (0 : ℝ) ≤ (n : ℝ) *
      ((n : ℝ) * ((n : ℝ) - 1) + 1))
    have hsimp : (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) + 1) * (2 / (n : ℝ)) =
        ((n : ℝ) * ((n : ℝ) - 1) + 1) * 2 := by field_simp [hn_pos.ne']
    linarith
  · rw [div_le_div_iff₀ hlam_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul := mul_le_mul_of_nonneg_left hlam_lb (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ) *
      ((n : ℝ) * ((n : ℝ) - 1) + 1))
    have hsimp : 3 * (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) + 1) * (2 / (3 * (n : ℝ))) =
        ((n : ℝ) * ((n : ℝ) - 1) + 1) * 2 := by field_simp [hn_pos.ne']
    linarith

/-! ### Two-stage mixing analysis and Theorem `thm: dumbbell` -/

private lemma dumbbellWithinVar_avgStep_left_sub {n : ℕ} (hn : 1 ≤ n) {i j : Fin n} (hij : i ≠ j)
    (v : Fin n ⊕ Fin n → ℝ) :
    dumbbellWithinVar (avgStep s(Sum.inl i, Sum.inl j) v) - dumbbellWithinVar v =
      -(v (Sum.inl i) - v (Sum.inl j)) ^ 2 / 2 := by
  have hR_eq : ∀ k : Fin n, avgStep s(Sum.inl i, Sum.inl j) v (Sum.inr k) = v (Sum.inr k) :=
    fun k ↦ avgStep_mk_of_ne (by simp) (by simp) v
  have hL_eq : ∀ k : Fin n,
      avgStep s(Sum.inl i, Sum.inl j) v (Sum.inl k) =
        avgStep s(i, j) (fun m ↦ v (Sum.inl m)) k := by
    intro k
    simp only [avgStep_mk, Sum.inl.injEq]
  have hμL : dumbbellLeftMean (avgStep s(Sum.inl i, Sum.inl j) v) = dumbbellLeftMean v := by
    simp only [dumbbellLeftMean_def, hL_eq, sum_avgStep]
  have hμR : dumbbellRightMean (avgStep s(Sum.inl i, Sum.inl j) v) = dumbbellRightMean v := by
    simp only [dumbbellRightMean_def, hR_eq]
  rw [dumbbellWithinVar_def, dumbbellWithinVar_def, hμL, hμR]
  simp_rw [hR_eq]
  have hsq : (∑ k : Fin n, (avgStep s(Sum.inl i, Sum.inl j) v (Sum.inl k) -
        dumbbellLeftMean v) ^ 2) -
      (∑ k : Fin n, (v (Sum.inl k) - dumbbellLeftMean v) ^ 2) =
      -(v (Sum.inl i) - v (Sum.inl j)) ^ 2 / 2 := by
    have h1 := sum_sq_sub_mean_fin hn (fun k ↦ avgStep s(i, j) (fun m ↦ v (Sum.inl m)) k)
    have h2 := sum_sq_sub_mean_fin hn (fun k ↦ v (Sum.inl k))
    have hsum_same : (n : ℝ)⁻¹ * ∑ k : Fin n, avgStep s(i, j) (fun m ↦ v (Sum.inl m)) k =
        dumbbellLeftMean v := by
      rw [sum_avgStep, dumbbellLeftMean_def]
    simp_rw [hL_eq]
    rw [← hsum_same, h1, hsum_same]
    have h2' : ∑ k : Fin n, (v (Sum.inl k) - dumbbellLeftMean v) ^ 2 =
        (∑ k : Fin n, v (Sum.inl k) ^ 2) - (n : ℝ) * dumbbellLeftMean v ^ 2 := h2
    rw [h2', sum_sq_avgStep hij (fun m ↦ v (Sum.inl m))]
    ring
  linarith

private lemma dumbbellWithinVar_avgStep_right_sub {n : ℕ} (hn : 1 ≤ n) {i j : Fin n} (hij : i ≠ j)
    (v : Fin n ⊕ Fin n → ℝ) :
    dumbbellWithinVar (avgStep s(Sum.inr i, Sum.inr j) v) - dumbbellWithinVar v =
      -(v (Sum.inr i) - v (Sum.inr j)) ^ 2 / 2 := by
  have hL_eq : ∀ k : Fin n, avgStep s(Sum.inr i, Sum.inr j) v (Sum.inl k) = v (Sum.inl k) :=
    fun k ↦ avgStep_mk_of_ne (by simp) (by simp) v
  have hR_eq : ∀ k : Fin n,
      avgStep s(Sum.inr i, Sum.inr j) v (Sum.inr k) =
        avgStep s(i, j) (fun m ↦ v (Sum.inr m)) k := by
    intro k
    simp only [avgStep_mk, Sum.inr.injEq]
  have hμL : dumbbellLeftMean (avgStep s(Sum.inr i, Sum.inr j) v) = dumbbellLeftMean v := by
    simp only [dumbbellLeftMean_def, hL_eq]
  have hμR : dumbbellRightMean (avgStep s(Sum.inr i, Sum.inr j) v) = dumbbellRightMean v := by
    simp only [dumbbellRightMean_def, hR_eq, sum_avgStep]
  rw [dumbbellWithinVar_def, dumbbellWithinVar_def, hμL, hμR]
  simp_rw [hL_eq]
  have hsq : (∑ k : Fin n, (avgStep s(Sum.inr i, Sum.inr j) v (Sum.inr k) -
        dumbbellRightMean v) ^ 2) -
      (∑ k : Fin n, (v (Sum.inr k) - dumbbellRightMean v) ^ 2) =
      -(v (Sum.inr i) - v (Sum.inr j)) ^ 2 / 2 := by
    have h1 := sum_sq_sub_mean_fin hn (fun k ↦ avgStep s(i, j) (fun m ↦ v (Sum.inr m)) k)
    have h2 := sum_sq_sub_mean_fin hn (fun k ↦ v (Sum.inr k))
    have hsum_same : (n : ℝ)⁻¹ * ∑ k : Fin n, avgStep s(i, j) (fun m ↦ v (Sum.inr m)) k =
        dumbbellRightMean v := by
      rw [sum_avgStep, dumbbellRightMean_def]
    simp_rw [hR_eq]
    rw [← hsum_same, h1, hsum_same]
    have h2' : ∑ k : Fin n, (v (Sum.inr k) - dumbbellRightMean v) ^ 2 =
        (∑ k : Fin n, v (Sum.inr k) ^ 2) - (n : ℝ) * dumbbellRightMean v ^ 2 := h2
    rw [h2', sum_sq_avgStep hij (fun m ↦ v (Sum.inr m))]
    ring
  linarith

/-- Averaging the bridge edge `{inl 0, inr 0}` increases `W(v)` by at most `B(v) / n`. -/
private lemma dumbbellWithinVar_avgStep_bridge_le {n : ℕ} (hn : 1 ≤ n) (v : Fin n ⊕ Fin n → ℝ) :
    dumbbellWithinVar (avgStep s(Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩) v) -
        dumbbellWithinVar v ≤
      dumbbellBetweenVar v / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let z : Fin n := ⟨0, by omega⟩
  set v' : Fin n ⊕ Fin n → ℝ := avgStep s(Sum.inl z, Sum.inr z) v
  set δ : ℝ := (v (Sum.inl z) - v (Sum.inr z)) / 2
  have hsumL' : ∑ i : Fin n, v' (Sum.inl i) = (∑ i : Fin n, v (Sum.inl i)) - δ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    have hrest : ∑ i ∈ Finset.univ.erase z, v' (Sum.inl i) =
        ∑ i ∈ Finset.univ.erase z, v (Sum.inl i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ z := Finset.ne_of_mem_erase hi
      exact avgStep_mk_of_ne (by simp [hne]) (by simp) v
    have hz : v' (Sum.inl z) = (v (Sum.inl z) + v (Sum.inr z)) / 2 := avgStep_mk_left _ _ v
    rw [hrest, hz]; dsimp only [δ]; ring
  have hsumR' : ∑ i : Fin n, v' (Sum.inr i) = (∑ i : Fin n, v (Sum.inr i)) + δ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    have hrest : ∑ i ∈ Finset.univ.erase z, v' (Sum.inr i) =
        ∑ i ∈ Finset.univ.erase z, v (Sum.inr i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ z := Finset.ne_of_mem_erase hi
      exact avgStep_mk_of_ne (by simp) (by simp [hne]) v
    have hz : v' (Sum.inr z) = (v (Sum.inl z) + v (Sum.inr z)) / 2 := avgStep_mk_right _ _ v
    rw [hrest, hz]; dsimp only [δ]; ring
  have hμL' : dumbbellLeftMean v' = dumbbellLeftMean v - δ / (n : ℝ) := by
    rw [dumbbellLeftMean_def, dumbbellLeftMean_def, hsumL']; field_simp [hn_pos.ne']
  have hμR' : dumbbellRightMean v' = dumbbellRightMean v + δ / (n : ℝ) := by
    rw [dumbbellRightMean_def, dumbbellRightMean_def, hsumR']; field_simp [hn_pos.ne']
  have htot_sq : (∑ i : Fin n, v' (Sum.inl i) ^ 2) + (∑ i : Fin n, v' (Sum.inr i) ^ 2) =
      (∑ i : Fin n, v (Sum.inl i) ^ 2) + (∑ i : Fin n, v (Sum.inr i) ^ 2) - 2 * δ ^ 2 := by
    have hsum := sum_sq_avgStep (i := Sum.inl z) (j := Sum.inr z) (by simp) v
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hsum
    change (∑ i : Fin n, v' (Sum.inl i) ^ 2) + (∑ i : Fin n, v' (Sum.inr i) ^ 2) = _ at hsum
    rw [hsum]; dsimp only [δ]; ring
  have hW_v' : dumbbellWithinVar v' =
      (∑ i : Fin n, v' (Sum.inl i) ^ 2) + (∑ i : Fin n, v' (Sum.inr i) ^ 2) -
        (n : ℝ) * (dumbbellLeftMean v' ^ 2 + dumbbellRightMean v' ^ 2) := by
    rw [dumbbellWithinVar_def, dumbbellLeftMean_def, dumbbellRightMean_def,
      sum_sq_sub_mean_fin hn, sum_sq_sub_mean_fin hn]
    ring
  have hW_v : dumbbellWithinVar v =
      (∑ i : Fin n, v (Sum.inl i) ^ 2) + (∑ i : Fin n, v (Sum.inr i) ^ 2) -
        (n : ℝ) * (dumbbellLeftMean v ^ 2 + dumbbellRightMean v ^ 2) := by
    rw [dumbbellWithinVar_def, dumbbellLeftMean_def, dumbbellRightMean_def,
      sum_sq_sub_mean_fin hn, sum_sq_sub_mean_fin hn]
    ring
  have hdiff : dumbbellWithinVar v' - dumbbellWithinVar v =
      (1 / 2 : ℝ) * (dumbbellLeftMean v - dumbbellRightMean v) ^ 2 -
        2 * (δ - (dumbbellLeftMean v - dumbbellRightMean v) / 2) ^ 2 -
        2 * δ ^ 2 / (n : ℝ) := by
    rw [hW_v', hW_v, htot_sq, hμL', hμR']
    field_simp [hn_pos.ne']
    ring
  have hBdiv : dumbbellBetweenVar v / (n : ℝ) =
      (1 / 2 : ℝ) * (dumbbellLeftMean v - dumbbellRightMean v) ^ 2 := by
    rw [dumbbellBetweenVar_def]; field_simp [hn_pos.ne']
  rw [hdiff, hBdiv]
  have hnn1 : 0 ≤ 2 * (δ - (dumbbellLeftMean v - dumbbellRightMean v) / 2) ^ 2 := by positivity
  have hnn2 : 0 ≤ 2 * δ ^ 2 / (n : ℝ) := by positivity
  linarith

/-- One-step conditional expectation recursion for within-clique variance on `D_n` (`n ≥ 1`):
`𝔼[W(v(t+1)) | v(t) = v] ≤ (1 - n / (2 |E|)) W(v) + B(v) / (n |E|)`. -/
theorem dumbbellWithinVar_singleStep_expect_le {n : ℕ} (hn : 1 ≤ n) (v : Fin n ⊕ Fin n → ℝ) :
    ((dumbbellGraph n).edgeFinset.card : ℝ)⁻¹ *
        ∑ e : (dumbbellGraph n).edgeFinset, dumbbellWithinVar (avgStep e.1 v) ≤
      (1 - (n : ℝ) / (2 * ((dumbbellGraph n).edgeFinset.card : ℝ))) * dumbbellWithinVar v +
        dumbbellBetweenVar v / ((n : ℝ) * ((dumbbellGraph n).edgeFinset.card : ℝ)) := by
  have hE := dumbbellGraph_edgeFinset_nonempty hn
  have hEpos : (0 : ℝ) < ((dumbbellGraph n).edgeFinset.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let F : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℝ :=
    fun a b ↦ dumbbellWithinVar (avgStep s(a, b) v) - dumbbellWithinVar v
  have hsymm : ∀ a b, F a b = F b a := fun a b ↦ by simp only [F, Sym2.eq_swap]
  have h2 := two_mul_sum_edgeFinset_dumbbellGraph hn F hsymm
  have hleft : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then F (Sum.inl i) (Sum.inl j) else 0) =
      -(n : ℝ) * ∑ i : Fin n, (v (Sum.inl i) - dumbbellLeftMean v) ^ 2 := by
    have hterm : ∀ i j : Fin n,
        (if i ≠ j then F (Sum.inl i) (Sum.inl j) else 0) =
          -(v (Sum.inl i) - v (Sum.inl j)) ^ 2 / 2 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
        exact dumbbellWithinVar_avgStep_left_sub hn hij v
    simp_rw [hterm, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div,
      sum_sq_diff_eq_two_mul_card_mul_var hn]
    rw [dumbbellLeftMean_def]
    ring
  have hright : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then F (Sum.inr i) (Sum.inr j) else 0) =
      -(n : ℝ) * ∑ i : Fin n, (v (Sum.inr i) - dumbbellRightMean v) ^ 2 := by
    have hterm : ∀ i j : Fin n,
        (if i ≠ j then F (Sum.inr i) (Sum.inr j) else 0) =
          -(v (Sum.inr i) - v (Sum.inr j)) ^ 2 / 2 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
        exact dumbbellWithinVar_avgStep_right_sub hn hij v
    simp_rw [hterm, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div,
      sum_sq_diff_eq_two_mul_card_mul_var hn]
    rw [dumbbellRightMean_def]
    ring
  have hbridge := dumbbellWithinVar_avgStep_bridge_le hn v
  have hsum_diff : ∑ e ∈ (dumbbellGraph n).edgeFinset, (dumbbellWithinVar (avgStep e v) -
        dumbbellWithinVar v) ≤
      -((n : ℝ) / 2) * dumbbellWithinVar v + dumbbellBetweenVar v / (n : ℝ) := by
    have hlift : ∑ e ∈ (dumbbellGraph n).edgeFinset,
          (dumbbellWithinVar (avgStep e v) - dumbbellWithinVar v) =
        ∑ e ∈ (dumbbellGraph n).edgeFinset, Sym2.lift ⟨F, hsymm⟩ e := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ a b => rfl
    rw [hlift]
    rw [hleft, hright] at h2
    rw [dumbbellWithinVar_def]
    dsimp only [F] at h2
    linarith
  have hattach : (∑ e : (dumbbellGraph n).edgeFinset, dumbbellWithinVar (avgStep e.1 v)) =
      ∑ e ∈ (dumbbellGraph n).edgeFinset, dumbbellWithinVar (avgStep e v) :=
    Finset.sum_coe_sort (dumbbellGraph n).edgeFinset (fun e ↦ dumbbellWithinVar (avgStep e v))
  rw [hattach]
  have hsub : ∑ e ∈ (dumbbellGraph n).edgeFinset,
        (dumbbellWithinVar (avgStep e v) - dumbbellWithinVar v) =
      (∑ e ∈ (dumbbellGraph n).edgeFinset, dumbbellWithinVar (avgStep e v)) -
        ((dumbbellGraph n).edgeFinset.card : ℝ) * dumbbellWithinVar v := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsum_le : ∑ e ∈ (dumbbellGraph n).edgeFinset, dumbbellWithinVar (avgStep e v) ≤
      (((dumbbellGraph n).edgeFinset.card : ℝ) - (n : ℝ) / 2) * dumbbellWithinVar v +
        dumbbellBetweenVar v / (n : ℝ) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hEpos.le)
  have hrhs : ((dumbbellGraph n).edgeFinset.card : ℝ)⁻¹ *
        ((((dumbbellGraph n).edgeFinset.card : ℝ) - (n : ℝ) / 2) * dumbbellWithinVar v +
          dumbbellBetweenVar v / (n : ℝ)) =
      (1 - (n : ℝ) / (2 * ((dumbbellGraph n).edgeFinset.card : ℝ))) * dumbbellWithinVar v +
        dumbbellBetweenVar v / ((n : ℝ) * ((dumbbellGraph n).edgeFinset.card : ℝ)) := by
    field_simp [hEpos.ne', hn_pos.ne']
  linarith

/-- For any probability vector `v` on `Fin n ⊕ Fin n` (`v ≥ 0`, `∑ v = 1`),
`B(v) ≤ 1 / (2 n)`. -/
lemma dumbbellBetweenVar_le_of_nonneg_sum_one {n : ℕ} (hn : 1 ≤ n) {v : Fin n ⊕ Fin n → ℝ}
    (hnn : ∀ x, 0 ≤ v x) (hsum : ∑ x, v x = 1) :
    dumbbellBetweenVar v ≤ 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_split : (∑ i : Fin n, v (Sum.inl i)) + (∑ i : Fin n, v (Sum.inr i)) = 1 := by
    rwa [Fintype.sum_sum_type] at hsum
  have hL0 : 0 ≤ ∑ i : Fin n, v (Sum.inl i) := Finset.sum_nonneg fun i _ ↦ hnn (Sum.inl i)
  have hR0 : 0 ≤ ∑ i : Fin n, v (Sum.inr i) := Finset.sum_nonneg fun i _ ↦ hnn (Sum.inr i)
  have hL1 : ∑ i : Fin n, v (Sum.inl i) ≤ 1 := by linarith
  have hR1 : ∑ i : Fin n, v (Sum.inr i) ≤ 1 := by linarith
  have hdiff_sq : (dumbbellLeftMean v - dumbbellRightMean v) ^ 2 ≤ ((n : ℝ)⁻¹) ^ 2 := by
    rw [dumbbellLeftMean_def, dumbbellRightMean_def, ← mul_sub, mul_pow]
    have hsq1 : ((∑ i : Fin n, v (Sum.inl i)) - (∑ i : Fin n, v (Sum.inr i))) ^ 2 ≤ 1 := by
      have habs : |(∑ i : Fin n, v (Sum.inl i)) - (∑ i : Fin n, v (Sum.inr i))| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith [sq_abs ((∑ i : Fin n, v (Sum.inl i)) - (∑ i : Fin n, v (Sum.inr i)))]
    nlinarith [sq_nonneg (n : ℝ)⁻¹]
  rw [dumbbellBetweenVar_def]
  have hmul := mul_le_mul_of_nonneg_left hdiff_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
  have hrhs : ((n : ℝ) / 2) * ((n : ℝ)⁻¹) ^ 2 = 1 / (2 * (n : ℝ)) := by
    field_simp [hn_pos.ne']
  linarith

/-- Unrolled expected within-clique variance bound starting from any standard basis corner:
`𝔼[W(v(t))] ≤ (1 - n / (2 |E|))^t + 1 / n³`. -/
theorem expect_dumbbellWithinVar_le {n : ℕ} (hn : 2 ≤ n) (x₀ : Fin n ⊕ Fin n) (t : ℕ) :
    let hE := dumbbellGraph_edgeFinset_nonempty (by omega : 1 ≤ n)
    avgExpect (dumbbellGraph n) hE
        (fun ω ↦ dumbbellWithinVar (avgWalk (dumbbellGraph n) (stdBasis x₀) t ω)) ≤
      (1 - (n : ℝ) / (2 * ((dumbbellGraph n).edgeFinset.card : ℝ))) ^ t + ((n : ℝ) ^ 3)⁻¹ := by
  intro hE
  have _ : Nonempty (Fin n ⊕ Fin n) := ⟨x₀⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hEpos : (0 : ℝ) < ((dumbbellGraph n).edgeFinset.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have hEcard : ((dumbbellGraph n).edgeFinset.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) + 1 := by
    rw [card_edgeFinset_dumbbellGraph (by omega), Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  set r : ℝ := 1 - (n : ℝ) / (2 * ((dumbbellGraph n).edgeFinset.card : ℝ))
  have hr_nn : 0 ≤ r := by
    dsimp only [r]
    have hEge : (n : ℝ) ≤ ((dumbbellGraph n).edgeFinset.card : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [hEcard]; nlinarith
    have : (n : ℝ) / (2 * ((dumbbellGraph n).edgeFinset.card : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hr_le1 : r ≤ 1 := by
    dsimp only [r]; linarith [div_pos hn_pos (by positivity : (0 : ℝ) < 2 *
      ((dumbbellGraph n).edgeFinset.card : ℝ))]
  have hstd_nn : ∀ x, 0 ≤ stdBasis x₀ x := fun x ↦ by
    simp only [stdBasis_apply]; split_ifs <;> norm_num
  have hstd_sum : ∑ x : Fin n ⊕ Fin n, stdBasis x₀ x = 1 := by simp [stdBasis_apply]
  have hW0_le : dumbbellWithinVar (stdBasis x₀) ≤ 1 := by
    have hdecomp := l2NormSq_sub_vecMean_dumbbell_eq (by omega : 1 ≤ n) (stdBasis x₀)
    have hB_nn := dumbbellBetweenVar_nonneg (stdBasis x₀)
    have hl2 : l2NormSq (stdBasis x₀ - vecMean (stdBasis x₀)) ≤ 1 := by
      have h1 := l2NormSq_sub_vecMean_le (stdBasis x₀)
      have h2 : l2NormSq (stdBasis x₀) = 1 := by
        have := l2Norm_sq (stdBasis x₀); rw [l2Norm_stdBasis] at this; linarith
      linarith
    linarith
  suffices hstrong :
      avgExpect (dumbbellGraph n) hE
          (fun ω ↦ dumbbellWithinVar (avgWalk (dumbbellGraph n) (stdBasis x₀) t ω)) ≤
        r ^ t * dumbbellWithinVar (stdBasis x₀) + (1 - r ^ t) * ((n : ℝ) ^ 3)⁻¹ by
    have hpow_le : r ^ t ≤ 1 := pow_le_one₀ hr_nn hr_le1
    have h1 : r ^ t * dumbbellWithinVar (stdBasis x₀) ≤ r ^ t := by
      nlinarith [pow_nonneg hr_nn t]
    have h2 : (1 - r ^ t) * ((n : ℝ) ^ 3)⁻¹ ≤ ((n : ℝ) ^ 3)⁻¹ := by
      have hsub : 1 - r ^ t ≤ 1 := by linarith [pow_nonneg hr_nn t]
      nlinarith [inv_nonneg.mpr (pow_nonneg hn_pos.le 3)]
    linarith
  induction t with
  | zero =>
    rw [avgExpect_state_zero, pow_zero, one_mul, sub_self, zero_mul, add_zero]
  | succ t ih =>
    rw [avgExpect_state_succ_last (dumbbellGraph n) hE (stdBasis x₀) t dumbbellWithinVar]
    have hpt : ∀ σ : Fin t → (dumbbellGraph n).edgeFinset,
        ((dumbbellGraph n).edgeFinset.card : ℝ)⁻¹ *
            ∑ e : (dumbbellGraph n).edgeFinset,
              dumbbellWithinVar (avgStep e.1 (avgWalkFin (dumbbellGraph n) (stdBasis x₀) σ)) ≤
          r * dumbbellWithinVar (avgWalkFin (dumbbellGraph n) (stdBasis x₀) σ) +
            1 / (2 * (n : ℝ) ^ 2 * ((dumbbellGraph n).edgeFinset.card : ℝ)) := by
      intro σ
      let ω : ℕ → (dumbbellGraph n).edgeFinset :=
        fun k ↦ if hk : k < t then σ ⟨k, hk⟩ else ⟨hE.choose, hE.choose_spec⟩
      have hσ : avgWalkFin (dumbbellGraph n) (stdBasis x₀) σ =
          avgWalk (dumbbellGraph n) (stdBasis x₀) t ω := by
        rw [avgWalk_eq_avgWalkFin]; congr 1; funext j; simp [ω, j.isLt]
      have hnn_w : ∀ x, 0 ≤ avgWalkFin (dumbbellGraph n) (stdBasis x₀) σ x := by
        rw [hσ]; exact avgWalk_nonneg (dumbbellGraph n) hstd_nn t ω
      have hsum_w : ∑ x, avgWalkFin (dumbbellGraph n) (stdBasis x₀) σ x = 1 := by
        rw [hσ, sum_avgWalk, hstd_sum]
      have hB_le := dumbbellBetweenVar_le_of_nonneg_sum_one (by omega) hnn_w hsum_w
      have hstep := dumbbellWithinVar_singleStep_expect_le (by omega)
        (avgWalkFin (dumbbellGraph n) (stdBasis x₀) σ)
      have hBdiv : dumbbellBetweenVar (avgWalkFin (dumbbellGraph n) (stdBasis x₀) σ) /
            ((n : ℝ) * ((dumbbellGraph n).edgeFinset.card : ℝ)) ≤
          1 / (2 * (n : ℝ) ^ 2 * ((dumbbellGraph n).edgeFinset.card : ℝ)) := by
        have hdiv := div_le_div_of_nonneg_right hB_le (by positivity : (0 : ℝ) ≤
          (n : ℝ) * ((dumbbellGraph n).edgeFinset.card : ℝ))
        have hrhs : (1 / (2 * (n : ℝ))) / ((n : ℝ) * ((dumbbellGraph n).edgeFinset.card : ℝ)) =
            1 / (2 * (n : ℝ) ^ 2 * ((dumbbellGraph n).edgeFinset.card : ℝ)) := by
          field_simp [hn_pos.ne', hEpos.ne']
        linarith
      linarith
    have hpre := avgExpect_prefix_mono (dumbbellGraph n) hE t hpt
    have hlhs_eq : (fun ω : ℕ → (dumbbellGraph n).edgeFinset ↦
          ((dumbbellGraph n).edgeFinset.card : ℝ)⁻¹ *
            ∑ e : (dumbbellGraph n).edgeFinset,
              dumbbellWithinVar (avgStep e.1
                (avgWalkFin (dumbbellGraph n) (stdBasis x₀) (fun i : Fin t ↦ ω i.val)))) =
        fun ω ↦ ((dumbbellGraph n).edgeFinset.card : ℝ)⁻¹ *
          ∑ e : (dumbbellGraph n).edgeFinset,
            dumbbellWithinVar (avgStep e.1 (avgWalk (dumbbellGraph n) (stdBasis x₀) t ω)) := by
      funext ω; simp only [← avgWalk_eq_avgWalkFin]
    have hrhs_eq : (fun ω : ℕ → (dumbbellGraph n).edgeFinset ↦
          r * dumbbellWithinVar (avgWalkFin (dumbbellGraph n) (stdBasis x₀)
            (fun i : Fin t ↦ ω i.val)) +
          1 / (2 * (n : ℝ) ^ 2 * ((dumbbellGraph n).edgeFinset.card : ℝ))) =
        fun ω ↦ r * dumbbellWithinVar (avgWalk (dumbbellGraph n) (stdBasis x₀) t ω) +
          1 / (2 * (n : ℝ) ^ 2 * ((dumbbellGraph n).edgeFinset.card : ℝ)) := by
      funext ω; simp only [← avgWalk_eq_avgWalkFin]
    rw [hlhs_eq, hrhs_eq] at hpre
    rw [avgExpect_state_add (dumbbellGraph n) hE (stdBasis x₀) t
      (fun w ↦ r * dumbbellWithinVar w)
      (fun _ ↦ 1 / (2 * (n : ℝ) ^ 2 * ((dumbbellGraph n).edgeFinset.card : ℝ))),
      avgExpect_state_smul (dumbbellGraph n) hE (stdBasis x₀) t r dumbbellWithinVar,
      avgExpect_const] at hpre
    have hconst_id : 1 / (2 * (n : ℝ) ^ 2 * ((dumbbellGraph n).edgeFinset.card : ℝ)) =
        (1 - r) * ((n : ℝ) ^ 3)⁻¹ := by
      dsimp only [r]
      field_simp [hn_pos.ne', hEpos.ne']
      ring
    calc avgExpect (dumbbellGraph n) hE (fun ω ↦ ((dumbbellGraph n).edgeFinset.card : ℝ)⁻¹ *
            ∑ e : (dumbbellGraph n).edgeFinset,
              dumbbellWithinVar (avgStep e.1 (avgWalk (dumbbellGraph n) (stdBasis x₀) t ω)))
        ≤ r * avgExpect (dumbbellGraph n) hE
            (fun ω ↦ dumbbellWithinVar (avgWalk (dumbbellGraph n) (stdBasis x₀) t ω)) +
          1 / (2 * (n : ℝ) ^ 2 * ((dumbbellGraph n).edgeFinset.card : ℝ)) := hpre
      _ ≤ r * (r ^ t * dumbbellWithinVar (stdBasis x₀) + (1 - r ^ t) * ((n : ℝ) ^ 3)⁻¹) +
            (1 - r) * ((n : ℝ) ^ 3)⁻¹ := by
          rw [hconst_id]; gcongr
      _ = r ^ (t + 1) * dumbbellWithinVar (stdBasis x₀) + (1 - r ^ (t + 1)) * ((n : ℝ) ^ 3)⁻¹ := by
          ring

/-- Stage 1 on `D_n` (`n ≥ 2`): after `t₁ = ⌈(2 |E| / n) log(n³)⌉₊ = O(n log n)` steps starting
from any corner `stdBasis x₀`, the expected squared `L²` distance drops to at most `1 / n`. -/
theorem expect_l2NormSq_dumbbell_stage1 {n : ℕ} (hn : 2 ≤ n) (x₀ : Fin n ⊕ Fin n) :
    let hE := dumbbellGraph_edgeFinset_nonempty (by omega : 1 ≤ n)
    let t₁ : ℕ :=
      ⌈(2 * ((dumbbellGraph n).edgeFinset.card : ℝ) / (n : ℝ)) * Real.log ((n : ℝ) ^ 3)⌉₊
    avgExpect (dumbbellGraph n) hE
        (fun ω ↦ l2NormSq (avgWalk (dumbbellGraph n) (stdBasis x₀) t₁ ω - vecMean (stdBasis x₀))) ≤
      (n : ℝ)⁻¹ := by
  intro hE t₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hEpos : (0 : ℝ) < ((dumbbellGraph n).edgeFinset.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have hEcard : ((dumbbellGraph n).edgeFinset.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) + 1 := by
    rw [card_edgeFinset_dumbbellGraph (by omega), Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  set r : ℝ := 1 - (n : ℝ) / (2 * ((dumbbellGraph n).edgeFinset.card : ℝ))
  have hr_nn : 0 ≤ r := by
    dsimp only [r]
    have hEge : (n : ℝ) ≤ ((dumbbellGraph n).edgeFinset.card : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [hEcard]; nlinarith
    have : (n : ℝ) / (2 * ((dumbbellGraph n).edgeFinset.card : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hr_pow : r ^ t₁ ≤ ((n : ℝ) ^ 3)⁻¹ := by
    have h1 : r ≤ Real.exp (-((n : ℝ) / (2 * ((dumbbellGraph n).edgeFinset.card : ℝ)))) := by
      dsimp only [r]
      linarith [Real.add_one_le_exp (-((n : ℝ) / (2 * ((dumbbellGraph n).edgeFinset.card : ℝ))))]
    have ht₁_ge : (2 * ((dumbbellGraph n).edgeFinset.card : ℝ) / (n : ℝ)) *
        Real.log ((n : ℝ) ^ 3) ≤ (t₁ : ℝ) := Nat.le_ceil _
    have harg : (t₁ : ℝ) * (-((n : ℝ) / (2 * ((dumbbellGraph n).edgeFinset.card : ℝ)))) ≤
        -Real.log ((n : ℝ) ^ 3) := by
      have hfac : (0 : ℝ) < (n : ℝ) / (2 * ((dumbbellGraph n).edgeFinset.card : ℝ)) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_right ht₁_ge hfac.le
      have hsimp : (2 * ((dumbbellGraph n).edgeFinset.card : ℝ) / (n : ℝ)) *
            Real.log ((n : ℝ) ^ 3) *
            ((n : ℝ) / (2 * ((dumbbellGraph n).edgeFinset.card : ℝ))) =
          Real.log ((n : ℝ) ^ 3) := by field_simp [hn_pos.ne', hEpos.ne']
      linarith
    calc r ^ t₁
        ≤ (Real.exp (-((n : ℝ) / (2 * ((dumbbellGraph n).edgeFinset.card : ℝ))))) ^ t₁ :=
          pow_le_pow_left₀ hr_nn h1 t₁
      _ = Real.exp ((t₁ : ℝ) * (-((n : ℝ) / (2 * ((dumbbellGraph n).edgeFinset.card : ℝ))))) :=
          (Real.exp_nat_mul _ t₁).symm
      _ ≤ Real.exp (-Real.log ((n : ℝ) ^ 3)) := Real.exp_le_exp.mpr harg
      _ = ((n : ℝ) ^ 3)⁻¹ := by rw [Real.exp_neg, Real.exp_log (pow_pos hn_pos 3)]
  have hW_le : avgExpect (dumbbellGraph n) hE
      (fun ω ↦ dumbbellWithinVar (avgWalk (dumbbellGraph n) (stdBasis x₀) t₁ ω)) ≤
      2 * ((n : ℝ) ^ 3)⁻¹ := by
    have h := expect_dumbbellWithinVar_le hn x₀ t₁
    linarith
  have hstd_nn : ∀ x, 0 ≤ stdBasis x₀ x := fun x ↦ by
    simp only [stdBasis_apply]; split_ifs <;> norm_num
  have hstd_sum : ∑ x : Fin n ⊕ Fin n, stdBasis x₀ x = 1 := by simp [stdBasis_apply]
  have hB_le : avgExpect (dumbbellGraph n) hE
      (fun ω ↦ dumbbellBetweenVar (avgWalk (dumbbellGraph n) (stdBasis x₀) t₁ ω)) ≤
      1 / (2 * (n : ℝ)) := by
    have hpt : ∀ σ : Fin t₁ → (dumbbellGraph n).edgeFinset,
        dumbbellBetweenVar (avgWalkFin (dumbbellGraph n) (stdBasis x₀) σ) ≤ 1 / (2 * (n : ℝ)) := by
      intro σ
      let ω : ℕ → (dumbbellGraph n).edgeFinset :=
        fun k ↦ if hk : k < t₁ then σ ⟨k, hk⟩ else ⟨hE.choose, hE.choose_spec⟩
      have hσ : avgWalkFin (dumbbellGraph n) (stdBasis x₀) σ =
          avgWalk (dumbbellGraph n) (stdBasis x₀) t₁ ω := by
        rw [avgWalk_eq_avgWalkFin]; congr 1; funext j; simp [ω, j.isLt]
      rw [hσ]
      exact dumbbellBetweenVar_le_of_nonneg_sum_one (by omega)
        (avgWalk_nonneg (dumbbellGraph n) hstd_nn t₁ ω)
        (by rw [sum_avgWalk, hstd_sum])
    have hpre := avgExpect_prefix_mono (dumbbellGraph n) hE t₁ hpt
    have hlhs : (fun ω : ℕ → (dumbbellGraph n).edgeFinset ↦
          dumbbellBetweenVar (avgWalkFin (dumbbellGraph n) (stdBasis x₀)
            (fun i : Fin t₁ ↦ ω i.val))) =
        fun ω ↦ dumbbellBetweenVar (avgWalk (dumbbellGraph n) (stdBasis x₀) t₁ ω) := by
      funext ω; rw [← avgWalk_eq_avgWalkFin]
    rw [hlhs, avgExpect_const] at hpre
    exact hpre
  have hsplit : avgExpect (dumbbellGraph n) hE
        (fun ω ↦ l2NormSq (avgWalk (dumbbellGraph n) (stdBasis x₀) t₁ ω - vecMean (stdBasis x₀))) =
      avgExpect (dumbbellGraph n) hE
        (fun ω ↦ dumbbellWithinVar (avgWalk (dumbbellGraph n) (stdBasis x₀) t₁ ω)) +
      avgExpect (dumbbellGraph n) hE
        (fun ω ↦ dumbbellBetweenVar (avgWalk (dumbbellGraph n) (stdBasis x₀) t₁ ω)) := by
    have hpt : (fun ω ↦ l2NormSq (avgWalk (dumbbellGraph n) (stdBasis x₀) t₁ ω -
          vecMean (stdBasis x₀))) =
        fun ω ↦ dumbbellWithinVar (avgWalk (dumbbellGraph n) (stdBasis x₀) t₁ ω) +
          dumbbellBetweenVar (avgWalk (dumbbellGraph n) (stdBasis x₀) t₁ ω) := by
      funext ω
      rw [← vecMean_avgWalk (dumbbellGraph n) (stdBasis x₀) t₁ ω]
      exact l2NormSq_sub_vecMean_dumbbell_eq (by omega) _
    rw [hpt]
    exact avgExpect_state_add (dumbbellGraph n) hE (stdBasis x₀) t₁ dumbbellWithinVar
      dumbbellBetweenVar
  have hcomb : 2 * ((n : ℝ) ^ 3)⁻¹ + 1 / (2 * (n : ℝ)) ≤ (n : ℝ)⁻¹ := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hinv : 2 * ((n : ℝ) ^ 3)⁻¹ ≤ 1 / (2 * (n : ℝ)) := by
      rw [mul_inv_le_iff₀ (pow_pos hn_pos 3)]
      have : 1 / (2 * (n : ℝ)) * (n : ℝ) ^ 3 = (n : ℝ) ^ 2 / 2 := by field_simp [hn_pos.ne']
      linarith
    have hhalf : 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = (n : ℝ)⁻¹ := by
      field_simp [hn_pos.ne']; ring
    linarith
  linarith

/-- Stage 2 on `D_n` (`n ≥ 2`): after `t₁ + t₂` steps starting from any corner `stdBasis x₀`,
the expected `L¹` distance to the mean is at most `ε`. -/
theorem expect_l1Norm_dumbbell_stage2 {n : ℕ} (hn : 2 ≤ n) (x₀ : Fin n ⊕ Fin n)
    {ε : ℝ} (hε : 0 < ε) :
    let hE := dumbbellGraph_edgeFinset_nonempty (by omega : 1 ≤ n)
    let t₁ : ℕ :=
      ⌈(2 * ((dumbbellGraph n).edgeFinset.card : ℝ) / (n : ℝ)) * Real.log ((n : ℝ) ^ 3)⌉₊
    let t₂ : ℕ :=
      ⌈4 * gammaParam (dumbbellGraph n) * Real.log (Real.sqrt 2 * ε⁻¹)⌉₊
    avgExpect (dumbbellGraph n) hE
        (fun ω ↦ l1Norm (avgWalk (dumbbellGraph n) (stdBasis x₀) (t₁ + t₂) ω -
          vecMean (stdBasis x₀))) ≤ ε := by
  intro hE t₁ t₂
  have _ : Nontrivial (Fin n ⊕ Fin n) :=
    ⟨⟨Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩, by simp⟩⟩
  have hconn : (dumbbellGraph n).Connected := dumbbellGraph_connected (by omega)
  have hg : 0 < gammaParam (dumbbellGraph n) := gammaParam_pos hconn
  have hg1 : 1 ≤ 2 * gammaParam (dumbbellGraph n) := one_le_two_mul_gammaParam hconn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrate0 : 0 ≤ 1 - (2 * gammaParam (dumbbellGraph n))⁻¹ := by
    have : (2 * gammaParam (dumbbellGraph n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg1
    linarith
  have hl2_split : avgExpect (dumbbellGraph n) hE
        (fun ω ↦ l2NormSq (avgWalk (dumbbellGraph n) (stdBasis x₀) (t₁ + t₂) ω -
          vecMean (stdBasis x₀))) ≤
      (1 - (2 * gammaParam (dumbbellGraph n))⁻¹) ^ t₂ * (n : ℝ)⁻¹ := by
    rw [avgExpect_state_split (dumbbellGraph n) hE (stdBasis x₀) t₁ t₂
      (fun u ↦ l2NormSq (u - vecMean (stdBasis x₀)))]
    have hpt : ∀ σ : Fin t₁ → (dumbbellGraph n).edgeFinset,
        avgExpect (dumbbellGraph n) hE
            (fun ω' ↦ l2NormSq (avgWalk (dumbbellGraph n)
              (avgWalkFin (dumbbellGraph n) (stdBasis x₀) σ) t₂ ω' - vecMean (stdBasis x₀))) ≤
          (1 - (2 * gammaParam (dumbbellGraph n))⁻¹) ^ t₂ *
            l2NormSq (avgWalkFin (dumbbellGraph n) (stdBasis x₀) σ - vecMean (stdBasis x₀)) := by
      intro σ
      let ω : ℕ → (dumbbellGraph n).edgeFinset :=
        fun k ↦ if hk : k < t₁ then σ ⟨k, hk⟩ else ⟨hE.choose, hE.choose_spec⟩
      have hσ : avgWalkFin (dumbbellGraph n) (stdBasis x₀) σ =
          avgWalk (dumbbellGraph n) (stdBasis x₀) t₁ ω := by
        rw [avgWalk_eq_avgWalkFin]; congr 1; funext j; simp [ω, j.isLt]
      have hmean : vecMean (avgWalkFin (dumbbellGraph n) (stdBasis x₀) σ) =
          vecMean (stdBasis x₀) := by rw [hσ, vecMean_avgWalk]
      rw [← hmean]
      exact expect_l2NormSq_sub_vecMean_le hconn hE _ t₂
    have hpre := avgExpect_prefix_mono (dumbbellGraph n) hE t₁ hpt
    have hlhs : (fun ω : ℕ → (dumbbellGraph n).edgeFinset ↦
          avgExpect (dumbbellGraph n) hE (fun ω' ↦ l2NormSq (avgWalk (dumbbellGraph n)
            (avgWalkFin (dumbbellGraph n) (stdBasis x₀) (fun i : Fin t₁ ↦ ω i.val)) t₂ ω' -
              vecMean (stdBasis x₀)))) =
        fun ω ↦ avgExpect (dumbbellGraph n) hE (fun ω' ↦ l2NormSq (avgWalk (dumbbellGraph n)
          (avgWalk (dumbbellGraph n) (stdBasis x₀) t₁ ω) t₂ ω' - vecMean (stdBasis x₀))) := by
      funext ω; simp only [← avgWalk_eq_avgWalkFin]
    have hrhs : (fun ω : ℕ → (dumbbellGraph n).edgeFinset ↦
          (1 - (2 * gammaParam (dumbbellGraph n))⁻¹) ^ t₂ *
            l2NormSq (avgWalkFin (dumbbellGraph n) (stdBasis x₀) (fun i : Fin t₁ ↦ ω i.val) -
              vecMean (stdBasis x₀))) =
        fun ω ↦ (1 - (2 * gammaParam (dumbbellGraph n))⁻¹) ^ t₂ *
          l2NormSq (avgWalk (dumbbellGraph n) (stdBasis x₀) t₁ ω - vecMean (stdBasis x₀)) := by
      funext ω; simp only [← avgWalk_eq_avgWalkFin]
    rw [hlhs, hrhs] at hpre
    rw [avgExpect_state_smul (dumbbellGraph n) hE (stdBasis x₀) t₁ _
      (fun u ↦ l2NormSq (u - vecMean (stdBasis x₀)))] at hpre
    exact hpre.trans (mul_le_mul_of_nonneg_left (expect_l2NormSq_dumbbell_stage1 hn x₀)
      (pow_nonneg hrate0 t₂))
  have hcard : (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * (n : ℝ) := by
    rw [Fintype.card_sum, Fintype.card_fin]; push_cast; ring
  have hsqrt_cancel : Real.sqrt (2 * (n : ℝ)) *
      Real.sqrt ((1 - (2 * gammaParam (dumbbellGraph n))⁻¹) ^ t₂ * (n : ℝ)⁻¹) =
      Real.sqrt 2 * (1 - (2 * gammaParam (dumbbellGraph n))⁻¹) ^ ((t₂ : ℝ) / 2) := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))]
    have hrew : 2 * (n : ℝ) * ((1 - (2 * gammaParam (dumbbellGraph n))⁻¹) ^ t₂ * (n : ℝ)⁻¹) =
        2 * (1 - (2 * gammaParam (dumbbellGraph n))⁻¹) ^ t₂ := by field_simp [hn_pos.ne']
    have hsq2 : Real.sqrt ((1 - (2 * gammaParam (dumbbellGraph n))⁻¹) ^ t₂) =
        (1 - (2 * gammaParam (dumbbellGraph n))⁻¹) ^ ((t₂ : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hrate0]
      congr 1; ring
    rw [hrew, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hsq2]
  have hpow_exp : (1 - (2 * gammaParam (dumbbellGraph n))⁻¹) ^ ((t₂ : ℝ) / 2) ≤
      Real.exp (-(t₂ : ℝ) / (4 * gammaParam (dumbbellGraph n))) := by
    have h1 : 1 - (2 * gammaParam (dumbbellGraph n))⁻¹ ≤
        Real.exp (-(2 * gammaParam (dumbbellGraph n))⁻¹) := by
      linarith [Real.add_one_le_exp (-(2 * gammaParam (dumbbellGraph n))⁻¹)]
    calc (1 - (2 * gammaParam (dumbbellGraph n))⁻¹) ^ ((t₂ : ℝ) / 2)
        ≤ (Real.exp (-(2 * gammaParam (dumbbellGraph n))⁻¹)) ^ ((t₂ : ℝ) / 2) :=
          Real.rpow_le_rpow hrate0 h1 (by positivity)
      _ = Real.exp (-(2 * gammaParam (dumbbellGraph n))⁻¹ * ((t₂ : ℝ) / 2)) :=
          (Real.exp_mul _ _).symm
      _ = Real.exp (-(t₂ : ℝ) / (4 * gammaParam (dumbbellGraph n))) := by
          congr 1; field_simp [hg.ne']; ring
  have hexp_le : Real.sqrt 2 * Real.exp (-(t₂ : ℝ) / (4 * gammaParam (dumbbellGraph n))) ≤ ε := by
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have ht₂_ge : 4 * gammaParam (dumbbellGraph n) * Real.log (Real.sqrt 2 * ε⁻¹) ≤ (t₂ : ℝ) :=
      Nat.le_ceil _
    have harg : -(t₂ : ℝ) / (4 * gammaParam (dumbbellGraph n)) ≤ Real.log (ε / Real.sqrt 2) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * gammaParam (dumbbellGraph n))]
      have hinv : Real.log (Real.sqrt 2 * ε⁻¹) = -Real.log (ε / Real.sqrt 2) := by
        rw [← Real.log_inv]; congr 1; field_simp [hε.ne', hs2.ne']
      nlinarith
    calc Real.sqrt 2 * Real.exp (-(t₂ : ℝ) / (4 * gammaParam (dumbbellGraph n)))
        ≤ Real.sqrt 2 * Real.exp (Real.log (ε / Real.sqrt 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hs2.le
      _ = ε := by rw [Real.exp_log (div_pos hε hs2)]; field_simp [hs2.ne']
  calc avgExpect (dumbbellGraph n) hE
          (fun ω ↦ l1Norm (avgWalk (dumbbellGraph n) (stdBasis x₀) (t₁ + t₂) ω -
            vecMean (stdBasis x₀)))
      ≤ avgExpect (dumbbellGraph n) hE
          (fun ω ↦ Real.sqrt (Fintype.card (Fin n ⊕ Fin n) : ℝ) *
            l2Norm (avgWalk (dumbbellGraph n) (stdBasis x₀) (t₁ + t₂) ω - vecMean (stdBasis x₀))) :=
        avgExpect_state_mono (dumbbellGraph n) hE (stdBasis x₀) (t₁ + t₂)
          fun u ↦ l1Norm_le_sqrt_card_mul_l2Norm (u - vecMean (stdBasis x₀))
    _ = Real.sqrt (2 * (n : ℝ)) * avgExpect (dumbbellGraph n) hE
          (fun ω ↦ l2Norm (avgWalk (dumbbellGraph n) (stdBasis x₀) (t₁ + t₂) ω -
            vecMean (stdBasis x₀))) := by
        rw [avgExpect_state_smul (dumbbellGraph n) hE (stdBasis x₀) (t₁ + t₂)
          (Real.sqrt (Fintype.card (Fin n ⊕ Fin n) : ℝ))
          (fun u ↦ l2Norm (u - vecMean (stdBasis x₀))), hcard]
    _ ≤ Real.sqrt (2 * (n : ℝ)) * Real.sqrt (avgExpect (dumbbellGraph n) hE
          (fun ω ↦ l2NormSq (avgWalk (dumbbellGraph n) (stdBasis x₀) (t₁ + t₂) ω -
            vecMean (stdBasis x₀)))) :=
        mul_le_mul_of_nonneg_left
          (avgExpect_l2Norm_le_sqrt_avgExpect_l2NormSq (dumbbellGraph n) hE (stdBasis x₀) (t₁ + t₂))
          (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (2 * (n : ℝ)) *
          Real.sqrt ((1 - (2 * gammaParam (dumbbellGraph n))⁻¹) ^ t₂ * (n : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl2_split) (Real.sqrt_nonneg _)
    _ = Real.sqrt 2 * (1 - (2 * gammaParam (dumbbellGraph n))⁻¹) ^ ((t₂ : ℝ) / 2) := hsqrt_cancel
    _ ≤ Real.sqrt 2 * Real.exp (-(t₂ : ℝ) / (4 * gammaParam (dumbbellGraph n))) :=
        mul_le_mul_of_nonneg_left hpow_exp (Real.sqrt_nonneg _)
    _ ≤ ε := hexp_le

/-- Explicit finite-`n` `L¹` mixing-time lower and upper bounds for the dumbbell graph `D_n`
(`n ≥ 2`, `ε > 0`). -/
theorem dumbbell_mixingTimeL1_bounds {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let hE := dumbbellGraph_edgeFinset_nonempty (by omega : 1 ≤ n)
    ((n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) + 1) - 1) * Real.log ε⁻¹ ≤
        (mixingTimeL1 (dumbbellGraph n) hE ε : ℝ) ∧
      mixingTimeL1 (dumbbellGraph n) hE ε ≤
        ⌈(2 * ((n : ℝ) * ((n : ℝ) - 1) + 1) / (n : ℝ)) * Real.log ((n : ℝ) ^ 3)⌉₊ +
        ⌈4 * gammaParam (dumbbellGraph n) * Real.log (Real.sqrt 2 * ε⁻¹)⌉₊ := by
  intro hE
  have _ : Nontrivial (Fin n ⊕ Fin n) :=
    ⟨⟨Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩, by simp⟩⟩
  have hconn : (dumbbellGraph n).Connected := dumbbellGraph_connected (by omega)
  have hcard : ((dumbbellGraph n).edgeFinset.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) + 1 := by
    rw [card_edgeFinset_dumbbellGraph (by omega), Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  constructor
  · have hlb := (mixingTimeL1_bounds hconn hE hε).1
    have hgam := (gammaParam_dumbbellGraph_bounds hn).1
    by_cases hlog : Real.log ε⁻¹ ≤ 0
    · have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hfac : 0 ≤ (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) + 1) - 1 := by nlinarith
      exact (mul_nonpos_of_nonneg_of_nonpos hfac hlog).trans (Nat.cast_nonneg _)
    · push Not at hlog
      have hcoef : (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) + 1) - 1 ≤
          2 * gammaParam (dumbbellGraph n) - 1 := by linarith
      exact (mul_le_mul_of_nonneg_right hcoef hlog.le).trans hlb
  · rw [mixingTimeL1_eq_sInf_corners, ← hcard]
    exact Nat.sInf_le fun x₀ ↦ expect_l1Norm_dumbbell_stage2 hn x₀ hε

/-- Theorem `thm: dumbbell`: for every `0 < ε < 1`, the `L¹` mixing time of the dumbbell graph
`D_n` is `Θ_ε(n³)` uniformly for all `n ≥ 2`. -/
theorem dumbbell_mixingTimeL1_theta {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n),
      let hE := dumbbellGraph_edgeFinset_nonempty (by omega : 1 ≤ n)
      c * (n : ℝ) ^ 3 ≤ (mixingTimeL1 (dumbbellGraph n) hE ε : ℝ) ∧
        (mixingTimeL1 (dumbbellGraph n) hE ε : ℝ) ≤ C * (n : ℝ) ^ 3 := by
  have hlog_pos : 0 < Real.log ε⁻¹ := Real.log_pos (one_lt_inv₀ hε0 |>.mpr hε1)
  have hs2_gt : 1 < Real.sqrt 2 * ε⁻¹ := by
    have hs2 : 1 < Real.sqrt 2 := by
      rw [Real.lt_sqrt zero_le_one]; norm_num
    have hinv : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
    nlinarith
  have hlog2_pos : 0 < Real.log (Real.sqrt 2 * ε⁻¹) := Real.log_pos hs2_gt
  refine ⟨Real.log ε⁻¹ / 2, 5 + 6 * Real.log (Real.sqrt 2 * ε⁻¹),
    by positivity, by positivity, ?_⟩
  intro n hn hE
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_ge : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn3_ge : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
  obtain ⟨hlb, hub⟩ := dumbbell_mixingTimeL1_bounds hn hε0
  constructor
  · have hcube : (n : ℝ) ^ 3 * (1 / 2 : ℝ) ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
      have : 0 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 2) := by positivity
      linarith
    have hpoly : (n : ℝ) ^ 3 / 2 ≤ (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) + 1) - 1 := by
      have hid : (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) + 1) - 1 =
          (n : ℝ) ^ 2 * ((n : ℝ) - 1) + ((n : ℝ) - 1) := by ring
      linarith
    calc Real.log ε⁻¹ / 2 * (n : ℝ) ^ 3 = (n : ℝ) ^ 3 / 2 * Real.log ε⁻¹ := by ring
      _ ≤ ((n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) + 1) - 1) * Real.log ε⁻¹ :=
          mul_le_mul_of_nonneg_right hpoly hlog_pos.le
      _ ≤ (mixingTimeL1 (dumbbellGraph n) hE ε : ℝ) := hlb
  · have hub_r : (mixingTimeL1 (dumbbellGraph n) hE ε : ℝ) ≤
        ((⌈(2 * ((n : ℝ) * ((n : ℝ) - 1) + 1) / (n : ℝ)) * Real.log ((n : ℝ) ^ 3)⌉₊ : ℕ) : ℝ) +
        ((⌈4 * gammaParam (dumbbellGraph n) * Real.log (Real.sqrt 2 * ε⁻¹)⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast hub
    have hlog_n : Real.log ((n : ℝ) ^ 3) ≤ 3 * (n : ℝ) := by
      rw [Real.log_pow]
      have hln : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
      push_cast; linarith
    have hnm1_nn : 0 ≤ (n : ℝ) - 1 := by linarith
    have ht1_arg_nn : 0 ≤ (2 * ((n : ℝ) * ((n : ℝ) - 1) + 1) / (n : ℝ)) * Real.log ((n : ℝ) ^ 3) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have ht1_arg_le : (2 * ((n : ℝ) * ((n : ℝ) - 1) + 1) / (n : ℝ)) * Real.log ((n : ℝ) ^ 3) ≤
        3 * (n : ℝ) ^ 3 := by
      have hfac : 2 * ((n : ℝ) * ((n : ℝ) - 1) + 1) / (n : ℝ) ≤ 2 * (n : ℝ) := by
        rw [div_le_iff₀ hn_pos]; nlinarith
      have hsq_cube : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 2 := by nlinarith
      calc (2 * ((n : ℝ) * ((n : ℝ) - 1) + 1) / (n : ℝ)) * Real.log ((n : ℝ) ^ 3)
          ≤ (2 * (n : ℝ)) * (3 * (n : ℝ)) :=
            mul_le_mul hfac hlog_n (Real.log_nonneg (by linarith)) (by positivity)
        _ = 6 * (n : ℝ) ^ 2 := by ring
        _ ≤ 3 * (n : ℝ) ^ 3 := by linarith
    have ht1_le : ((⌈(2 * ((n : ℝ) * ((n : ℝ) - 1) + 1) / (n : ℝ)) *
          Real.log ((n : ℝ) ^ 3)⌉₊ : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ 3 := by
      have hlt := Nat.ceil_lt_add_one ht1_arg_nn
      linarith
    have hgam_ub : gammaParam (dumbbellGraph n) ≤ 3 / 2 * (n : ℝ) ^ 3 := by
      have h := (gammaParam_dumbbellGraph_bounds hn).2
      have hle : (n : ℝ) * ((n : ℝ) - 1) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
      have hmul : 3 * (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) + 1) / 2 ≤
          3 * (n : ℝ) * (n : ℝ) ^ 2 / 2 := by gcongr
      linarith [show 3 * (n : ℝ) * (n : ℝ) ^ 2 / 2 = 3 / 2 * (n : ℝ) ^ 3 by ring]
    have ht2_arg_nn : 0 ≤ 4 * gammaParam (dumbbellGraph n) * Real.log (Real.sqrt 2 * ε⁻¹) := by
      have hgam_pos : 0 < gammaParam (dumbbellGraph n) := by
        have := (gammaParam_dumbbellGraph_bounds hn).1; nlinarith
      positivity
    have ht2_arg_le : 4 * gammaParam (dumbbellGraph n) * Real.log (Real.sqrt 2 * ε⁻¹) ≤
        6 * Real.log (Real.sqrt 2 * ε⁻¹) * (n : ℝ) ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hgam_ub (by norm_num : (0 : ℝ) ≤ 4)) hlog2_pos.le
      linarith [show 4 * (3 / 2 * (n : ℝ) ^ 3) * Real.log (Real.sqrt 2 * ε⁻¹) =
        6 * Real.log (Real.sqrt 2 * ε⁻¹) * (n : ℝ) ^ 3 by ring]
    have ht2_le : ((⌈4 * gammaParam (dumbbellGraph n) * Real.log (Real.sqrt 2 * ε⁻¹)⌉₊ : ℕ) : ℝ) ≤
        (1 + 6 * Real.log (Real.sqrt 2 * ε⁻¹)) * (n : ℝ) ^ 3 := by
      have hlt := Nat.ceil_lt_add_one ht2_arg_nn
      linarith [show (1 + 6 * Real.log (Real.sqrt 2 * ε⁻¹)) * (n : ℝ) ^ 3 =
        (n : ℝ) ^ 3 + 6 * Real.log (Real.sqrt 2 * ε⁻¹) * (n : ℝ) ^ 3 by ring]
    linarith [show (5 + 6 * Real.log (Real.sqrt 2 * ε⁻¹)) * (n : ℝ) ^ 3 =
      4 * (n : ℝ) ^ 3 + (1 + 6 * Real.log (Real.sqrt 2 * ε⁻¹)) * (n : ℝ) ^ 3 by ring]

end

end Papers.arxiv_2205_04535
