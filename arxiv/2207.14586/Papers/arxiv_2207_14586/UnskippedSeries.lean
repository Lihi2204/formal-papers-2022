module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Waldron, "Bijective Approaches for
   Schmidt-Type Theorems", arXiv:2207.14586, https://arxiv.org/abs/2207.14586. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14586.MainTheorem

/-!
# Unskipped-Weight Generating Function Specialization

Cone-supported $(s \mapsto q, q \mapsto q^{-1})$ specialization and the unskipped-weight
generating function identity for Hunter Waldron, *Bijective Approaches for Schmidt-Type Theorems*
(`arXiv:2207.14586v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2207.14586».unskipped_corollary_mul_eq_one`,
  `Papers.«arxiv-2207.14586».unskipped_corollary_eq_invOfUnit`,
  `Papers.«arxiv-2207.14586».unskipped_corollary_witness`: specialization $s \mapsto q$,
  $q \mapsto q^{-1}$ counting unskipped row sums for $2 \le t$ and $1 \le r$.
- `Papers.«arxiv-2207.14586».unskipped_corollary_t_one_not_summable`: counterexample at
  $t = 1, r = 2$ showing why $2 \le t$ is required for summability.

## Source correspondence

- `arXiv:2207.14586v1`, Section 1 (lines 308–319, Corollary 1.11 specializing $F_r(s, q, z)$
  from Section 4).

## Formalization notes

- Section 1 (`final_draft.tex`, line 240; Corollary 1.11, lines 312–319): under the standing
  assumption $t \ge 1, r \ge 1$, Corollary 1.11 omits $t \ge 2$. At $t = 1, r = 2$, every column
  diagram $(1^{m+1})$ has first part $1$ and unskipped weight $1$, so the left-hand series fails
  to be summable (`unskipped_corollary_t_one_not_summable`). See `README.md`.
-/

public section

namespace Papers.arxiv_2207_14586

open scoped BigOperators Finset
open _root_.MvPowerSeries _root_.MvPowerSeries.WithPiTopology

/-! ### Power series truncation helpers -/

private lemma coeff_mul_congr_of_le {σ R : Type*} [CommSemiring R]
    {f₁ f₂ g₁ g₂ : _root_.MvPowerSeries σ R} {d : σ →₀ ℕ}
    (hf : ∀ e ≤ d, coeff e f₁ = coeff e f₂) (hg : ∀ e ≤ d, coeff e g₁ = coeff e g₂) :
    coeff d (f₁ * g₁) = coeff d (f₂ * g₂) := by
  classical
  rw [coeff_mul, coeff_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hle := (Finset.mem_antidiagonal.mp hp).le
  rw [hf p.1 ((le_add_right le_rfl).trans hle), hg p.2 ((le_add_left le_rfl).trans hle)]
private lemma coeff_tprod_eq_range_of_lt {σ R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {g : ℕ → _root_.MvPowerSeries σ R} (i : σ)
    (hg : ∀ (e : σ →₀ ℕ) (n : ℕ), e i < n → coeff e (g n - 1) = 0)
    {d e : σ →₀ ℕ} (he : e ≤ d) {K : ℕ} (hK : d i < K) :
    coeff e (∏' n, g n) = coeff e (∏ n ∈ Finset.range K, g n) :=
  MvPowerSeries.coeff_tprod_of_coeff_eventually_zero
    (fun e' ↦ ⟨e' i + 1, fun _ hn ↦ hg e' _ (by omega)⟩) (K := K)
    fun e' he' n hn ↦ hg e' n (by have := (he'.trans he) i; omega)
private lemma coeff_mul_X_pow_eq_zero_of_lt {σ R : Type*} [CommSemiring R]
    (g : _root_.MvPowerSeries σ R) (i : σ) {e : σ →₀ ℕ} {k : ℕ} (hk : e i < k) :
    coeff e (g * (X i) ^ k) = 0 := by
  classical
  rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp2 : p.2 i ≤ e i := by
    have : p.1 i + p.2 i = e i := by rw [← Finsupp.add_apply, Finset.mem_antidiagonal.mp hp]
    omega
  rw [X_pow_eq, coeff_monomial, ite_eq_right_iff.mpr, mul_zero]
  intro heq; rw [heq] at hp2; simp at hp2; omega
private lemma coeff_qPochhammer_sub_one_eq_zero_of_lt {σ R : Type*} [CommRing R]
    {u s : _root_.MvPowerSeries σ R} {e : σ →₀ ℕ}
    (hu : ∀ (P : _root_.MvPowerSeries σ R) (k : ℕ), coeff e (P * (u * s ^ k)) = 0) :
    ∀ m : ℕ, coeff e (QAnalogue.qPochhammer u s m - 1) = 0
  | 0 => by simp
  | m + 1 => by
    rw [show QAnalogue.qPochhammer u s (m + 1) - 1 =
      (QAnalogue.qPochhammer u s m - 1) - QAnalogue.qPochhammer u s m * (u * s ^ m) from by
        rw [QAnalogue.qPochhammer_succ_right]; ring,
      map_sub, coeff_qPochhammer_sub_one_eq_zero_of_lt hu m, hu _ m, sub_zero]

/-! ### Cone-supported specialization and unskipped-weight generating function -/

private def cone (d : Fin 3 →₀ ℕ) : Prop := d 2 ≤ d 1 ∧ 2 * d 2 ≤ d 1 + d 0
private noncomputable def liftIdx (e : Fin 2 →₀ ℕ) (b : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1 + b) + Finsupp.single 2 b
private noncomputable def projIdx (d : Fin 3 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1 - d 2)
private lemma cone_zero : cone 0 := by simp [cone]
private lemma cone_add {d₁ d₂ : Fin 3 →₀ ℕ} (h₁ : cone d₁) (h₂ : cone d₂) : cone (d₁ + d₂) := by
  simp only [cone, Finsupp.add_apply] at h₁ h₂ ⊢; omega
private lemma liftIdx_add (e₁ e₂ : Fin 2 →₀ ℕ) (b₁ b₂ : ℕ) :
    liftIdx (e₁ + e₂) (b₁ + b₂) = liftIdx e₁ b₁ + liftIdx e₂ b₂ := by
  ext i; fin_cases i <;> [simp [liftIdx]; (simp [liftIdx]; omega); simp [liftIdx]]
private lemma projIdx_liftIdx (e : Fin 2 →₀ ℕ) (b : ℕ) : projIdx (liftIdx e b) = e := by
  ext i; fin_cases i <;> simp [projIdx, liftIdx]
private lemma liftIdx_apply_two (e : Fin 2 →₀ ℕ) (b : ℕ) : liftIdx e b 2 = b := by simp [liftIdx]
private lemma cone_liftIdx_iff (e : Fin 2 →₀ ℕ) (b : ℕ) : cone (liftIdx e b) ↔ b ≤ e 0 + e 1 := by
  simp [cone, liftIdx]; omega
private lemma liftIdx_projIdx_of_cone {d : Fin 3 →₀ ℕ} (hd : cone d) :
    liftIdx (projIdx d) (d 2) = d := by
  have := hd.1; ext i; fin_cases i <;> simp [liftIdx, projIdx, Nat.sub_add_cancel this]
private lemma two_le_projIdx_of_cone {d : Fin 3 →₀ ℕ} (hd : cone d) :
    d 2 ≤ projIdx d 0 + projIdx d 1 := by
  rw [← cone_liftIdx_iff, liftIdx_projIdx_of_cone hd]; exact hd
private lemma projIdx_add_of_cone {d₁ d₂ : Fin 3 →₀ ℕ} (h₁ : cone d₁) (h₂ : cone d₂) :
    projIdx (d₁ + d₂) = projIdx d₁ + projIdx d₂ := by
  have hsub : d₁ 1 + d₂ 1 - (d₁ 2 + d₂ 2) = (d₁ 1 - d₁ 2) + (d₂ 1 - d₂ 2) := by
    have := h₁.1; have := h₂.1; omega
  ext i; fin_cases i <;> simp [projIdx, hsub]
private def IsConeSupported {R : Type*} [Semiring R] (f : _root_.MvPowerSeries (Fin 3) R) : Prop :=
  ∀ d, coeff d f ≠ 0 → cone d
private noncomputable def specializeSQ {R : Type*} [CommSemiring R]
    (f : _root_.MvPowerSeries (Fin 3) R) : _root_.MvPowerSeries (Fin 2) R :=
  fun e ↦ ∑ b ∈ Finset.range (e 0 + e 1 + 1), coeff (liftIdx e b) f
private lemma coeff_specializeSQ {R : Type*} [CommSemiring R]
    (f : _root_.MvPowerSeries (Fin 3) R) (e : Fin 2 →₀ ℕ) :
    coeff e (specializeSQ f) = ∑ b ∈ Finset.range (e 0 + e 1 + 1), coeff (liftIdx e b) f := rfl
private lemma continuous_specializeSQ {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] :
    Continuous
      (specializeSQ : _root_.MvPowerSeries (Fin 3) R → _root_.MvPowerSeries (Fin 2) R) := by
  rw [continuous_iff_continuousAt]; intro f; rw [ContinuousAt, tendsto_iff_coeff_tendsto]
  intro e; simp only [coeff_specializeSQ]
  exact (continuous_finsetSum _ fun b _ ↦ continuous_coeff R (liftIdx e b)).continuousAt
private lemma isConeSupported_one {R : Type*} [CommSemiring R] :
    IsConeSupported (1 : _root_.MvPowerSeries (Fin 3) R) := fun d hd ↦ by
  rw [coeff_one] at hd; split_ifs at hd with h <;> [exact h ▸ cone_zero; exact absurd rfl hd]
private lemma isConeSupported_mul {R : Type*} [CommSemiring R]
    {f g : _root_.MvPowerSeries (Fin 3) R} (hf : IsConeSupported f) (hg : IsConeSupported g) :
    IsConeSupported (f * g) := fun d hd ↦ by
  classical
  rw [coeff_mul] at hd; obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  exact (Finset.mem_antidiagonal.mp hp) ▸
    cone_add (hf p.1 (left_ne_zero_of_mul hne)) (hg p.2 (right_ne_zero_of_mul hne))
private lemma isConeSupported_prod {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (g : ι → _root_.MvPowerSeries (Fin 3) R) (hg : ∀ i ∈ s, IsConeSupported (g i)) :
    IsConeSupported (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isConeSupported_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]; exact isConeSupported_mul (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
private lemma isConeSupported_of_tendsto {α R : Type*} [CommSemiring R] [TopologicalSpace R]
    [T2Space R] {l : Filter α} [l.NeBot] {F : α → _root_.MvPowerSeries (Fin 3) R}
    {g : _root_.MvPowerSeries (Fin 3) R} (ht : Filter.Tendsto F l (nhds g))
    (hF : ∀ x, IsConeSupported (F x)) : IsConeSupported g := fun d hd ↦ by
  by_contra hnc
  have h0 : ∀ x, coeff d (F x) = 0 := fun x ↦ by by_contra hx; exact hnc (hF x d hx)
  have ht_d := (continuous_coeff R d).continuousAt.tendsto.comp ht
  simp only [Function.comp_def, h0] at ht_d; exact hd (tendsto_nhds_unique ht_d tendsto_const_nhds)
private lemma specializeSQ_one {R : Type*} [CommSemiring R] :
    specializeSQ (1 : _root_.MvPowerSeries (Fin 3) R) = 1 := by
  ext e; rw [coeff_specializeSQ, coeff_one]; split_ifs with he
  · subst he; simp [liftIdx]
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [coeff_one, ite_eq_right_iff.mpr]; intro h0; exfalso; apply he
    rw [← projIdx_liftIdx e b, h0]; ext i; fin_cases i <;> simp [projIdx]
private lemma specializeSQ_sub {R : Type*} [CommRing R] (f g : _root_.MvPowerSeries (Fin 3) R) :
    specializeSQ (f - g) = specializeSQ f - specializeSQ g := by
  ext e; simp [coeff_specializeSQ, Finset.sum_sub_distrib]
private lemma specializeSQ_monomial {R : Type*} [CommSemiring R] {d : Fin 3 →₀ ℕ} (hd : cone d)
    (c : R) : specializeSQ (monomial d c) = monomial (projIdx d) c := by
  classical
  ext e; rw [coeff_specializeSQ, coeff_monomial]; split_ifs with he
  · subst he; rw [Finset.sum_eq_single (d 2)]
    · rw [liftIdx_projIdx_of_cone hd, coeff_monomial_same]
    · intro b _ hb; rw [coeff_monomial_ne]; intro h
      exact hb (by rw [← liftIdx_apply_two (projIdx d) b, h])
    · intro hmem; exact absurd (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (two_le_projIdx_of_cone hd))) hmem
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [coeff_monomial, ite_eq_right_iff.mpr]
    rintro rfl; exact absurd (projIdx_liftIdx e b).symm he
private lemma specializeSQ_mul {R : Type*} [CommSemiring R]
    {f g : _root_.MvPowerSeries (Fin 3) R} (hf : IsConeSupported f) (hg : IsConeSupported g) :
    specializeSQ (f * g) = specializeSQ f * specializeSQ g := by
  classical
  ext e; rw [coeff_specializeSQ, coeff_mul]
  have hlhs : (∑ b ∈ Finset.range (e 0 + e 1 + 1), coeff (liftIdx e b) (f * g)) =
      ∑ y ∈ (Finset.range (e 0 + e 1 + 1)).sigma (fun b ↦
        (Finset.antidiagonal (liftIdx e b)).filter fun q ↦ cone q.1 ∧ cone q.2),
        coeff y.2.1 f * coeff y.2.2 g := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [coeff_mul, Finset.sum_filter_of_ne]; intro q _ hne
    exact ⟨hf q.1 (left_ne_zero_of_mul hne), hg q.2 (right_ne_zero_of_mul hne)⟩
  have hrhs : (∑ p ∈ Finset.antidiagonal e,
        coeff p.1 (specializeSQ f) * coeff p.2 (specializeSQ g)) =
      ∑ x ∈ (Finset.antidiagonal e).sigma (fun p ↦
        Finset.range (p.1 0 + p.1 1 + 1) ×ˢ Finset.range (p.2 0 + p.2 1 + 1)),
        coeff (liftIdx x.1.1 x.2.1) f * coeff (liftIdx x.1.2 x.2.2) g := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeff_specializeSQ, coeff_specializeSQ, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hlhs, hrhs]
  refine Finset.sum_nbij'
    (fun y ↦ ⟨(projIdx y.2.1, projIdx y.2.2), (y.2.1 2, y.2.2 2)⟩)
    (fun x ↦ ⟨x.2.1 + x.2.2, (liftIdx x.1.1 x.2.1, liftIdx x.1.2 x.2.2)⟩)
    (fun ⟨b, d₁, d₂⟩ hy ↦ ?_) (fun ⟨⟨e₁, e₂⟩, b₁, b₂⟩ hx ↦ ?_)
    (fun ⟨b, d₁, d₂⟩ hy ↦ ?_) (fun ⟨⟨e₁, e₂⟩, b₁, b₂⟩ _ ↦ ?_) (fun ⟨b, d₁, d₂⟩ hy ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
      Finset.mem_product, Finset.mem_range] at hy ⊢
    refine ⟨?_, Nat.lt_succ_of_le (two_le_projIdx_of_cone hy.2.2.1),
      Nat.lt_succ_of_le (two_le_projIdx_of_cone hy.2.2.2)⟩
    rw [← projIdx_add_of_cone hy.2.2.1 hy.2.2.2, hy.2.1, projIdx_liftIdx]
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_range,
      Finset.mem_filter] at hx ⊢
    have he0 : e₁ 0 + e₂ 0 = e 0 := by rw [← Finsupp.add_apply, hx.1]
    have he1 : e₁ 1 + e₂ 1 = e 1 := by rw [← Finsupp.add_apply, hx.1]
    refine ⟨by omega, ?_, (cone_liftIdx_iff _ _).mpr (by omega),
      (cone_liftIdx_iff _ _).mpr (by omega)⟩
    rw [← liftIdx_add, hx.1]
  · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal] at hy
    have hb : d₁ 2 + d₂ 2 = b := by rw [← Finsupp.add_apply, hy.2.1, liftIdx_apply_two]
    exact Sigma.ext hb (heq_of_eq (Prod.ext
      (liftIdx_projIdx_of_cone hy.2.2.1) (liftIdx_projIdx_of_cone hy.2.2.2)))
  · exact Sigma.ext (Prod.ext (projIdx_liftIdx e₁ b₁) (projIdx_liftIdx e₂ b₂))
      (heq_of_eq (Prod.ext (liftIdx_apply_two e₁ b₁) (liftIdx_apply_two e₂ b₂)))
  · simp only [Finset.mem_sigma, Finset.mem_filter] at hy; dsimp only
    rw [liftIdx_projIdx_of_cone hy.2.2.1, liftIdx_projIdx_of_cone hy.2.2.2]
private lemma specializeSQ_prod {ι R : Type*} [CommRing R] (s : Finset ι)
    (g : ι → _root_.MvPowerSeries (Fin 3) R) (hg : ∀ i ∈ s, IsConeSupported (g i)) :
    specializeSQ (∏ i ∈ s, g i) = ∏ i ∈ s, specializeSQ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact specializeSQ_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      specializeSQ_mul (hg a (Finset.mem_insert_self a s))
        (isConeSupported_prod s g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]
private lemma specializeSQ_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {g : ℕ → _root_.MvPowerSeries (Fin 3) R}
    (hg : Multipliable g) (hc : ∀ n, IsConeSupported (g n)) :
    specializeSQ (∏' n, g n) = ∏' n, specializeSQ (g n) := by
  have hp : HasProd (fun n ↦ specializeSQ (g n)) (specializeSQ (∏' n, g n)) :=
    (continuous_specializeSQ.continuousAt.tendsto.comp hg.hasProd).congr
      fun s ↦ specializeSQ_prod s g fun n _ ↦ hc n
  exact hp.tprod_eq.symm
private lemma specializeSQ_tsum {α R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {f : α → _root_.MvPowerSeries (Fin 3) R} (hf : Summable f) :
    specializeSQ (∑' x, f x) = ∑' x, specializeSQ (f x) := by
  have hs : HasSum (fun x ↦ specializeSQ (f x)) (specializeSQ (∑' x, f x)) :=
    (continuous_specializeSQ.continuousAt.tendsto.comp hf.hasSum).congr fun s ↦ by
      ext e; dsimp only [Function.comp_apply]
      rw [coeff_specializeSQ, map_sum]; simp_rw [map_sum, coeff_specializeSQ]
      exact Finset.sum_comm
  exact hs.tsum_eq.symm

private lemma two_mul_schmidtWeight_le_card_add_rowLen_zero {t : ℕ} (ht : 2 ≤ t) (r : ℕ)
    (lam : _root_.YoungDiagram) :
    2 * YoungDiagram.schmidtWeight t r lam ≤ lam.card + lam.rowLen 0 := by
  have ht1 : 1 ≤ t := by omega
  let K := lam.colLen 0 + 1
  have hK_col : lam.colLen 0 ≤ K * t + (r - 1) := by have := Nat.le_mul_of_pos_right K ht1; omega
  have hblock : ∀ m, (∑ j ∈ Finset.range m, lam.rowLen (j * t + (r - 1))) +
      ∑ j ∈ Finset.range m, lam.rowLen (j * t + (r - 1) + 1) ≤
      ∑ i ∈ Finset.range (m * t + (r - 1)), lam.rowLen i := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.succ_mul,
        show m * t + t + (r - 1) = m * t + (r - 1) + t from by omega, Finset.sum_range_add]
      have hle2 := Finset.sum_le_sum_of_subset
        (f := fun x ↦ lam.rowLen (m * t + (r - 1) + x)) (Finset.range_subset_range.mpr ht)
      rw [Finset.sum_range_succ, Finset.sum_range_one, add_zero] at hle2; omega
  have hS := YoungDiagram.schmidtWeight_eq_sum_range_of_le ht1 lam hK_col
  have hle := hblock K; rw [← hS, ← YoungDiagram.card_eq_sum_range_rowLen lam hK_col] at hle
  have hsch2 : YoungDiagram.schmidtWeight t r lam ≤
      lam.rowLen 0 + ∑ j ∈ Finset.range K, lam.rowLen (j * t + (r - 1) + 1) := by
    rw [hS, Finset.sum_range_succ']; simp only [zero_mul, zero_add]
    have hr0 : lam.rowLen (r - 1) ≤ lam.rowLen 0 := lam.rowLen_anti 0 (r - 1) (Nat.zero_le _)
    have htail : ∑ m ∈ Finset.range (lam.colLen 0), lam.rowLen ((m + 1) * t + (r - 1)) ≤
        ∑ m ∈ Finset.range K, lam.rowLen (m * t + (r - 1) + 1) :=
      (Finset.sum_le_sum fun m _ ↦ lam.rowLen_anti _ _ (by rw [Nat.add_one_mul]; omega)).trans
        (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.le_succ _)))
    omega
  omega
private lemma specializeSQ_one_sub_X_mul {R : Type*} [CommRing R] {a b : ℕ}
    (h1 : b ≤ a) (h2 : 2 * b ≤ a + 1) :
    IsConeSupported (1 - (X 1 : _root_.MvPowerSeries (Fin 3) R) ^ a * (X 2) ^ b * X 0) ∧
      specializeSQ (1 - (X 1 : _root_.MvPowerSeries (Fin 3) R) ^ a * (X 2) ^ b * X 0) =
        1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (a - b) * X 0 := by
  let d : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 a + Finsupp.single 2 b
  have hd : cone d := by simp [cone, d]; omega
  have hm3 : (X 1 : _root_.MvPowerSeries (Fin 3) R) ^ a * (X 2) ^ b * X 0 = monomial d 1 := by
    rw [show (X 1 : _root_.MvPowerSeries (Fin 3) R) ^ a * (X 2) ^ b * X 0 =
      (X 0) ^ 1 * (X 1) ^ a * (X 2) ^ b from by rw [pow_one]; ring]
    simp only [X_pow_eq, monomial_mul_monomial, one_mul, d]
  have hm2 : (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (a - b) * X 0 = monomial (projIdx d) 1 := by
    have hp : projIdx d = Finsupp.single 0 1 + Finsupp.single 1 (a - b) := by
      ext i; fin_cases i <;> simp [projIdx, d]
    rw [hp, show (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (a - b) * X 0 =
      (X 0) ^ 1 * (X 1) ^ (a - b) from by rw [pow_one]; ring]
    simp only [X_pow_eq, monomial_mul_monomial, one_mul]
  rw [hm3, hm2]
  refine ⟨fun e he ↦ ?_, by rw [specializeSQ_sub, specializeSQ_one, specializeSQ_monomial hd]⟩
  rw [map_sub] at he; by_cases h0 : e = 0
  · subst h0; exact cone_zero
  · rw [coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h h0, zero_sub, neg_ne_zero,
      coeff_monomial] at he
    split_ifs at he with hed <;> [exact hed ▸ hd; exact absurd rfl he]
private lemma prod_range_unskipped_eq {R : Type*} [CommRing R] {t r : ℕ} (ht : 1 ≤ t) (N : ℕ) :
    QAnalogue.qPochhammer ((X 1 : _root_.MvPowerSeries (Fin 2) R) * X 0) (X 1) (r - 1) *
      (∏ n ∈ Finset.range N, ∏ j ∈ Finset.range t,
        (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n * (t - 1) + (r - 1) + j) * X 0)) =
    (∏ m ∈ Finset.range ((r - 1) + N * (t - 1)),
        (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (m + 1) * X 0)) *
      (∏ n ∈ Finset.range N,
        (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n * (t - 1) + (r - 1)) * X 0)) := by
  induction N with
  | zero =>
    simp only [Nat.zero_mul, add_zero, Finset.prod_range_zero, mul_one, QAnalogue.qPochhammer_def]
    exact Finset.prod_congr rfl fun m _ ↦ by rw [pow_succ']; ring
  | succ N ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    have hinner : (∏ j ∈ Finset.range t,
          (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (N * (t - 1) + (r - 1) + j) * X 0)) =
        (∏ j ∈ Finset.range (t - 1), (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^
            (((r - 1) + N * (t - 1) + j) + 1) * X 0)) *
          (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (N * (t - 1) + (r - 1)) * X 0) := by
      rw [show Finset.range t = Finset.range ((t - 1) + 1) from
        congrArg Finset.range (Nat.sub_add_cancel ht).symm, Finset.prod_range_succ']
      simp only [add_zero]; congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show N * (t - 1) + (r - 1) + (j + 1) = ((r - 1) + N * (t - 1) + j) + 1 from by omega]
    have hmerge : (∏ m ∈ Finset.range ((r - 1) + N * (t - 1)),
          (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (m + 1) * X 0)) *
        (∏ j ∈ Finset.range (t - 1), (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^
            (((r - 1) + N * (t - 1) + j) + 1) * X 0)) =
        ∏ m ∈ Finset.range ((r - 1) + (N + 1) * (t - 1)),
          (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (m + 1) * X 0) := by
      rw [Nat.add_one_mul, ← add_assoc, ← Finset.prod_range_add
        (fun m ↦ 1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (m + 1) * X 0)
        ((r - 1) + N * (t - 1)) (t - 1)]
    rw [hinner, Finset.prod_range_succ, ← hmerge]; ring

/-- **Unskipped-Weight Generating Function Identity**: specializing $s \mapsto q$ and
$q \mapsto q^{-1}$ in `main_theorem_mul_eq_one` for `2 ≤ t` and `1 ≤ r`. -/
theorem unskipped_corollary_mul_eq_one {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {t r : ℕ} (ht : 2 ≤ t) (hr : 1 ≤ r) :
    (∑' lam : _root_.YoungDiagram, (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.rowLen 0 *
      (X 1) ^ YoungDiagram.unskippedWeight t r lam) *
      (∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n + 1) * X 0)) *
      (∏' n : ℕ,
        (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n * (t - 1) + (r - 1)) * X 0)) = 1 := by
  have ht1 : 1 ≤ t := by omega
  let dLam (lam : _root_.YoungDiagram) : Fin 3 →₀ ℕ := Finsupp.single 0 (lam.rowLen 0) +
    Finsupp.single 1 lam.card + Finsupp.single 2 (YoungDiagram.schmidtWeight t r lam)
  have hcone_term : ∀ lam, cone (dLam lam) := fun lam ↦ by
    have := YoungDiagram.schmidtWeight_le_card ht1 r lam
    have := two_mul_schmidtWeight_le_card_add_rowLen_zero ht r lam; simp [cone, dLam]; omega
  have hmon_lam : ∀ lam : _root_.YoungDiagram,
      (X 0 : _root_.MvPowerSeries (Fin 3) R) ^ lam.rowLen 0 * (X 1) ^ lam.card *
        (X 2) ^ YoungDiagram.schmidtWeight t r lam = monomial (dLam lam) 1 :=
    fun _ ↦ by simp [dLam, X_pow_eq, monomial_mul_monomial]
  have hcone_main : IsConeSupported (mainSeries (R := R) t r) := by
    refine isConeSupported_of_tendsto
      (mainSeries_def (R := R) t r ▸ (summable_mainSeries (R := R) t r).hasSum)
      fun s d hd ↦ ?_
    rw [map_sum] at hd; obtain ⟨lam, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    rw [hmon_lam, coeff_monomial] at hne
    split_ifs at hne with heq <;> [exact heq ▸ hcone_term lam; exact absurd rfl hne]
  let P₁ : _root_.MvPowerSeries (Fin 3) R := QAnalogue.qPochhammer (X 1 * X 0) (X 1) (r - 1)
  have hP₁_fac : ∀ j, 1 - (X 1 * X 0 : _root_.MvPowerSeries (Fin 3) R) * (X 1) ^ j =
      1 - (X 1) ^ (j + 1) * (X 2) ^ 0 * X 0 := fun j ↦ by rw [pow_succ']; simp [mul_comm, mul_assoc]
  have hcone_P₁ : IsConeSupported P₁ := by
    dsimp only [P₁]; rw [QAnalogue.qPochhammer_def]; exact isConeSupported_prod _ _ fun j _ ↦ by
      rw [hP₁_fac j]; exact (specializeSQ_one_sub_X_mul (by omega) (by omega)).1
  let g3 : ℕ → _root_.MvPowerSeries (Fin 3) R := fun n ↦
    QAnalogue.qPochhammer ((X 1) ^ (n * t + r) * (X 2) ^ (n + 1) * X 0) (X 1) t
  have hg3_fac : ∀ n j, 1 - ((X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (n * t + r) *
      (X 2) ^ (n + 1) * X 0) * (X 1) ^ j =
      1 - (X 1) ^ (n * t + r + j) * (X 2) ^ (n + 1) * X 0 := fun _ _ ↦ by rw [pow_add]; ring
  have hg3_bd : ∀ n j, n + 1 ≤ n * t + r + j ∧ 2 * (n + 1) ≤ (n * t + r + j) + 1 := fun n _ ↦ by
    have : 2 * n ≤ n * t := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left n ht
    omega
  have hg3_mult : Multipliable g3 := (MvPowerSeries.hasProd_of_coeff_eventually_zero fun e ↦
    ⟨e 2, fun n hn ↦ coeff_qPochhammer_sub_one_eq_zero_of_lt (fun P k ↦ by
      rw [show P * (((X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (n * t + r) *
          (X 2) ^ (n + 1) * X 0) * (X 1) ^ k) =
        (P * (X 1) ^ (n * t + r + k) * X 0) * (X 2) ^ (n + 1) from by rw [pow_add]; ring]
      exact coeff_mul_X_pow_eq_zero_of_lt _ 2 (by omega)) t⟩).multipliable
  have hcone_g3 : ∀ n, IsConeSupported (g3 n) := fun n ↦ by
    dsimp only [g3]; rw [QAnalogue.qPochhammer_def]; exact isConeSupported_prod _ _ fun j _ ↦ by
      rw [hg3_fac n j]; exact (specializeSQ_one_sub_X_mul (hg3_bd n j).1 (hg3_bd n j).2).1
  have hcone_tprod : IsConeSupported (∏' n, g3 n) := isConeSupported_of_tendsto hg3_mult.hasProd
    fun s ↦ isConeSupported_prod s g3 fun n _ ↦ hcone_g3 n
  have hspec := congrArg specializeSQ (main_theorem_mul_eq_one (R := R) ht1 hr)
  change specializeSQ (mainSeries (R := R) t r * P₁ * ∏' n, g3 n) = specializeSQ 1 at hspec
  rw [specializeSQ_mul (isConeSupported_mul hcone_main hcone_P₁) hcone_tprod,
    specializeSQ_mul hcone_main hcone_P₁, specializeSQ_tprod hg3_mult hcone_g3,
    specializeSQ_one] at hspec
  have hmain_eq : specializeSQ (mainSeries (R := R) t r) = ∑' lam : _root_.YoungDiagram,
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.rowLen 0 *
        (X 1) ^ YoungDiagram.unskippedWeight t r lam := by
    rw [mainSeries_def, specializeSQ_tsum (summable_mainSeries t r)]; refine tsum_congr fun lam ↦ ?_
    rw [hmon_lam, specializeSQ_monomial (hcone_term lam), show projIdx (dLam lam) =
      Finsupp.single 0 (lam.rowLen 0) + Finsupp.single 1 (YoungDiagram.unskippedWeight t r lam)
      from by ext i; fin_cases i <;> simp [projIdx, dLam, YoungDiagram.unskippedWeight_def]]
    simp [X_pow_eq, monomial_mul_monomial]
  have hP₁_eq : specializeSQ P₁ =
      QAnalogue.qPochhammer ((X 1 : _root_.MvPowerSeries (Fin 2) R) * X 0) (X 1) (r - 1) := by
    dsimp only [P₁]; rw [QAnalogue.qPochhammer_def, QAnalogue.qPochhammer_def,
      specializeSQ_prod _ _ fun j _ ↦ by
        rw [hP₁_fac j]; exact (specializeSQ_one_sub_X_mul (by omega) (by omega)).1]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hP₁_fac j, (specializeSQ_one_sub_X_mul (by omega) (by omega)).2, Nat.sub_zero, pow_succ']
    ring
  have hg3_eq : ∀ n, specializeSQ (g3 n) = ∏ j ∈ Finset.range t,
      (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n * (t - 1) + (r - 1) + j) * X 0) := fun n ↦ by
    dsimp only [g3]; rw [QAnalogue.qPochhammer_def, specializeSQ_prod _ _ fun j _ ↦ by
      rw [hg3_fac n j]; exact (specializeSQ_one_sub_X_mul (hg3_bd n j).1 (hg3_bd n j).2).1]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hg3_fac n j, (specializeSQ_one_sub_X_mul (hg3_bd n j).1 (hg3_bd n j).2).2,
      show (n * t + r + j) - (n + 1) = n * (t - 1) + (r - 1) + j from by
        have : n * (t - 1) + n = n * t := by
          conv_rhs => rw [show t = (t - 1) + 1 from by omega, Nat.mul_add, mul_one]
        omega]
  have hprod_eq : QAnalogue.qPochhammer ((X 1 : _root_.MvPowerSeries (Fin 2) R) * X 0) (X 1)
        (r - 1) * (∏' n : ℕ, specializeSQ (g3 n)) =
      (∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n + 1) * X 0)) *
        (∏' n : ℕ,
          (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n * (t - 1) + (r - 1)) * X 0)) := by
    simp_rw [hg3_eq]
    let pA : ℕ → _root_.MvPowerSeries (Fin 2) R := fun n ↦
      ∏ j ∈ Finset.range t, (1 - (X 1) ^ (n * (t - 1) + (r - 1) + j) * X 0)
    let pB : ℕ → _root_.MvPowerSeries (Fin 2) R := fun m ↦ 1 - (X 1) ^ (m + 1) * X 0
    let pC : ℕ → _root_.MvPowerSeries (Fin 2) R := fun n ↦ 1 - (X 1) ^ (n * (t - 1) + (r - 1)) * X 0
    have hpA : ∀ (e : Fin 2 →₀ ℕ) (n : ℕ), e 1 < n → coeff e (pA n - 1) = 0 := fun e n hn ↦ by
      rw [show pA n = QAnalogue.qPochhammer
          ((X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n * (t - 1) + (r - 1)) * X 0) (X 1) t from by
        dsimp [pA]; rw [QAnalogue.qPochhammer_def]
        exact Finset.prod_congr rfl fun _ _ ↦ by rw [pow_add]; ring]
      refine coeff_qPochhammer_sub_one_eq_zero_of_lt (fun P k ↦ ?_) t
      rw [show P * (((X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n * (t - 1) + (r - 1)) * X 0) *
          (X 1) ^ k) = (P * X 0) * (X 1) ^ (n * (t - 1) + (r - 1) + k) from by rw [pow_add]; ring]
      have := Nat.le_mul_of_pos_right n (show 0 < t - 1 by omega)
      exact coeff_mul_X_pow_eq_zero_of_lt _ 1 (by omega)
    have hpB : ∀ (e : Fin 2 →₀ ℕ) (m : ℕ), e 1 ≤ m → coeff e (pB m - 1) = 0 := fun e m hm ↦ by
      rw [show pB m - 1 = (-X 0) * (X 1) ^ (m + 1) from by dsimp [pB]; ring]
      exact coeff_mul_X_pow_eq_zero_of_lt _ 1 (by omega)
    have hpC : ∀ (e : Fin 2 →₀ ℕ) (n : ℕ), e 1 < n → coeff e (pC n - 1) = 0 := fun e n hn ↦ by
      rw [show pC n - 1 = (-X 0) * (X 1) ^ (n * (t - 1) + (r - 1)) from by dsimp [pC]; ring]
      have := Nat.le_mul_of_pos_right n (show 0 < t - 1 by omega)
      exact coeff_mul_X_pow_eq_zero_of_lt _ 1 (by omega)
    change QAnalogue.qPochhammer (X 1 * X 0) (X 1) (r - 1) * (∏' n, pA n) =
      (∏' m, pB m) * (∏' n, pC n)
    ext d; let N := d 1 + 1
    have hM : d 1 < (r - 1) + N * (t - 1) := by
      have := Nat.le_mul_of_pos_right N (show 0 < t - 1 by omega); omega
    rw [coeff_mul_congr_of_le (fun _ _ ↦ rfl)
        (fun e he ↦ coeff_tprod_eq_range_of_lt 1 hpA he (Nat.lt_succ_self _)),
      coeff_mul_congr_of_le
        (fun e he ↦ coeff_tprod_eq_range_of_lt 1 (fun e' m hm ↦ hpB e' m hm.le) he hM)
        (fun e he ↦ coeff_tprod_eq_range_of_lt 1 hpC he (Nat.lt_succ_self _)),
      prod_range_unskipped_eq ht1 N]
  rw [hmain_eq, hP₁_eq] at hspec; rw [mul_assoc, ← hprod_eq, ← mul_assoc]; exact hspec

/-- **Unskipped-Weight Generating Function Identity (inverse form)**: for `2 ≤ t` and `1 ≤ r`,
the unskipped-weight generating series equals the formal inverse of
`(q z; q)_∞ * (q^{r - 1} z; q^{t - 1})_∞`. -/
theorem unskipped_corollary_eq_invOfUnit {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {t r : ℕ} (ht : 2 ≤ t) (hr : 1 ≤ r) :
    (∑' lam : _root_.YoungDiagram, (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.rowLen 0 *
      (X 1) ^ YoungDiagram.unskippedWeight t r lam) = invOfUnit
        ((∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n + 1) * X 0)) *
          (∏' n : ℕ,
            (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n * (t - 1) + (r - 1)) * X 0))) 1 := by
  refine MvPowerSeries.eq_invOfUnit_of_mul_eq_one
    (by rw [← mul_assoc]; exact unskipped_corollary_mul_eq_one ht hr) ?_
  rw [map_mul, MvPowerSeries.constantCoeff_tprod_eq_one (fun _ ↦ by simp),
    MvPowerSeries.constantCoeff_tprod_eq_one (fun _ ↦ by simp), one_mul]

/-- Counterexample showing that the left-hand series of the unskipped-weight identity is not
summable in `MvPowerSeries (Fin 2) ℤ` at `t = 1, r = 2`. -/
theorem unskipped_corollary_t_one_not_summable :
    ¬ Summable (fun lam : _root_.YoungDiagram ↦
      (X 0 : _root_.MvPowerSeries (Fin 2) ℤ) ^ lam.rowLen 0 *
        (X 1) ^ YoungDiagram.unskippedWeight 1 2 lam) := by
  intro hsum; let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have htend := ((hsum.hasSum.map (coeff d) (continuous_coeff ℤ d)).summable).tendsto_cofinite_zero
  rw [nhds_discrete, Filter.tendsto_pure] at htend
  have hfin : { lam : _root_.YoungDiagram |
      coeff d ((X 0 : _root_.MvPowerSeries (Fin 2) ℤ) ^ lam.rowLen 0 *
        (X 1) ^ YoungDiagram.unskippedWeight 1 2 lam) ≠ 0 }.Finite := htend
  have _ := hfin.to_subtype
  let lam (m : ℕ) : _root_.YoungDiagram :=
    _root_.YoungDiagram.ofRowLensFin (fun _ : Fin (m + 1) ↦ 1) antitone_const
  have hrow0 : ∀ m, (lam m).rowLen 0 = 1 :=
    fun m ↦ _root_.YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, Nat.succ_pos m⟩
  have hcard : ∀ m, (lam m).card = m + 1 :=
    fun m ↦ by simp [lam, _root_.YoungDiagram.card_ofRowLensFin]
  have huns : ∀ m, YoungDiagram.unskippedWeight 1 2 (lam m) = 1 := fun m ↦ by
    have hcol : (lam m).colLen 0 ≤ (m + 1) * 1 + (2 - 1) :=
      (_root_.YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega)
    rw [YoungDiagram.unskippedWeight_def, hcard m,
      YoungDiagram.schmidtWeight_eq_sum_range_of_le le_rfl (lam m) hcol,
      Finset.sum_range_succ, _root_.YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega),
      add_zero, Finset.sum_congr rfl fun k hk ↦ by
        have hk' := Finset.mem_range.mp hk
        rw [show k * 1 + (2 - 1) = (⟨k + 1, by omega⟩ : Fin (m + 1)).1 from by dsimp; omega]
        exact _root_.YoungDiagram.rowLen_ofRowLensFin _ _ ⟨k + 1, by omega⟩]; simp
  have hinf : Infinite { lam : _root_.YoungDiagram //
      lam.rowLen 0 = 1 ∧ YoungDiagram.unskippedWeight 1 2 lam = 1 } :=
    Infinite.of_injective (fun m ↦ ⟨lam m, hrow0 m, huns m⟩) fun m₁ m₂ h ↦ by
      have := congrArg (fun x : { lam : _root_.YoungDiagram //
          lam.rowLen 0 = 1 ∧ YoungDiagram.unskippedWeight 1 2 lam = 1 } ↦ x.1.card) h
      simp only [hcard] at this; omega
  exact hinf.not_finite <| Finite.of_injective
    (fun x : { lam : _root_.YoungDiagram //
        lam.rowLen 0 = 1 ∧ YoungDiagram.unskippedWeight 1 2 lam = 1 } ↦
      (⟨x.1, by
        change coeff d ((X 0 : _root_.MvPowerSeries (Fin 2) ℤ) ^ x.1.rowLen 0 *
          (X 1) ^ YoungDiagram.unskippedWeight 1 2 x.1) ≠ 0
        rw [x.2.1, x.2.2, pow_one, pow_one, X_def, X_def, monomial_mul_monomial, one_mul]
        change coeff d (monomial d (1 : ℤ)) ≠ 0; rw [coeff_monomial_same]; exact one_ne_zero⟩ :
        { lam : _root_.YoungDiagram |
          coeff d ((X 0 : _root_.MvPowerSeries (Fin 2) ℤ) ^ lam.rowLen 0 *
            (X 1) ^ YoungDiagram.unskippedWeight 1 2 lam) ≠ 0 }))
    fun _ _ h ↦ Subtype.ext (by injection h)

/-- Non-degenerate instantiation of `unskipped_corollary_mul_eq_one` at `R = ℤ, t = 3, r = 2`
together with verification that the unskipped-weight generating series has constant term `1`. -/
theorem unskipped_corollary_witness :
    (∑' lam : _root_.YoungDiagram, (X 0 : _root_.MvPowerSeries (Fin 2) ℤ) ^ lam.rowLen 0 *
      (X 1) ^ YoungDiagram.unskippedWeight 3 2 lam) *
      (∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) ℤ) ^ (n + 1) * X 0)) *
      (∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) ℤ) ^ (n * 2 + 1) * X 0)) = 1 ∧
    constantCoeff (∑' lam : _root_.YoungDiagram,
      (X 0 : _root_.MvPowerSeries (Fin 2) ℤ) ^ lam.rowLen 0 *
        (X 1) ^ YoungDiagram.unskippedWeight 3 2 lam) = 1 := by
  have hid := unskipped_corollary_mul_eq_one (R := ℤ) (by decide : 2 ≤ 3) (by decide : 1 ≤ 2)
  refine ⟨hid, ?_⟩
  have h0 := congrArg (constantCoeff (R := ℤ) (σ := Fin 2)) hid
  rw [map_mul, map_mul, MvPowerSeries.constantCoeff_tprod_eq_one (fun _ ↦ by simp),
    MvPowerSeries.constantCoeff_tprod_eq_one (fun _ ↦ by simp), mul_one, mul_one, map_one] at h0
  exact h0

end Papers.arxiv_2207_14586
