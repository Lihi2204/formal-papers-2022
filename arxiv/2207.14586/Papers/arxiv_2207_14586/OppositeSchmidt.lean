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

public import Papers.arxiv_2207_14586.UnskippedSeries

/-!
# Opposite Schmidt Theorem for $2$-Colored Partitions

Equinumerosity and explicit modified color-conjugate bijection for the opposite Schmidt theorem
(Corollary 1.12 of Hunter Waldron, *Bijective Approaches for Schmidt-Type Theorems*,
`arXiv:2207.14586v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2207.14586».oppositeSchmidtColors`,
  `Papers.«arxiv-2207.14586».opposite_schmidt_card_eq`,
  `Papers.«arxiv-2207.14586».opposite_schmidt_card_eq_fintype_card`,
  `Papers.«arxiv-2207.14586».oppositeSchmidtEquiv`: equinumerosity and explicit modified
  color-conjugate bijection with constrained $2$-colored partitions of $n$ with $k$ parts for
  $2 \le t$ and $1 < r$.
- `Papers.«arxiv-2207.14586».opposite_schmidt_t_one_counterexample`: counterexample at
  $t = 1, r = 2$ showing why $2 \le t$ is required.
- `Papers.«arxiv-2207.14586».opposite_schmidt_three_two_example`: concrete intended-domain check
  at $t = 3, r = 2, k = 2, n = 3$.

## Source correspondence

- `arXiv:2207.14586v1`, Section 1 (lines 308–311, Corollary 1.12
  `\label{corollary:opposite_schmidt}`, lines 321–327; bijective remark, lines 329–333, giving the
  $2$-colored partition interpretation of the specialized Section 4 generating function).

## Formalization notes

- Section 1 (`final_draft.tex`, line 240; Corollary 1.12, lines 321–327): under the standing
  assumption $t \ge 1, r \ge 1$, Corollary 1.12 adds only $r > 1$ and omits $t \ge 2$. At
  $t = 1, r = 2, k = 1, n = 1$, infinitely many partitions have first part $1$ and unskipped
  weight $1$, whereas only $2$ constrained $2$-colored partitions of $1$ have $1$ part
  (`opposite_schmidt_t_one_counterexample`). See `Papers/arxiv-2207.14586/README.md`.
-/

public section

namespace Papers.arxiv_2207_14586

open scoped BigOperators Finset
open _root_.MvPowerSeries _root_.MvPowerSeries.WithPiTopology

/-! ### Power series fiber and truncation helpers -/

private def prod_add_fiber_equiv {α β σ : Type*} [DecidableEq σ]
    (e₁ : α → σ →₀ ℕ) (e₂ : β → σ →₀ ℕ) (d : σ →₀ ℕ) :
    { p : α × β // e₁ p.1 + e₂ p.2 = d } ≃
      Σ q : Finset.antidiagonal d, { a : α // e₁ a = q.1.1 } × { b : β // e₂ b = q.1.2 } :=
  ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨⟨(e₁ a, e₂ b), Finset.mem_antidiagonal.mpr h⟩, ⟨a, rfl⟩, ⟨b, rfl⟩⟩,
   fun ⟨q, a, b⟩ ↦ ⟨(a.1, b.1), by rw [a.2, b.2, Finset.mem_antidiagonal.mp q.2]⟩,
   fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ ↦ rfl⟩
private lemma tsum_monomial_prod_eq_mul {α β σ R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {e₁ : α → σ →₀ ℕ} {e₂ : β → σ →₀ ℕ}
    (h₁ : ∀ d, Finite { a // e₁ a = d }) (h₂ : ∀ d, Finite { b // e₂ b = d }) :
    (∑' p : α × β, monomial (e₁ p.1 + e₂ p.2) (1 : R)) =
      (∑' a : α, monomial (e₁ a) (1 : R)) * (∑' b : β, monomial (e₂ b) (1 : R)) := by
  classical
  have hfin : ∀ d, Finite { p : α × β // e₁ p.1 + e₂ p.2 = d } := fun d ↦ by
    have : ∀ q : Finset.antidiagonal d,
        Finite ({ a : α // e₁ a = q.1.1 } × { b : β // e₂ b = q.1.2 }) := fun q ↦ by
      have := h₁ q.1.1; have := h₂ q.1.2; infer_instance
    exact Finite.of_equiv _ (prod_add_fiber_equiv e₁ e₂ d).symm
  ext d; let _ := @Fintype.ofFinite _ (hfin d)
  rw [MvPowerSeries.coeff_tsum_monomial_of_finite_fiber hfin (fun _ ↦ (1 : R)) d, coeff_mul]
  let _ : ∀ q : Finset.antidiagonal d,
      Fintype ({ a : α // e₁ a = q.1.1 } × { b : β // e₂ b = q.1.2 }) := fun q ↦
    @instFintypeProd _ _ (Fintype.ofFinite { a // e₁ a = q.1.1 })
      (Fintype.ofFinite { b // e₂ b = q.1.2 })
  rw [Fintype.sum_equiv (prod_add_fiber_equiv e₁ e₂ d) _ (fun _ ↦ (1 : R)) (fun _ ↦ rfl),
    Fintype.sum_sigma, ← Finset.sum_coe_sort (Finset.antidiagonal d)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let _ := Fintype.ofFinite { a : α // e₁ a = q.1.1 }
  let _ := Fintype.ofFinite { b : β // e₂ b = q.1.2 }
  rw [MvPowerSeries.coeff_tsum_monomial_of_finite_fiber h₁ (fun _ ↦ (1 : R)) q.1.1,
    MvPowerSeries.coeff_tsum_monomial_of_finite_fiber h₂ (fun _ ↦ (1 : R)) q.1.2]
  change (∑ _p : { a : α // e₁ a = q.1.1 } × { b : β // e₂ b = q.1.2 }, (1 : R)) = _
  rw [Fintype.sum_prod_type]; simp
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

/-! ### Opposite Schmidt theorem for `2`-colored partitions -/

private lemma exists_fin_eq_iff (t r m : ℕ) :
    (∃ a : Fin (m + 1), m = a.1 * (t - 1) + (r - 1)) ↔ ∃ a : ℕ, m = a * (t - 1) + (r - 1) :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨a.1, ha⟩, fun ⟨a, ha⟩ ↦ by
    rcases Nat.eq_zero_or_pos (t - 1) with h0 | hpos
    · rw [h0, Nat.mul_zero, zero_add] at ha
      exact ⟨⟨0, Nat.succ_pos m⟩, by rw [Nat.zero_mul, zero_add]; exact ha⟩
    · exact ⟨⟨a, by have := Nat.le_mul_of_pos_right a hpos; omega⟩, ha⟩⟩

/-- Color multiplicity for the opposite Schmidt theorem: parts of size `a * (t - 1) + (r - 1)`
(`a : ℕ`) admit `2` colors, and all other part sizes admit `1` color. -/
@[expose] def oppositeSchmidtColors (t r m : ℕ) : ℕ :=
  if ∃ a : Fin (m + 1), m = a.1 * (t - 1) + (r - 1) then 2 else 1

/-- Explicit formula for `oppositeSchmidtColors`. -/
theorem oppositeSchmidtColors_def (t r m : ℕ) :
    oppositeSchmidtColors t r m =
      if ∃ a : Fin (m + 1), m = a.1 * (t - 1) + (r - 1) then 2 else 1 := rfl

@[simp] theorem oppositeSchmidtColors_of_exists {t r m : ℕ}
    (h : ∃ a : ℕ, m = a * (t - 1) + (r - 1)) : oppositeSchmidtColors t r m = 2 := by
  rw [oppositeSchmidtColors_def]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd ((exists_fin_eq_iff t r m).mpr h) hn

@[simp] theorem oppositeSchmidtColors_of_not_exists {t r m : ℕ}
    (h : ¬ ∃ a : ℕ, m = a * (t - 1) + (r - 1)) : oppositeSchmidtColors t r m = 1 := by
  rw [oppositeSchmidtColors_def]
  exact ite_eq_right_iff.mpr fun hy ↦ absurd ((exists_fin_eq_iff t r m).mp hy) h

private lemma finsupp_sum_apply {ι σ : Type*} (s : Finset ι) (f : ι → σ →₀ ℕ) (a : σ) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on <;> simp [*]
private lemma multiset_sum_map_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → Multiset α)
    (w : α → ℕ) : ((∑ i ∈ s, f i).map w).sum = ∑ i ∈ s, ((f i).map w).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_insert ha]
private lemma finite_fiber_sum_nsmul {ι : Type*} [Fintype ι] {v : ι → Fin 2 →₀ ℕ}
    (hv : ∀ i, 0 < v i 1) (d : Fin 2 →₀ ℕ) : Finite { c : ι → ℕ // ∑ i, c i • v i = d } :=
  Finite.of_injective
    (fun x : { c : ι → ℕ // ∑ i, c i • v i = d } ↦ (fun i ↦ ⟨x.1 i, Nat.lt_succ_of_le <| by
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) x.2; rw [finsupp_sum_apply] at h1
      simp only [Finsupp.smul_apply, smul_eq_mul] at h1
      have hle := Finset.single_le_sum (f := fun j ↦ x.1 j * v j 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have := Nat.le_mul_of_pos_right (x.1 i) (hv i); omega⟩ : ∀ _ : ι, Fin (d 1 + 1)))
    fun _ _ h ↦ Subtype.ext <| funext fun i ↦ congrArg Fin.val (congrFun h i)
private lemma tsum_monomial_fin_mul_prod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] : ∀ (K : ℕ) (v : Fin K → Fin 2 →₀ ℕ), (∀ i, 0 < v i 1) →
      (∑' c : Fin K → ℕ, monomial (∑ i, c i • v i) (1 : R)) *
        ∏ i : Fin K, (1 - monomial (v i) (1 : R)) = 1
  | 0, _, _ => by
    rw [tsum_eq_single (0 : Fin 0 → ℕ) fun _ hc ↦ absurd (Subsingleton.elim _ _) hc]; simp
  | K + 1, v, hv => by
    have h₁ : ∀ d, Finite { c₀ : ℕ // c₀ • v 0 = d } := fun d ↦
      Finite.of_injective (fun x : { c₀ : ℕ // c₀ • v 0 = d } ↦ (⟨x.1, Nat.lt_succ_of_le <| by
        have h := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) x.2
        simp only [Finsupp.smul_apply, smul_eq_mul] at h
        have := Nat.le_mul_of_pos_right x.1 (hv 0); omega⟩ : Fin (d 1 + 1)))
        fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
    let eqv : (ℕ × (Fin K → ℕ)) ≃ (Fin (K + 1) → ℕ) :=
      ⟨fun p ↦ Fin.cons p.1 p.2, fun c ↦ (c 0, Fin.tail c),
        fun _ ↦ Prod.ext (by simp) (by ext; simp [Fin.tail]), fun c ↦ Fin.cons_self_tail c⟩
    have htsum : (∑' c : Fin (K + 1) → ℕ, monomial (∑ i, c i • v i) (1 : R)) =
        (∑' c₀ : ℕ, monomial (c₀ • v 0) (1 : R)) *
          (∑' c' : Fin K → ℕ, monomial (∑ j, c' j • v j.succ) (1 : R)) := by
      rw [← eqv.tsum_eq]; refine (tsum_congr fun p ↦ ?_).trans
        (tsum_monomial_prod_eq_mul h₁ (finite_fiber_sum_nsmul fun j : Fin K ↦ hv j.succ))
      congr 1; rw [Fin.sum_univ_succ]; simp [eqv]
    have hgeom : (∑' c₀ : ℕ, monomial (c₀ • v 0) (1 : R)) * (1 - monomial (v 0) (1 : R)) = 1 := by
      let u : _root_.MvPowerSeries (Fin 2) R := monomial (v 0) 1
      have hu : ∀ d : Fin 2 →₀ ℕ, ∃ N, ∀ m ≥ N, coeff d (u ^ m) = 0 := fun d ↦
        ⟨d 1 + 1, fun m hm ↦ by
          rw [show u ^ m = monomial (m • v 0) 1 from by simp [u, monomial_pow], coeff_monomial,
            ite_eq_right_iff.mpr]; intro h
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
          simp only [Finsupp.smul_apply, smul_eq_mul] at h1
          have := Nat.le_mul_of_pos_right m (hv 0); omega⟩
      have hq := MvPowerSeries.hasSum_qBinom_mul_pow_mul_qPochhammer (s := (0 :
        _root_.MvPowerSeries (Fin 2) R)) 1 le_rfl hu
      simp only [Nat.add_sub_cancel, Nat.sub_self, QAnalogue.qBinom_zero_right, one_mul,
        QAnalogue.qPochhammer_one] at hq
      simpa only [u, monomial_pow, one_pow] using hq
    rw [htsum, Fin.prod_univ_succ, mul_mul_mul_comm, hgeom, one_mul]
    exact tsum_monomial_fin_mul_prod K (fun j ↦ v j.succ) (fun j ↦ hv j.succ)
private lemma finite_coloredPartition_fiber (α : ℕ → ℕ) (d : Fin 2 →₀ ℕ) :
    Finite { x : Σ n : ℕ, Combinatorics.ColoredPartition α n //
      Finsupp.single 0 x.2.parts.card + Finsupp.single 1 x.1 = d } :=
  Finite.of_injective
    (fun x ↦ x.1.2.cast (by have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) x.2; simpa using this))
    fun ⟨⟨n₁, Λ₁⟩, h₁⟩ ⟨⟨n₂, Λ₂⟩, h₂⟩ heq ↦ by
      have hn₁ : n₁ = d 1 := by have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h₁; simpa using this
      have hn₂ : n₂ = d 1 := by have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h₂; simpa using this
      subst hn₁; subst hn₂
      refine Subtype.ext (congrArg (Sigma.mk _) (Combinatorics.ColoredPartition.ext ?_))
      simpa using congrArg Combinatorics.ColoredPartition.parts heq
private lemma coloredPartition_tsum_mul_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] (α : ℕ → ℕ) :
    (∑' x : Σ n : ℕ, Combinatorics.ColoredPartition α n,
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ x.2.parts.card * (X 1) ^ x.1) *
      (∏' m : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (m + 1) * X 0) ^ α (m + 1)) = 1 := by
  classical
  let eX : (Σ n : ℕ, Combinatorics.ColoredPartition α n) → Fin 2 →₀ ℕ :=
    fun x ↦ Finsupp.single 0 x.2.parts.card + Finsupp.single 1 x.1
  let g : ℕ → _root_.MvPowerSeries (Fin 2) R := fun m ↦ (1 - (X 1) ^ (m + 1) * X 0) ^ α (m + 1)
  have htsum_eq : (∑' x : Σ n : ℕ, Combinatorics.ColoredPartition α n,
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ x.2.parts.card * (X 1) ^ x.1) =
      ∑' x, monomial (eX x) (1 : R) :=
    tsum_congr fun _ ↦ by simp [eX, X_pow_eq, monomial_mul_monomial]
  have hg_zero : ∀ (e : Fin 2 →₀ ℕ) (m : ℕ), e 1 ≤ m → coeff e (g m - 1) = 0 := fun e m hm ↦ by
    rw [show g m = QAnalogue.qPochhammer
        ((X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (m + 1) * X 0) 1 (α (m + 1)) from by
      simp [g, QAnalogue.qPochhammer_def]]
    refine coeff_qPochhammer_sub_one_eq_zero_of_lt (fun P _ ↦ ?_) (α (m + 1))
    rw [one_pow, mul_one, show P * ((X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (m + 1) * X 0) =
      (P * X 0) * (X 1) ^ (m + 1) from by ring]
    exact coeff_mul_X_pow_eq_zero_of_lt _ 1 (by omega)
  rw [htsum_eq]; ext d; let M := d 1; let ι := (m : Fin M) × Fin (α (m.1 + 1))
  let v : ι → Fin 2 →₀ ℕ := fun i ↦ Finsupp.single 0 1 + Finsupp.single 1 (i.1.1 + 1)
  have hv : ∀ i : ι, 0 < v i 1 := fun i ↦ by simp [v]
  have hinj : Function.Injective (fun i : ι ↦ (i.1.1 + 1, i.2.1)) := fun i₁ i₂ h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h; have hm : i₁.1 = i₂.1 := Fin.ext (by omega)
    cases i₁; cases i₂; dsimp only at hm h2; subst hm; exact congrArg (Sigma.mk _) (Fin.ext h2)
  have hprod_M : (∏ i : ι, (1 - monomial (v i) (1 : R))) = ∏ m ∈ Finset.range M, g m := by
    rw [Fintype.prod_sigma, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    dsimp only [v, g]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; congr 1
    rw [mul_comm, ← pow_one (X 0), X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul]
  have hfib_eq : ∀ e ≤ d, coeff e (∑' x, monomial (eX x) (1 : R)) =
      coeff e (∑' c : ι → ℕ, monomial (∑ i, c i • v i) (1 : R)) := fun e he ↦ by
    have heM : e 1 ≤ M := he 1
    let _ : Fintype { x // eX x = e } := @Fintype.ofFinite _ (finite_coloredPartition_fiber α e)
    let _ : Fintype { c : ι → ℕ // ∑ i, c i • v i = e } :=
      @Fintype.ofFinite _ (finite_fiber_sum_nsmul hv e)
    rw [MvPowerSeries.coeff_tsum_monomial_of_finite_fiber (finite_coloredPartition_fiber α)
        (fun _ ↦ (1 : R)) e,
      MvPowerSeries.coeff_tsum_monomial_of_finite_fiber (finite_fiber_sum_nsmul hv)
        (fun _ ↦ (1 : R)) e]
    refine Fintype.sum_equiv
      ⟨fun ⟨⟨n, Λ⟩, hx⟩ ↦ ⟨fun i ↦ Λ.parts.count (i.1.1 + 1, i.2.1), ?_⟩,
       fun ⟨c, hc⟩ ↦ ⟨⟨e 1, {
          parts := ∑ i : ι, Multiset.replicate (c i) (i.1.1 + 1, i.2.1)
          parts_pos := fun hp ↦ by
            rw [Multiset.mem_sum] at hp; obtain ⟨_, _, hp⟩ := hp
            rw [(Multiset.mem_replicate.mp hp).2]; exact Nat.succ_pos _
          parts_color := fun hp ↦ by
            rw [Multiset.mem_sum] at hp; obtain ⟨i, _, hp⟩ := hp
            rw [(Multiset.mem_replicate.mp hp).2]; exact i.2.isLt
          parts_sum := by
            have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hc
            rw [finsupp_sum_apply] at h1
            simp only [Finsupp.smul_apply, smul_eq_mul, v, Finsupp.add_apply,
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
              Finsupp.single_eq_same, zero_add] at h1
            rw [multiset_sum_map_finset_sum]
            simpa [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul] using h1 }⟩, ?_⟩,
       fun ⟨⟨n, Λ⟩, hx⟩ ↦ ?_, fun ⟨c, _⟩ ↦ ?_⟩ _ _ (fun _ ↦ rfl)
    · have hn : n = e 1 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx; simpa [eX] using this
      have hk : Λ.parts.card = e 0 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx; simpa [eX] using this
      have hsum_w : ∀ w : ℕ × ℕ → ℕ,
          (∑ i : ι, Λ.parts.count (i.1.1 + 1, i.2.1) * w (i.1.1 + 1, i.2.1)) =
            (Λ.parts.map w).sum := fun w ↦ by
        rw [← Finset.sum_image (f := fun q ↦ Λ.parts.count q * w q) (fun _ _ _ _ h ↦ hinj h),
          ← Finset.sum_subset (s₁ := Λ.parts.toFinset) (fun q hq ↦ ?_) (fun q _ hq ↦ ?_)]
        · simp_rw [← smul_eq_mul]; exact (Finset.sum_multiset_map_count Λ.parts w).symm
        · rw [Multiset.mem_toFinset] at hq
          have hpos := Λ.parts_pos hq; have := (Λ.le_of_mem_parts hq).trans (hn.trans_le heM)
          exact Finset.mem_image.mpr ⟨⟨⟨q.1 - 1, by omega⟩,
            ⟨q.2, by simpa [Nat.sub_add_cancel hpos] using Λ.parts_color hq⟩⟩,
            Finset.mem_univ _, Prod.ext (Nat.sub_add_cancel hpos) rfl⟩
        · rw [Multiset.mem_toFinset] at hq; rw [Multiset.count_eq_zero.mpr hq, zero_mul]
      ext j; rw [finsupp_sum_apply]; fin_cases j
      · simpa [v, Finsupp.smul_apply, smul_eq_mul] using (hsum_w (fun _ ↦ 1)).trans (by simp [hk])
      · simp only [Fin.mk_one, v, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Finsupp.single_eq_same, zero_add]
        exact (hsum_w Prod.fst).trans (Λ.parts_sum.trans hn)
    · have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hc; rw [finsupp_sum_apply] at h0
      simp only [Finsupp.smul_apply, smul_eq_mul, v, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, mul_one] at h0
      dsimp only [eX]; ext j; fin_cases j <;> simp [Multiset.card_sum, h0]
    · have hn : n = e 1 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx; simpa [eX] using this
      subst hn; refine Subtype.ext (congrArg (Sigma.mk _) (Combinatorics.ColoredPartition.ext ?_))
      rw [Multiset.ext]; intro q; change (∑ i : ι, Multiset.replicate
        (Λ.parts.count (i.1.1 + 1, i.2.1)) (i.1.1 + 1, i.2.1)).count q = Λ.parts.count q
      rw [Multiset.count_sum']; by_cases hq : q ∈ Λ.parts
      · have hpos := Λ.parts_pos hq; have := (Λ.le_of_mem_parts hq).trans heM
        let i₀ : ι := ⟨⟨q.1 - 1, by omega⟩,
          ⟨q.2, by simpa [Nat.sub_add_cancel hpos] using Λ.parts_color hq⟩⟩
        have hi₀ : (i₀.1.1 + 1, i₀.2.1) = q := Prod.ext (Nat.sub_add_cancel hpos) rfl
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
          simp [Multiset.count_replicate,
            show (i.1.1 + 1, i.2.1) ≠ q from fun h ↦ hi (hinj (h.trans hi₀.symm))])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp [hi₀]
      · rw [Multiset.count_eq_zero.mpr hq]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Multiset.count_replicate]; split_ifs with heq
        · subst heq; simp [Multiset.count_eq_zero.mpr hq]
        · rfl
    · refine Subtype.ext (funext fun i₀ ↦ ?_)
      change (∑ i : ι, Multiset.replicate (c i) (i.1.1 + 1, i.2.1)).count
        (i₀.1.1 + 1, i₀.2.1) = c i₀
      rw [Multiset.count_sum', Finset.sum_eq_single i₀ (fun i _ hi ↦ by
        simp [Multiset.count_replicate,
          show (i.1.1 + 1, i.2.1) ≠ (i₀.1.1 + 1, i₀.2.1) from fun h ↦ hi (hinj h)])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp
  rw [coeff_mul_congr_of_le (f₂ := ∑' c : ι → ℕ, monomial (∑ i, c i • v i) (1 : R))
    (g₂ := ∏ i : ι, (1 - monomial (v i) (1 : R))) hfib_eq (fun e he ↦ by
      rw [MvPowerSeries.coeff_tprod_of_coeff_eventually_zero
        (fun e' ↦ ⟨e' 1, fun _ hm ↦ hg_zero e' _ hm⟩) (K := M)
        (fun e' he' m hm ↦ hg_zero e' m ((he'.trans he 1).trans hm)), ← hprod_M])]
  let eqv := Fintype.equivFin ι
  let eqvArr : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) :=
    ⟨fun c' i ↦ c' (eqv i), fun c j ↦ c (eqv.symm j), fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
  rw [show (∑' c : ι → ℕ, monomial (∑ i, c i • v i) (1 : R)) = ∑' c' : Fin (Fintype.card ι) → ℕ,
      monomial (∑ j, c' j • v (eqv.symm j)) (1 : R) from by
    rw [← eqvArr.tsum_eq]; refine tsum_congr fun c' ↦ congrArg (monomial · 1) ?_
    exact Fintype.sum_equiv eqv _ _ fun i ↦ by dsimp [eqvArr]; simp,
    show (∏ i : ι, (1 - monomial (v i) (1 : R))) = ∏ j : Fin (Fintype.card ι),
      (1 - monomial (v (eqv.symm j)) (1 : R)) from Fintype.prod_equiv eqv _ _ fun _ ↦ by simp]
  exact congrArg (coeff d) (tsum_monomial_fin_mul_prod (R := R) (Fintype.card ι)
    (fun j ↦ v (eqv.symm j)) (fun j ↦ hv (eqv.symm j)))
private lemma tprod_oppositeSchmidtColors_eq {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {t r : ℕ} (ht : 2 ≤ t) (hr : 1 < r) :
    (∏' m : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (m + 1) * X 0) ^
        oppositeSchmidtColors t r (m + 1)) =
      (∏' m : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (m + 1) * X 0)) *
        (∏' a : ℕ,
          (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (a * (t - 1) + (r - 1)) * X 0)) := by
  classical
  let u : ℕ → _root_.MvPowerSeries (Fin 2) R := fun k ↦ 1 - (X 1) ^ k * X 0
  let pL : ℕ → _root_.MvPowerSeries (Fin 2) R :=
    fun m ↦ (u (m + 1)) ^ oppositeSchmidtColors t r (m + 1)
  let pB : ℕ → _root_.MvPowerSeries (Fin 2) R := fun m ↦ u (m + 1)
  let pC : ℕ → _root_.MvPowerSeries (Fin 2) R := fun a ↦ u (a * (t - 1) + (r - 1))
  have hpL : ∀ (e : Fin 2 →₀ ℕ) (m : ℕ), e 1 ≤ m → coeff e (pL m - 1) = 0 := fun e m hm ↦ by
    rw [show pL m = QAnalogue.qPochhammer
        ((X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (m + 1) * X 0) 1
        (oppositeSchmidtColors t r (m + 1)) from by simp [pL, u, QAnalogue.qPochhammer_def]]
    refine coeff_qPochhammer_sub_one_eq_zero_of_lt (fun P _ ↦ ?_) _
    rw [one_pow, mul_one, show P * ((X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (m + 1) * X 0) =
      (P * X 0) * (X 1) ^ (m + 1) from by ring]
    exact coeff_mul_X_pow_eq_zero_of_lt _ 1 (by omega)
  have hpB : ∀ (e : Fin 2 →₀ ℕ) (m : ℕ), e 1 ≤ m → coeff e (pB m - 1) = 0 := fun e m hm ↦ by
    rw [show pB m - 1 = (-X 0) * (X 1) ^ (m + 1) from by dsimp [pB, u]; ring]
    exact coeff_mul_X_pow_eq_zero_of_lt _ 1 (by omega)
  have hpC : ∀ (e : Fin 2 →₀ ℕ) (a : ℕ), e 1 < a → coeff e (pC a - 1) = 0 := fun e a ha ↦ by
    rw [show pC a - 1 = (-X 0) * (X 1) ^ (a * (t - 1) + (r - 1)) from by dsimp [pC, u]; ring]
    have := Nat.le_mul_of_pos_right a (show 0 < t - 1 by omega)
    exact coeff_mul_X_pow_eq_zero_of_lt _ 1 (by omega)
  change (∏' m, pL m) = (∏' m, pB m) * (∏' a, pC a)
  ext d; let N := d 1 + 1; let M := N * (t - 1) + (r - 2)
  have hM : d 1 < M := by have := Nat.le_mul_of_pos_right N (show 0 < t - 1 by omega); omega
  rw [coeff_tprod_eq_range_of_lt 1 (fun e m hm ↦ hpL e m hm.le) le_rfl hM,
    coeff_mul_congr_of_le
      (fun e he ↦ coeff_tprod_eq_range_of_lt 1 (fun e' m hm ↦ hpB e' m hm.le) he hM)
      (fun e he ↦ coeff_tprod_eq_range_of_lt 1 hpC he (Nat.lt_succ_self _))]
  congr 1; let P : ℕ → Prop := fun m ↦ ∃ a : ℕ, m + 1 = a * (t - 1) + (r - 1)
  have hfac : ∀ m, pL m = pB m * (if P m then u (m + 1) else 1) := fun m ↦ by
    dsimp only [pL, pB]; split_ifs with h
    · rw [oppositeSchmidtColors_of_exists h, sq]
    · rw [oppositeSchmidtColors_of_not_exists h, pow_one, mul_one]
  simp_rw [hfac, Finset.prod_mul_distrib, ← Finset.prod_filter]; congr 1
  let f : ℕ → ℕ := fun a ↦ a * (t - 1) + (r - 2)
  have hfilter : (Finset.range M).filter P = (Finset.range N).image f := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, P, f, M]
    refine ⟨fun ⟨hm, a, ha⟩ ↦ ⟨a, ?_, by omega⟩, fun ⟨a, ha, hfa⟩ ↦ ⟨?_, a, by omega⟩⟩
    · by_contra! hge; have := Nat.mul_le_mul_right (t - 1) hge; omega
    · have : (a + 1) * (t - 1) ≤ N * (t - 1) := Nat.mul_le_mul_right (t - 1) ha
      rw [Nat.add_one_mul] at this; omega
  rw [hfilter, Finset.prod_image fun a₁ _ a₂ _ h ↦
    Nat.eq_of_mul_eq_mul_right (show 0 < t - 1 by omega) (by dsimp [f] at h; omega)]
  exact Finset.prod_congr rfl fun a _ ↦ by dsimp [f, pC]; congr 1; omega

/-- **Opposite Schmidt Theorem (`Nat.card` form)**: for `2 ≤ t` and `1 < r`, the number of
partitions with first part `k` and unskipped `(t, r)`-weight `n` equals the number of `2`-colored
partitions of `n` with `k` parts where the second color only appears on parts of size
`a * (t - 1) + (r - 1)` (`a : ℕ`). -/
theorem opposite_schmidt_card_eq {t r : ℕ} (ht : 2 ≤ t) (hr : 1 < r) (k n : ℕ) :
    Nat.card { lam : _root_.YoungDiagram //
      lam.rowLen 0 = k ∧ YoungDiagram.unskippedWeight t r lam = n } =
    Nat.card { Λ : Combinatorics.ColoredPartition (oppositeSchmidtColors t r) n //
      Λ.parts.card = k } := by
  classical
  let α := oppositeSchmidtColors t r
  let e₁ : _root_.YoungDiagram → Fin 2 →₀ ℕ := fun lam ↦
    Finsupp.single 0 (lam.rowLen 0) + Finsupp.single 1 (YoungDiagram.unskippedWeight t r lam)
  let e₂ : (Σ m : ℕ, Combinatorics.ColoredPartition α m) → Fin 2 →₀ ℕ :=
    fun x ↦ Finsupp.single 0 x.2.parts.card + Finsupp.single 1 x.1
  let S₁ : _root_.MvPowerSeries (Fin 2) ℤ :=
    ∑' lam, (X 0) ^ lam.rowLen 0 * (X 1) ^ YoungDiagram.unskippedWeight t r lam
  let S₂ : _root_.MvPowerSeries (Fin 2) ℤ :=
    ∑' x : Σ m : ℕ, Combinatorics.ColoredPartition α m, (X 0) ^ x.2.parts.card * (X 1) ^ x.1
  let D : _root_.MvPowerSeries (Fin 2) ℤ := ∏' m : ℕ, (1 - (X 1) ^ (m + 1) * X 0) ^ α (m + 1)
  have h1 : S₁ * D = 1 := by
    dsimp [S₁, D, α]; rw [tprod_oppositeSchmidtColors_eq ht hr, ← mul_assoc]
    exact unskipped_corollary_mul_eq_one ht hr.le
  have h2 : S₂ * D = 1 := coloredPartition_tsum_mul_tprod α
  have hS : S₁ = S₂ := by
    calc S₁ = S₁ * (S₂ * D) := by rw [h2, mul_one]
      _ = S₂ * (S₁ * D) := by ring
      _ = S₂ := by rw [h1, mul_one]
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 n
  have hd_iff : ∀ a b : ℕ, Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = d ↔ a = k ∧ b = n :=
    fun a b ↦ ⟨fun h ↦ ⟨by have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simpa [d] using this,
        by have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simpa [d] using this⟩,
      fun ⟨ha, hb⟩ ↦ by subst ha; subst hb; rfl⟩
  have hfin₁ : ∀ e : Fin 2 →₀ ℕ, Finite { lam : _root_.YoungDiagram // e₁ lam = e } := fun e ↦ by
    have := YoungDiagram.finite_rowLen_zero_and_unskippedWeight (by omega : 1 < t) r (e 0) (e 1)
    exact Finite.of_injective (fun x : { lam // e₁ lam = e } ↦ (⟨x.1,
      by have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) x.2; simpa [e₁] using this,
      by have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) x.2; simpa [e₁] using this⟩ :
      { lam : _root_.YoungDiagram // lam.rowLen 0 = e 0 ∧
        YoungDiagram.unskippedWeight t r lam = e 1 }))
      fun _ _ h ↦ by injection h with hval; exact Subtype.ext hval
  let _ := @Fintype.ofFinite _ (hfin₁ d)
  let _ := @Fintype.ofFinite _ (finite_coloredPartition_fiber α d)
  have hc₁ : coeff d S₁ = (Nat.card { lam : _root_.YoungDiagram //
      lam.rowLen 0 = k ∧ YoungDiagram.unskippedWeight t r lam = n } : ℤ) := by
    rw [show S₁ = ∑' lam, monomial (e₁ lam) (1 : ℤ) from
        tsum_congr fun _ ↦ by simp [e₁, X_pow_eq, monomial_mul_monomial],
      MvPowerSeries.coeff_tsum_monomial_of_finite_fiber hfin₁ (fun _ ↦ (1 : ℤ)) d]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card]
    exact congrArg Nat.cast (Nat.card_congr
      (Equiv.subtypeEquivRight (α := _root_.YoungDiagram) fun _ ↦ hd_iff _ _))
  have hc₂ : coeff d S₂ = (Nat.card { Λ : Combinatorics.ColoredPartition α n //
      Λ.parts.card = k } : ℤ) := by
    rw [show S₂ = ∑' x, monomial (e₂ x) (1 : ℤ) from
        tsum_congr fun _ ↦ by simp [e₂, X_pow_eq, monomial_mul_monomial],
      MvPowerSeries.coeff_tsum_monomial_of_finite_fiber (finite_coloredPartition_fiber α)
        (fun _ ↦ (1 : ℤ)) d]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card]
    refine congrArg Nat.cast (Nat.card_congr ⟨fun ⟨⟨m, Λ⟩, hx⟩ ↦
      ⟨Λ.cast ((hd_iff _ _).mp hx).2, by simpa using ((hd_iff _ _).mp hx).1⟩,
      fun ⟨Λ, hk⟩ ↦ ⟨⟨n, Λ⟩, (hd_iff _ _).mpr ⟨hk, rfl⟩⟩, fun ⟨⟨m, Λ⟩, hx⟩ ↦ by
        have hm : m = n := ((hd_iff _ _).mp hx).2; subst hm
        exact Subtype.ext (congrArg (Sigma.mk _) (Combinatorics.ColoredPartition.cast_rfl Λ)),
      fun ⟨Λ, _⟩ ↦ by ext1; simp⟩)
  have hcoeff := congrArg (coeff d) hS; rw [hc₁, hc₂] at hcoeff; exact Nat.cast_inj.mp hcoeff

/-- `Fintype.card` right-hand-side formulation of `opposite_schmidt_card_eq`. -/
theorem opposite_schmidt_card_eq_fintype_card {t r : ℕ} (ht : 2 ≤ t) (hr : 1 < r) (k n : ℕ) :
    Nat.card { lam : _root_.YoungDiagram //
      lam.rowLen 0 = k ∧ YoungDiagram.unskippedWeight t r lam = n } =
    Fintype.card { Λ : Combinatorics.ColoredPartition (oppositeSchmidtColors t r) n //
      Λ.parts.card = k } := by
  rw [opposite_schmidt_card_eq ht hr k n, Nat.card_eq_fintype_card]

/-! ### Explicit modified color-conjugate bijection (`oppositeSchmidtEquiv`) -/

private def unskipIdx (R T i : ℕ) : ℕ :=
  if i < R then i else i + (i - R) / T + 1

private def invUnskipIdx (R T u : ℕ) : ℕ :=
  if u < R then u else u - ((u - R) / (T + 1) + 1)

private lemma unskipIdx_zero {R : ℕ} (hR : 1 ≤ R) (T : ℕ) : unskipIdx R T 0 = 0 := by
  dsimp [unskipIdx]; split_ifs <;> omega

private lemma unskipIdx_strictMono (R T : ℕ) : StrictMono (unskipIdx R T) := by
  intro i j hij; dsimp [unskipIdx]
  split_ifs with hi hj hj
  · exact hij
  · have := Nat.zero_le ((j - R) / T); omega
  · omega
  · have := Nat.div_le_div_right (c := T) (by omega : i - R ≤ j - R); omega

private lemma unskipIdx_add_mul (R : ℕ) {T : ℕ} (hT : 1 ≤ T) (a : ℕ) :
    unskipIdx R T (R + a * T) = a * (T + 1) + R + 1 := by
  dsimp [unskipIdx]; rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel_left,
    Nat.mul_div_cancel _ hT]; ring

private lemma unskipIdx_add_mul_sub_one {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) (a : ℕ) :
    unskipIdx R T (R + a * T - 1) = a * (T + 1) + R - 1 := by
  rcases a with _ | a
  · dsimp [unskipIdx]; rw [ite_eq_left_iff.mpr (by omega)]; omega
  · have h1 : (a + 1) * T = T * a + T := by ring
    have hdiv : (T * a + (T - 1)) / T = a := by
      rw [Nat.mul_add_div hT, Nat.div_eq_of_lt (by omega : T - 1 < T), add_zero]
    dsimp [unskipIdx]
    rw [ite_eq_right_iff.mpr (by omega), Nat.sub_right_comm, Nat.add_sub_cancel_left,
      show (a + 1) * T - 1 = T * a + (T - 1) by omega, hdiv, Nat.add_comm R ((a + 1) * T)]
    have hmul : (a + 1) * T + a + 1 = (a + 1) * (T + 1) := by ring
    omega

private lemma unskipIdx_ne_skip (R : ℕ) {T : ℕ} (hT : 1 ≤ T) (i a : ℕ) :
    unskipIdx R T i ≠ a * (T + 1) + R := by
  dsimp [unskipIdx]; split_ifs with hi
  · omega
  · intro heq
    have h1 : (i - R) / T * T ≤ i - R := Nat.div_mul_le_self (i - R) T
    have h2 : i - R < ((i - R) / T + 1) * T := by
      have := Nat.lt_mul_div_succ (i - R) hT; ring_nf at this ⊢; omega
    have h3 : (i - R) / T * (T + 1) = (i - R) / T * T + (i - R) / T := by ring
    have h4 : ((i - R) / T + 1) * (T + 1) = ((i - R) / T + 1) * T + (i - R) / T + 1 := by ring
    have hlt1 : (i - R) / T < a := by
      by_contra! hle; have := Nat.mul_le_mul_right (T + 1) hle; omega
    have hlt2 : a < (i - R) / T + 1 := by
      by_contra! hle; have := Nat.mul_le_mul_right (T + 1) hle; omega
    omega

private lemma eq_mul_add_of_mod_eq_zero {R M u : ℕ} (h : R ≤ u ∧ (u - R) % M = 0) :
    u = ((u - R) / M) * M + R := by
  have hdm : M * ((u - R) / M) + (u - R) % M = u - R := Nat.div_add_mod (u - R) M
  have hcomm : M * ((u - R) / M) = ((u - R) / M) * M := by ring
  omega

private lemma unskipIdx_invUnskipIdx (R : ℕ) {T : ℕ} (hT : 1 ≤ T) {u : ℕ}
    (hu : ∀ a : ℕ, u ≠ a * (T + 1) + R) : unskipIdx R T (invUnskipIdx R T u) = u := by
  by_cases hlt : u < R
  · dsimp [invUnskipIdx, unskipIdx]; split_ifs; omega
  · let q := (u - R) / (T + 1); let rem := (u - R) % (T + 1)
    have hdm : (T + 1) * q + rem = u - R := Nat.div_add_mod (u - R) (T + 1)
    have hrem_lt : rem < T + 1 := Nat.mod_lt (u - R) (by omega)
    have hq1 : (T + 1) * q = q * (T + 1) := by ring
    have hq2 : (T + 1) * q = T * q + q := by ring
    have hrem_pos : 1 ≤ rem := by by_contra! h0; exact hu q (by omega)
    have hsub : (u - (q + 1)) - R = T * q + (rem - 1) := by omega
    have hdiv : (T * q + (rem - 1)) / T = q := by
      rw [Nat.mul_add_div hT, Nat.div_eq_of_lt (by omega : rem - 1 < T), add_zero]
    dsimp [invUnskipIdx, unskipIdx]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
      ite_eq_right_iff.mpr (by omega), hsub, hdiv]; omega

private lemma unskipIdx_invUnskipIdx_of_not {R T u : ℕ} (hT : 1 ≤ T)
    (h : ¬ (R ≤ u ∧ (u - R) % (T + 1) = 0)) : unskipIdx R T (invUnskipIdx R T u) = u :=
  unskipIdx_invUnskipIdx R hT fun a ha ↦ h ⟨by omega, by
    rw [ha, Nat.add_sub_cancel_right, Nat.mul_mod_left]⟩

private lemma invUnskipIdx_unskipIdx (R : ℕ) {T : ℕ} (hT : 1 ≤ T) (i : ℕ) :
    invUnskipIdx R T (unskipIdx R T i) = i :=
  (unskipIdx_strictMono R T).injective (unskipIdx_invUnskipIdx R hT (unskipIdx_ne_skip R hT i))

private def diagOfSeq (K : ℕ) (f : ℕ → ℕ) (hf : Antitone f) : _root_.YoungDiagram :=
  _root_.YoungDiagram.ofRowLensFin (fun i : Fin K ↦ f i.1) (fun _ _ h ↦ hf h)

private lemma rowLen_diagOfSeq {K : ℕ} {f : ℕ → ℕ} (hf : Antitone f)
    (hK : ∀ i, K ≤ i → f i = 0) (i : ℕ) : (diagOfSeq K f hf).rowLen i = f i := by
  by_cases hi : i < K
  · exact _root_.YoungDiagram.rowLen_ofRowLensFin (fun j : Fin K ↦ f j.1) _ ⟨i, hi⟩
  · exact (_root_.YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le (fun j : Fin K ↦ f j.1) _
      (not_lt.mp hi)).trans (hK i (not_lt.mp hi)).symm

private lemma card_diagOfSeq {K : ℕ} {f : ℕ → ℕ} (hf : Antitone f) :
    (diagOfSeq K f hf).card = ∑ i ∈ Finset.range K, f i :=
  (_root_.YoungDiagram.card_ofRowLensFin (fun j : Fin K ↦ f j.1) _).trans
    (Fin.sum_univ_eq_sum_range f K)

private def unskipDiag (R T : ℕ) (lam : _root_.YoungDiagram) : _root_.YoungDiagram :=
  diagOfSeq (lam.colLen 0) (fun i ↦ lam.rowLen (unskipIdx R T i))
    fun _ _ h ↦ lam.rowLen_anti _ _ ((unskipIdx_strictMono R T).monotone h)

private lemma rowLen_unskipDiag (R T : ℕ) (lam : _root_.YoungDiagram) (i : ℕ) :
    (unskipDiag R T lam).rowLen i = lam.rowLen (unskipIdx R T i) :=
  rowLen_diagOfSeq _ (fun j hj ↦ _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le
    (hj.trans ((unskipIdx_strictMono R T).id_le j))) i

private lemma sum_unskipIdx_add_skip (R : ℕ) {T : ℕ} (hT : 1 ≤ T) (lam : _root_.YoungDiagram)
    (M : ℕ) :
    (∑ i ∈ Finset.range (R + M * T), lam.rowLen (unskipIdx R T i)) +
      (∑ a ∈ Finset.range M, lam.rowLen (a * (T + 1) + R)) =
    ∑ u ∈ Finset.range (M * (T + 1) + R), lam.rowLen u := by
  induction M with
  | zero =>
    simp only [Nat.zero_mul, add_zero, Finset.range_zero, Finset.sum_empty, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ by
      dsimp [unskipIdx]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h]
  | succ M ih =>
    rw [show R + (M + 1) * T = (R + M * T) + T by ring, Finset.sum_range_add,
      Finset.sum_range_succ]
    conv_rhs =>
      rw [show (M + 1) * (T + 1) + R = (M * (T + 1) + R) + (T + 1) by ring,
        Finset.sum_range_add, Finset.sum_range_succ', add_zero]
    have htail : (∑ j ∈ Finset.range T, lam.rowLen (unskipIdx R T (R + M * T + j))) =
        ∑ j ∈ Finset.range T, lam.rowLen (M * (T + 1) + R + (j + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjT := Finset.mem_range.mp hj
      have hdiv : ((R + M * T + j) - R) / T = M := by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_comm M T, Nat.mul_add_div hT,
          Nat.div_eq_of_lt hjT, add_zero]
      dsimp [unskipIdx]; rw [ite_eq_right_iff.mpr (by omega), hdiv]; congr 1; ring
    rw [htail]; omega

private lemma card_unskipDiag {t r : ℕ} (ht : 2 ≤ t) (lam : _root_.YoungDiagram) :
    (unskipDiag (r - 1) (t - 1) lam).card = YoungDiagram.unskippedWeight t r lam := by
  have hT : 1 ≤ t - 1 := by omega
  have ht1 : 1 ≤ t := by omega
  have ht_eq : (t - 1) + 1 = t := Nat.sub_add_cancel ht1
  let M := lam.colLen 0 + 1
  have hM1 : (unskipDiag (r - 1) (t - 1) lam).colLen 0 ≤ (r - 1) + M * (t - 1) :=
    (_root_.YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans
      (by have := Nat.le_mul_of_pos_right M hT; omega)
  have hM2 : lam.colLen 0 ≤ M * ((t - 1) + 1) + (r - 1) := by
    rw [ht_eq]; have := Nat.le_mul_of_pos_right M ht1; omega
  rw [_root_.YoungDiagram.card_eq_sum_range_rowLen _ hM1]; simp_rw [rowLen_unskipDiag]
  have hsum := sum_unskipIdx_add_skip (r - 1) hT lam M
  have hcard : lam.card = ∑ u ∈ Finset.range (M * ((t - 1) + 1) + (r - 1)), lam.rowLen u :=
    _root_.YoungDiagram.card_eq_sum_range_rowLen lam hM2
  have hsch : YoungDiagram.schmidtWeight t r lam =
      ∑ a ∈ Finset.range M, lam.rowLen (a * ((t - 1) + 1) + (r - 1)) := by
    simp only [ht_eq] at hM2 ⊢; exact YoungDiagram.schmidtWeight_eq_sum_range_of_le ht1 lam hM2
  rw [YoungDiagram.unskippedWeight_def]; omega

private def tailSum (n : ℕ) (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ m ∈ Finset.Ico (i + 1) (n + 1), c m

private lemma tailSum_anti (n : ℕ) (c : ℕ → ℕ) : Antitone (tailSum n c) := fun _ _ h ↦
  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (Nat.add_le_add_right h 1))

private lemma tailSum_eq_zero_of_le (n : ℕ) (c : ℕ → ℕ) {i : ℕ} (hi : n ≤ i) :
    tailSum n c i = 0 := by
  simp [tailSum, Finset.Ico_eq_empty_of_le (by omega : n + 1 ≤ i + 1)]

private lemma tailSum_sub_succ (n : ℕ) (c : ℕ → ℕ) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    tailSum n c (m - 1) - tailSum n c m = c m := by
  rw [tailSum, tailSum, Nat.sub_add_cancel hm1,
    ← Finset.sum_Ico_consecutive c (by omega : m ≤ m + 1) (by omega : m + 1 ≤ n + 1),
    Nat.Ico_succ_singleton, Finset.sum_singleton, Nat.add_sub_cancel]

private lemma sum_range_tailSum (n : ℕ) (c : ℕ → ℕ) :
    ∑ i ∈ Finset.range n, tailSum n c i = ∑ m ∈ Finset.Ico 1 (n + 1), m * c m := by
  induction n with
  | zero => simp [tailSum]
  | succ n ih =>
    have hlast : tailSum (n + 1) c n = c (n + 1) := by
      simp [tailSum, Nat.Ico_succ_singleton]
    have hstep : ∀ i ∈ Finset.range n, tailSum (n + 1) c i = tailSum n c i + c (n + 1) := by
      intro i hi; have := Finset.mem_range.mp hi
      simp [tailSum, Finset.sum_Ico_succ_top (by omega : i + 1 ≤ n + 1)]
    rw [Finset.sum_range_succ, hlast, Finset.sum_congr rfl hstep, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, smul_eq_mul, ih,
      Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
    ring

private lemma rowLen_eq_zero_of_card_le {τ : _root_.YoungDiagram} {n j : ℕ}
    (hτ : τ.card ≤ n) (hj : n ≤ j) : τ.rowLen j = 0 := by
  by_contra hne
  have hcell : (j, 0) ∈ τ := _root_.YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
  have hsub : (Finset.range (j + 1)).image (fun a ↦ (a, 0)) ⊆ τ.cells := by
    intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (_root_.YoungDiagram.mem_cells _).mpr
      (τ.up_left_mem (by have := Finset.mem_range.mp ha; omega) le_rfl hcell)
  have hcard : ((Finset.range (j + 1)).image (fun a ↦ (a, 0))).card ≤ τ.card :=
    Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_range] at hcard
  omega

private lemma tailSum_rowLen_diff {τ : _root_.YoungDiagram} {n : ℕ} (hτ : τ.card ≤ n) (i : ℕ) :
    tailSum n (fun m ↦ τ.rowLen (m - 1) - τ.rowLen m) i = τ.rowLen i := by
  have hgen : ∀ m, i ≤ m →
      tailSum m (fun j ↦ τ.rowLen (j - 1) - τ.rowLen j) i = τ.rowLen i - τ.rowLen m := by
    intro m; induction m with
    | zero => intro him; simp [tailSum, Nat.le_zero.mp him]
    | succ m ih =>
      intro him; rcases eq_or_lt_of_le him with rfl | hlt
      · simp [tailSum]
      · rw [tailSum, Finset.sum_Ico_succ_top (by omega : i + 1 ≤ m + 1), ← tailSum,
          ih (Nat.lt_succ_iff.mp hlt), Nat.add_sub_cancel]
        have h1 := τ.rowLen_anti i m (Nat.lt_succ_iff.mp hlt)
        have h2 := τ.rowLen_anti m (m + 1) (Nat.le_succ m)
        omega
  by_cases hi : n ≤ i
  · rw [tailSum_eq_zero_of_le n _ hi, rowLen_eq_zero_of_card_le hτ hi]
  · rw [hgen n (by omega), rowLen_eq_zero_of_card_le hτ le_rfl, Nat.sub_zero]

private lemma count_fst_eq_add_count (s : Multiset (ℕ × ℕ)) (hs : ∀ p ∈ s, p.2 < 2) (m : ℕ) :
    (s.map Prod.fst).count m = s.count (m, 0) + s.count (m, 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have hp : p.2 = 0 ∨ p.2 = 1 := by have := hs p (Multiset.mem_cons_self _ _); omega
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, Multiset.count_cons,
      ih fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq)]
    rcases p with ⟨a, b⟩; dsimp only at hp
    by_cases ham : a = m <;> rcases hp with rfl | rfl <;> simp [ham] <;> omega

private lemma sum_Ico_count_eq_card {s : Multiset ℕ} {n : ℕ}
    (hs : ∀ m ∈ s, 1 ≤ m ∧ m ≤ n) :
    ∑ m ∈ Finset.Ico 1 (n + 1), s.count m = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    simp only [Multiset.count_cons, Multiset.card_cons, Finset.sum_add_distrib]
    rw [ih fun m hm ↦ hs m (Multiset.mem_cons_of_mem hm), Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mpr ⟨ha.1, by omega⟩) h]

private lemma sum_Ico_mul_count_eq_sum {s : Multiset ℕ} {n : ℕ}
    (hs : ∀ m ∈ s, 1 ≤ m ∧ m ≤ n) :
    ∑ m ∈ Finset.Ico 1 (n + 1), m * s.count m = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    simp only [Multiset.count_cons, Multiset.sum_cons, mul_add, Finset.sum_add_distrib,
      mul_ite, mul_one, mul_zero]
    rw [ih fun m hm ↦ hs m (Multiset.mem_cons_of_mem hm), Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mpr ⟨ha.1, by omega⟩) h,
      add_comm]

/-- **Opposite Schmidt Bijection**: explicit bijection between
partitions with first part `k` and unskipped `(t, r)`-weight `n` and `2`-colored partitions of `n`
with `k` parts where the second color only appears on parts of size `a * (t - 1) + (r - 1)`
(`2 ≤ t`, `1 < r`). Parts `λ_{at+r}` color parts `λ_{a(t-1)+r-1}` in the unskipped diagram. -/
def oppositeSchmidtEquiv {t r : ℕ} (ht : 2 ≤ t) (hr : 1 < r) (k n : ℕ) :
    { lam : _root_.YoungDiagram //
      lam.rowLen 0 = k ∧ YoungDiagram.unskippedWeight t r lam = n } ≃
    { Λ : Combinatorics.ColoredPartition (oppositeSchmidtColors t r) n //
      Λ.parts.card = k } := by
  rcases r with _ | R; · omega
  rcases t with _ | T; · omega
  have hT : 1 ≤ T := by omega
  have hR : 1 ≤ R := by omega
  let secCount (lam : _root_.YoungDiagram) (m : ℕ) : ℕ :=
    if R ≤ m ∧ (m - R) % T = 0 then
      let a := (m - R) / T
      lam.rowLen (a * (T + 1) + R) - lam.rowLen (a * (T + 1) + R + 1)
    else 0
  have hsec_ex : ∀ lam m, 0 < secCount lam m → ∃ a : ℕ, m = a * T + R := by
    intro lam m hpos; dsimp [secCount] at hpos; split_ifs at hpos with h
    · exact ⟨(m - R) / T, eq_mul_add_of_mod_eq_zero h⟩
    · omega
  have hsec_le : ∀ lam m, secCount lam m ≤
      (unskipDiag R T lam).rowLen (m - 1) - (unskipDiag R T lam).rowLen m := by
    intro lam m; dsimp [secCount]; split_ifs with h
    · set a := (m - R) / T
      have hma : m = a * T + R := eq_mul_add_of_mod_eq_zero h
      have hm : m = R + a * T := by omega
      rw [rowLen_unskipDiag, rowLen_unskipDiag, hm, unskipIdx_add_mul_sub_one hR hT a,
        unskipIdx_add_mul R hT a]
      have hanti₁ := lam.rowLen_anti (a * (T + 1) + R - 1) (a * (T + 1) + R) (by omega)
      have hanti₂ := lam.rowLen_anti (a * (T + 1) + R) (a * (T + 1) + R + 1) (by omega)
      omega
    · exact Nat.zero_le _
  let toParts (lam : _root_.YoungDiagram) : Multiset (ℕ × ℕ) :=
    ∑ m ∈ Finset.Ico 1 (n + 1),
      (Multiset.replicate
          (((unskipDiag R T lam).rowLen (m - 1) - (unskipDiag R T lam).rowLen m) -
            secCount lam m) (m, 0) +
        Multiset.replicate (secCount lam m) (m, 1))
  have htoParts_count : ∀ lam m col,
      (toParts lam).count (m, col) =
        if 1 ≤ m ∧ m ≤ n then
          if col = 0 then
            ((unskipDiag R T lam).rowLen (m - 1) - (unskipDiag R T lam).rowLen m) -
              secCount lam m
          else if col = 1 then secCount lam m else 0
        else 0 := by
    intro lam m col; dsimp [toParts]; rw [Multiset.count_sum']
    by_cases hm : 1 ≤ m ∧ m ≤ n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, Finset.sum_eq_single m
        (fun j _ hjm ↦ by
          rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
          simp [show (j, 0) ≠ (m, col) from fun h ↦ hjm (Prod.mk.inj h).1,
            show (j, 1) ≠ (m, col) from fun h ↦ hjm (Prod.mk.inj h).1])
        (fun hnot ↦ absurd (Finset.mem_Ico.mpr ⟨hm.1, by omega⟩) hnot)]
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      rcases col with _ | _ | col <;> simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]; refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' := Finset.mem_Ico.mp hj
      have hjm : j ≠ m := fun h ↦ hm ⟨h ▸ hj'.1, by omega⟩
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      simp [show (j, 0) ≠ (m, col) from fun h ↦ hjm (Prod.mk.inj h).1,
        show (j, 1) ≠ (m, col) from fun h ↦ hjm (Prod.mk.inj h).1]
  have htoParts_cnt : ∀ lam m, 1 ≤ m → m ≤ n →
      ((toParts lam).map Prod.fst).count m =
        (unskipDiag R T lam).rowLen (m - 1) - (unskipDiag R T lam).rowLen m := by
    intro lam m hm1 hmn
    have hcol2 : ∀ p ∈ toParts lam, p.2 < 2 := fun p hp ↦ by
      rw [← Multiset.count_pos] at hp; rcases p with ⟨m', col⟩; rw [htoParts_count] at hp
      split_ifs at hp <;> omega
    rw [count_fst_eq_add_count (toParts lam) hcol2, htoParts_count, htoParts_count]
    simp only [hm1, hmn, and_self, ↓reduceIte,
      one_ne_zero]; exact Nat.sub_add_cancel (hsec_le lam m)
  let fromRow (Λ : Combinatorics.ColoredPartition (oppositeSchmidtColors (T + 1) (R + 1)) n)
      (u : ℕ) : ℕ :=
    if R ≤ u ∧ (u - R) % (T + 1) = 0 then
      let a := (u - R) / (T + 1); let m := a * T + R
      tailSum n (fun j ↦ Λ.parts.count (j, 0) + Λ.parts.count (j, 1)) m + Λ.parts.count (m, 1)
    else
      tailSum n (fun j ↦ Λ.parts.count (j, 0) + Λ.parts.count (j, 1)) (invUnskipIdx R T u)
  have hfromRow_skip : ∀ Λ a,
      fromRow Λ (a * (T + 1) + R) =
        tailSum n (fun j ↦ Λ.parts.count (j, 0) + Λ.parts.count (j, 1)) (a * T + R) +
          Λ.parts.count (a * T + R, 1) := by
    intro Λ a; dsimp [fromRow]
    have hcond : R ≤ a * (T + 1) + R ∧ ((a * (T + 1) + R) - R) % (T + 1) = 0 :=
      ⟨by omega, by rw [Nat.add_sub_cancel_right, Nat.mul_mod_left]⟩
    have ha : ((a * (T + 1) + R) - R) / (T + 1) = a := by
      rw [Nat.add_sub_cancel_right, Nat.mul_div_cancel _ (by omega : 0 < T + 1)]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]; simp only [ha]
  have hfromRow_unskip : ∀ Λ i,
      fromRow Λ (unskipIdx R T i) =
        tailSum n (fun j ↦ Λ.parts.count (j, 0) + Λ.parts.count (j, 1)) i := by
    intro Λ i; dsimp [fromRow]
    have hnot : ¬ (R ≤ unskipIdx R T i ∧ (unskipIdx R T i - R) % (T + 1) = 0) :=
      fun h ↦ unskipIdx_ne_skip R hT i _ (eq_mul_add_of_mod_eq_zero h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, invUnskipIdx_unskipIdx R hT i]
  have hfromRow_anti : ∀ Λ, Antitone (fromRow Λ) := by
    intro Λ; refine antitone_nat_of_succ_le fun u ↦ ?_
    let c := fun j ↦ Λ.parts.count (j, 0) + Λ.parts.count (j, 1)
    by_cases h1 : R ≤ u ∧ (u - R) % (T + 1) = 0
    · set a := (u - R) / (T + 1); have hu : u = a * (T + 1) + R := eq_mul_add_of_mod_eq_zero h1
      have hu1 : u + 1 = unskipIdx R T (R + a * T) := by rw [hu, unskipIdx_add_mul R hT a]
      conv_lhs => rw [hu1]
      conv_rhs => rw [hu]
      rw [hfromRow_skip, hfromRow_unskip, Nat.add_comm R (a * T)]; exact Nat.le_add_right _ _
    · by_cases h2 : R ≤ u + 1 ∧ (u + 1 - R) % (T + 1) = 0
      · set a := (u + 1 - R) / (T + 1)
        have hu1 : u + 1 = a * (T + 1) + R := eq_mul_add_of_mod_eq_zero h2
        have hu : u = unskipIdx R T (R + a * T - 1) := by
          rw [unskipIdx_add_mul_sub_one hR hT a]; omega
        rw [hu1, hu, hfromRow_skip, hfromRow_unskip]
        by_cases hmn : a * T + R ≤ n
        · have hsub := tailSum_sub_succ n c (by omega : 1 ≤ a * T + R) hmn
          have hanti := tailSum_anti n c (Nat.sub_le (a * T + R) 1)
          rw [show R + a * T - 1 = a * T + R - 1 by omega]; dsimp [c] at hsub hanti ⊢; omega
        · rw [tailSum_eq_zero_of_le n c (by omega),
            Multiset.count_eq_zero.mpr fun hmem ↦ hmn (Λ.le_of_mem_parts hmem), add_zero]
          exact Nat.zero_le _
      · have hiu := unskipIdx_invUnskipIdx_of_not hT h1
        have hiu1 := unskipIdx_invUnskipIdx_of_not hT h2
        have hle_idx : invUnskipIdx R T u ≤ invUnskipIdx R T (u + 1) := by
          by_contra! hgt; have := (unskipIdx_strictMono R T) hgt; omega
        have hsucc : unskipIdx R T (invUnskipIdx R T u) + 1 =
            unskipIdx R T (invUnskipIdx R T (u + 1)) := by omega
        rw [← hiu, hsucc, hfromRow_unskip, hfromRow_unskip]; exact tailSum_anti n c hle_idx
  have hfromRow_zero : ∀ Λ u, n * (T + 1) + R ≤ u → fromRow Λ u = 0 := by
    intro Λ u hu; let c := fun j ↦ Λ.parts.count (j, 0) + Λ.parts.count (j, 1)
    by_cases h1 : R ≤ u ∧ (u - R) % (T + 1) = 0
    · set a := (u - R) / (T + 1); have hua : u = a * (T + 1) + R := eq_mul_add_of_mod_eq_zero h1
      have ha_ge : n ≤ a := by
        by_contra! hlt
        have := Nat.mul_le_mul_right (T + 1) (Nat.succ_le_of_lt hlt)
        rw [Nat.add_one_mul] at this; omega
      have hm_gt : n < a * T + R := by have := Nat.le_mul_of_pos_right a hT; omega
      rw [hua, hfromRow_skip, tailSum_eq_zero_of_le n c hm_gt.le,
        Multiset.count_eq_zero.mpr fun hmem ↦ (not_le.mpr hm_gt) (Λ.le_of_mem_parts hmem)]
    · have hiu := unskipIdx_invUnskipIdx_of_not hT h1
      have hi_ge : n ≤ invUnskipIdx R T u := by
        by_contra! hlt
        have hle2 : unskipIdx R T (invUnskipIdx R T u) ≤ 2 * (invUnskipIdx R T u) + 1 := by
          dsimp [unskipIdx]; split_ifs
          · omega
          · have := Nat.div_le_self (invUnskipIdx R T u - R) T; omega
        have := Nat.mul_le_mul_left n (by omega : 2 ≤ T + 1); omega
      rw [← hiu, hfromRow_unskip, tailSum_eq_zero_of_le n c hi_ge]
  refine
    { toFun := fun ⟨lam, hk, hn⟩ ↦
        have hτ_card : (unskipDiag R T lam).card = n := by
          have hc := card_unskipDiag (r := R + 1) ht lam
          simp only [Nat.add_sub_cancel] at hc; exact hc.trans hn
        have hτ_diff : ∀ i, tailSum n
            (fun m ↦ (unskipDiag R T lam).rowLen (m - 1) - (unskipDiag R T lam).rowLen m) i =
            (unskipDiag R T lam).rowLen i := tailSum_rowLen_diff hτ_card.le
        have hpos_le : ∀ m ∈ (toParts lam).map Prod.fst, 1 ≤ m ∧ m ≤ n := fun m hm ↦ by
          obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hm; rw [← Multiset.count_pos] at hp
          rcases p with ⟨m', col⟩; rw [htoParts_count] at hp; split_ifs at hp with hm' <;> omega
        ⟨{ parts := toParts lam
           parts_pos := fun {p} hp ↦ by
             rw [← Multiset.count_pos] at hp; rcases p with ⟨m, col⟩; rw [htoParts_count] at hp
             split_ifs at hp with hm <;> omega
           parts_color := fun {p} hp ↦ by
             rw [← Multiset.count_pos] at hp; rcases p with ⟨m, col⟩; rw [htoParts_count] at hp
             split_ifs at hp with hm hc0 hc1
             · subst hc0; simp only; by_cases hex : ∃ a : ℕ, m = a * T + R
               · rw [oppositeSchmidtColors_of_exists hex]; decide
               · rw [oppositeSchmidtColors_of_not_exists hex]; decide
             · subst hc1; simp only; rw [oppositeSchmidtColors_of_exists (hsec_ex lam m hp)]; decide
             · omega
             · omega
           parts_sum := by
             have hcol : (unskipDiag R T lam).colLen 0 ≤ n := by
               by_contra! hlt
               have hpos : 0 < (unskipDiag R T lam).rowLen n :=
                 _root_.YoungDiagram.mem_iff_lt_rowLen.mp
                   (_root_.YoungDiagram.mem_iff_lt_colLen.mpr hlt)
               have := rowLen_eq_zero_of_card_le hτ_card.le le_rfl; omega
             rw [← sum_Ico_mul_count_eq_sum hpos_le,
               Finset.sum_congr rfl fun m hm ↦ by
                 have hm' := Finset.mem_Ico.mp hm; rw [htoParts_cnt lam m hm'.1 (by omega)],
               ← sum_range_tailSum, Finset.sum_congr rfl fun i _ ↦ hτ_diff i,
               ← _root_.YoungDiagram.card_eq_sum_range_rowLen _ hcol, hτ_card] },
         by rw [← Multiset.card_map Prod.fst, ← sum_Ico_count_eq_card hpos_le,
              Finset.sum_congr rfl fun m hm ↦ by
                have hm' := Finset.mem_Ico.mp hm; rw [htoParts_cnt lam m hm'.1 (by omega)],
              ← tailSum, hτ_diff 0, rowLen_unskipDiag, unskipIdx_zero hR T, hk]⟩
      invFun := fun ⟨Λ, hk⟩ ↦
        have hcol2 : ∀ p ∈ Λ.parts, p.2 < 2 := fun p hp ↦ by
          have hc := Λ.parts_color hp
          by_cases hex : ∃ a : ℕ, p.1 = a * T + R
          · rw [oppositeSchmidtColors_of_exists hex] at hc; exact hc
          · rw [oppositeSchmidtColors_of_not_exists hex] at hc; omega
        have hpos_le : ∀ m ∈ Λ.parts.map Prod.fst, 1 ≤ m ∧ m ≤ n := fun m hm ↦ by
          obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hm
          exact ⟨Λ.parts_pos hp, Λ.le_of_mem_parts hp⟩
        let lam := diagOfSeq (n * (T + 1) + R) (fromRow Λ) (hfromRow_anti Λ)
        have hlam_row : ∀ u, lam.rowLen u = fromRow Λ u :=
          rowLen_diagOfSeq (hfromRow_anti Λ) (hfromRow_zero Λ)
        ⟨lam,
         by rw [hlam_row, ← unskipIdx_zero hR T, hfromRow_unskip]; dsimp [tailSum]
            simp_rw [← count_fst_eq_add_count Λ.parts hcol2]
            rw [sum_Ico_count_eq_card hpos_le, Multiset.card_map, hk],
         by rw [← card_unskipDiag ht lam]; simp only [Nat.add_sub_cancel]
            have hunskip_eq : unskipDiag R T lam =
                diagOfSeq n (tailSum n (fun j ↦ Λ.parts.count (j, 0) + Λ.parts.count (j, 1)))
                  (tailSum_anti n _) := _root_.YoungDiagram.rowLen_injective (funext fun i ↦ by
              rw [rowLen_unskipDiag, hlam_row, hfromRow_unskip,
                rowLen_diagOfSeq (tailSum_anti n _) (fun j hj ↦ tailSum_eq_zero_of_le n _ hj)])
            rw [hunskip_eq, card_diagOfSeq, sum_range_tailSum]
            simp_rw [← count_fst_eq_add_count Λ.parts hcol2]
            exact (sum_Ico_mul_count_eq_sum hpos_le).trans Λ.parts_sum⟩
      left_inv := fun ⟨lam, _, hn⟩ ↦ by
        refine Subtype.ext (_root_.YoungDiagram.rowLen_injective (funext fun u ↦ ?_))
        rw [rowLen_diagOfSeq (hfromRow_anti _) (hfromRow_zero _)]
        have hτ_card : (unskipDiag R T lam).card = n := by
          have hc := card_unskipDiag (r := R + 1) ht lam
          simp only [Nat.add_sub_cancel] at hc; exact hc.trans hn
        have htail_eq : ∀ i,
            tailSum n (fun j ↦ (toParts lam).count (j, 0) + (toParts lam).count (j, 1)) i =
              lam.rowLen (unskipIdx R T i) := fun i ↦ by
          rw [← rowLen_unskipDiag R T lam i, ← tailSum_rowLen_diff hτ_card.le i]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' := Finset.mem_Ico.mp hj; dsimp only
          rw [htoParts_count, htoParts_count]
          simp only [show 1 ≤ j by omega, show j ≤ n by omega, and_self, ↓reduceIte, one_ne_zero]
          exact Nat.sub_add_cancel (hsec_le lam j)
        by_cases h1 : R ≤ u ∧ (u - R) % (T + 1) = 0
        · set a := (u - R) / (T + 1); have hua : u = a * (T + 1) + R := eq_mul_add_of_mod_eq_zero h1
          rw [hua, hfromRow_skip, htail_eq, Nat.add_comm (a * T) R, unskipIdx_add_mul R hT a]
          have hanti := lam.rowLen_anti (a * (T + 1) + R) (a * (T + 1) + R + 1) (by omega)
          by_cases hmn : a * T + R ≤ n
          · rw [htoParts_count, ite_eq_left_iff.mpr (by omega)]
            simp only [one_ne_zero, ↓reduceIte]; dsimp [secCount]
            have hcond : R ≤ R + a * T ∧ (R + a * T - R) % T = 0 :=
              ⟨by omega, by rw [Nat.add_sub_cancel_left, Nat.mul_mod_left]⟩
            have ha' : (R + a * T - R) / T = a := by
              rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hT]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]; simp only [ha']; omega
          · have hτ_m : lam.rowLen (a * (T + 1) + R + 1) = 0 := by
              rw [← unskipIdx_add_mul R hT a, Nat.add_comm R (a * T), ← rowLen_unskipDiag]
              exact rowLen_eq_zero_of_card_le hτ_card.le (by omega)
            have hτ_m1 : lam.rowLen (a * (T + 1) + R - 1) = 0 := by
              rw [← unskipIdx_add_mul_sub_one hR hT a, ← rowLen_unskipDiag]
              exact rowLen_eq_zero_of_card_le hτ_card.le (by omega)
            have hanti₀ := lam.rowLen_anti (a * (T + 1) + R - 1) (a * (T + 1) + R) (by omega)
            rw [htoParts_count, ite_eq_right_iff.mpr (by omega)]; dsimp only; omega
        · have hiu := unskipIdx_invUnskipIdx_of_not hT h1
          nth_rw 1 [← hiu]; rw [hfromRow_unskip, htail_eq, hiu]
      right_inv := fun ⟨Λ, _⟩ ↦ by
        refine Subtype.ext (Combinatorics.ColoredPartition.ext (Multiset.ext.mpr fun ⟨m, col⟩ ↦ ?_))
        let lam := diagOfSeq (n * (T + 1) + R) (fromRow Λ) (hfromRow_anti Λ)
        have hlam_row : ∀ u, lam.rowLen u = fromRow Λ u :=
          rowLen_diagOfSeq (hfromRow_anti Λ) (hfromRow_zero Λ)
        rw [htoParts_count]
        by_cases hm : 1 ≤ m ∧ m ≤ n
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
          have hmult : (unskipDiag R T lam).rowLen (m - 1) - (unskipDiag R T lam).rowLen m =
              Λ.parts.count (m, 0) + Λ.parts.count (m, 1) := by
            rw [rowLen_unskipDiag, rowLen_unskipDiag, hlam_row, hlam_row,
              hfromRow_unskip, hfromRow_unskip]
            exact tailSum_sub_succ n _ hm.1 hm.2
          have hsec : secCount lam m = Λ.parts.count (m, 1) := by
            dsimp [secCount]; split_ifs with hcond
            · set a := (m - R) / T
              have hma : m = a * T + R := eq_mul_add_of_mod_eq_zero hcond
              have hsucc : a * (T + 1) + R + 1 = unskipIdx R T (R + a * T) :=
                (unskipIdx_add_mul R hT a).symm
              rw [hlam_row, hlam_row, hfromRow_skip, hsucc, hfromRow_unskip,
                Nat.add_comm R (a * T), ← hma]; omega
            · symm; refine Multiset.count_eq_zero.mpr fun hmem ↦ ?_
              have hc := Λ.parts_color hmem
              have hnot_ex : ¬ ∃ a : ℕ, m = a * T + R := by
                rintro ⟨a, ha⟩; apply hcond
                exact ⟨by omega, by rw [ha, Nat.add_sub_cancel_right, Nat.mul_mod_left]⟩
              rw [oppositeSchmidtColors_of_not_exists hnot_ex] at hc; omega
          rcases col with _ | _ | col
          · simp only [↓reduceIte]
            change ((unskipDiag R T lam).rowLen (m - 1) - (unskipDiag R T lam).rowLen m) -
              secCount lam m = Λ.parts.count (m, 0)
            omega
          · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; exact hsec
          · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            symm; refine Multiset.count_eq_zero.mpr fun hmem ↦ ?_
            have hc := Λ.parts_color hmem
            by_cases hex : ∃ a : ℕ, m = a * T + R
            · rw [oppositeSchmidtColors_of_exists hex] at hc; omega
            · rw [oppositeSchmidtColors_of_not_exists hex] at hc; omega
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
          symm; refine Multiset.count_eq_zero.mpr fun hmem ↦ hm ?_
          exact ⟨Λ.parts_pos hmem, Λ.le_of_mem_parts hmem⟩ }

/-! ### Counterexamples at `t = 1` and intended-domain check -/

/-- Genuine-carrier counterexample at `t = 1, r = 2` and `k = 1, n = 1`: infinitely many
partitions have first part `1` and unskipped `(1, 2)`-weight `1`, whereas only `2` constrained
`2`-colored partitions of `1` have `1` part. -/
theorem opposite_schmidt_t_one_counterexample :
    Infinite { lam : _root_.YoungDiagram //
      lam.rowLen 0 = 1 ∧ YoungDiagram.unskippedWeight 1 2 lam = 1 } ∧
    Fintype.card { Λ : Combinatorics.ColoredPartition (oppositeSchmidtColors 1 2) 1 //
      Λ.parts.card = 1 } = 2 := by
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
  refine ⟨Infinite.of_injective (fun m ↦ ⟨lam m, hrow0 m, huns m⟩) fun m₁ m₂ h ↦ ?_, ?_⟩
  · have := congrArg (fun x : { lam : _root_.YoungDiagram //
        lam.rowLen 0 = 1 ∧ YoungDiagram.unskippedWeight 1 2 lam = 1 } ↦ x.1.card) h
    simp only [hcard] at this; omega
  · have hall : ∀ Λ : Combinatorics.ColoredPartition (oppositeSchmidtColors 1 2) 1,
        Λ.parts.card = 1 := fun Λ ↦ by
      have hne : Λ.parts ≠ 0 := fun h0 ↦ by
        have := Λ.parts_sum; rw [h0, Multiset.map_zero, Multiset.sum_zero] at this; omega
      obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
      have hsum := Λ.parts_sum
      rw [← Multiset.cons_erase hp, Multiset.map_cons, Multiset.sum_cons] at hsum
      have hp1 : 0 < p.1 := Λ.parts_pos hp
      have her0 : Λ.parts.erase p = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun q hq ↦ by
        have := Λ.parts_pos (Multiset.mem_of_mem_erase hq)
        have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hq); omega
      rw [← Multiset.cons_erase hp, her0, Multiset.card_cons, Multiset.card_zero]
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hall), Combinatorics.card_coloredPartition,
      Combinatorics.weightedPartitionCount_one, oppositeSchmidtColors_of_exists ⟨0, rfl⟩]

/-- Non-degenerate concrete check at `t = 3, r = 2, k = 2, n = 3`: both sides equal `2`. -/
theorem opposite_schmidt_three_two_example :
    Nat.card { lam : _root_.YoungDiagram //
      lam.rowLen 0 = 2 ∧ YoungDiagram.unskippedWeight 3 2 lam = 3 } = 2 ∧
    Fintype.card { Λ : Combinatorics.ColoredPartition (oppositeSchmidtColors 3 2) 3 //
      Λ.parts.card = 2 } = 2 := by
  have hc1 : oppositeSchmidtColors 3 2 1 = 2 := oppositeSchmidtColors_of_exists ⟨0, by decide⟩
  have hc2 : oppositeSchmidtColors 3 2 2 = 1 :=
    oppositeSchmidtColors_of_not_exists fun ⟨a, ha⟩ ↦ by omega
  let mkPart (c : Fin 2) : Combinatorics.ColoredPartition (oppositeSchmidtColors 3 2) 3 :=
    { parts := {(2, 0), (1, c.1)}
      parts_pos := fun {q} h ↦ by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
        rcases h with rfl | rfl <;> norm_num
      parts_color := fun {q} h ↦ by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
        rcases h with rfl | rfl <;> [rw [hc2]; rw [hc1]] <;> omega
      parts_sum := by simp [Multiset.insert_eq_cons] }
  let p0 := mkPart 0; let p1 := mkPart 1
  have hmem0 : (1, 0) ∈ p0.parts := by simp [p0, mkPart]
  have hmem1 : (1, 0) ∉ p1.parts := by simp [p1, mkPart]
  have hclass : ∀ Λ : Combinatorics.ColoredPartition (oppositeSchmidtColors 3 2) 3,
      Λ.parts.card = 2 → Λ = p0 ∨ Λ = p1 := fun Λ hcard ↦ by
    obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hcard
    have ha : a ∈ Λ.parts := hab ▸ Multiset.mem_cons_self _ _
    have hb : b ∈ Λ.parts := hab ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)
    have hsum : a.1 + b.1 = 3 := by simpa [hab, Multiset.insert_eq_cons] using Λ.parts_sum
    have hpair : ∀ {x y : ℕ × ℕ}, x ∈ Λ.parts → y ∈ Λ.parts → x.1 = 2 → y.1 = 1 →
        Λ.parts = {x, y} → Λ = p0 ∨ Λ = p1 := fun {x y} hx hy hx1 hy1 hxy ↦ by
      have hx_eq : x = (2, 0) :=
        Prod.ext hx1 (by have := Λ.parts_color hx; rw [hx1, hc2] at this; omega)
      have hy2 : y.2 = 0 ∨ y.2 = 1 := by have := Λ.parts_color hy; rw [hy1, hc1] at this; omega
      rcases hy2 with hy0 | hy1'
      · left; exact Combinatorics.ColoredPartition.ext
          (by rw [hxy, hx_eq, (Prod.ext hy1 hy0 : y = (1, 0))]; rfl)
      · right; exact Combinatorics.ColoredPartition.ext
          (by rw [hxy, hx_eq, (Prod.ext hy1 hy1' : y = (1, 1))]; rfl)
    by_cases ha2 : a.1 = 2
    · exact hpair ha hb ha2 (by omega) hab
    · have := Λ.parts_pos ha; have := Λ.parts_pos hb
      exact hpair hb ha (by omega) (by omega) (hab.trans (Multiset.pair_comm a b))
  have hp_card : ∀ c, (mkPart c).parts.card = 2 := fun c ↦ by simp [mkPart]
  let e : { Λ : Combinatorics.ColoredPartition (oppositeSchmidtColors 3 2) 3 //
      Λ.parts.card = 2 } ≃ Bool :=
    { toFun := fun Λ ↦ decide ((1, 0) ∉ Λ.1.parts)
      invFun := fun b ↦ if b then ⟨p1, hp_card 1⟩ else ⟨p0, hp_card 0⟩
      left_inv := fun ⟨Λ, hcard⟩ ↦ by rcases hclass Λ hcard with rfl | rfl <;> simp [hmem0, hmem1]
      right_inv := fun b ↦ by cases b <;> simp [hmem0, hmem1] }
  have hrhs : Fintype.card { Λ : Combinatorics.ColoredPartition (oppositeSchmidtColors 3 2) 3 //
      Λ.parts.card = 2 } = 2 := (Fintype.card_congr e).trans (by decide)
  exact ⟨(opposite_schmidt_card_eq_fintype_card (by decide) (by decide) 2 3).trans hrhs, hrhs⟩

end Papers.arxiv_2207_14586
