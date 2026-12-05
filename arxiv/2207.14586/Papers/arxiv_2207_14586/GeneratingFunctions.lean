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

public import Papers.arxiv_2207_14586.DiagramOps

/-!
# Multivariate Power Series and $q$-Series Preliminaries

Infinite sums and products in `MvPowerSeries.WithPiTopology`, the $q$-binomial rectangle
identity from Section 2, and Cauchy/Euler generating function identities used in Sections 3–4
of Hunter Waldron, *Bijective Approaches for Schmidt-Type Theorems* (`arXiv:2207.14586v1`).

## Main declarations

- **Infinite sums and products (`MvPowerSeries`)**: `hasSum_monomial_of_finite_fiber`,
  `summable_monomial_of_finite_fiber`, `coeff_tsum_monomial_of_finite_fiber`,
  `hasProd_of_coeff_eventually_zero`, `coeff_tprod_of_coeff_eventually_zero`,
  `constantCoeff_tprod_eq_one`, `isUnit_tprod_of_constantCoeff_eq_one`,
  `eq_invOfUnit_of_mul_eq_one`, `eq_inv_of_mul_eq_one`.
- **Rectangle $q$-binomial sum**: `YoungDiagram.instFintypeFitsInRect`,
  `MvPowerSeries.sum_rect_eq_qBinom`.
- **Cauchy and column-height Euler identities**:
  `MvPowerSeries.hasSum_qBinom_mul_pow_mul_qPochhammer`,
  `MvPowerSeries.qBinom_mul_pow_eq_invOfUnit`,
  `MvPowerSeries.hasSum_colLen_le_mul_qPochhammer`,
  `MvPowerSeries.hasSum_euler_rowLen_mul_tprod`, `MvPowerSeries.hasSum_euler_colLen_mul_tprod`,
  `MvPowerSeries.hasSum_colLen_le_schmidtWeight_mul_qPochhammer`.

## Source correspondence

- `arXiv:2207.14586v1`, Section 2 (`Preliminaries`): $q$-binomial rectangle sum
  `MvPowerSeries.sum_rect_eq_qBinom`.
- `arXiv:2207.14586v1`, Sections 3–4 (auxiliary generating function infrastructure):
  Cauchy product, Euler column-height / row-height identities, and bounded-rows odd-row-sum
  identity.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_14586

open scoped BigOperators Finset

namespace MvPowerSeries

open _root_.MvPowerSeries WithPiTopology

section InfiniteSumsAndProducts

/-- A family of monomials with finite fibers converges in `MvPowerSeries.WithPiTopology`. -/
theorem hasSum_monomial_of_finite_fiber {α σ R : Type*} [CommSemiring R] [TopologicalSpace R]
    {e : α → (σ →₀ ℕ)} (hfin : ∀ d, Finite { a // e a = d }) (c : α → R) :
    HasSum (fun a ↦ monomial (e a) (c a))
      ((fun d ↦ let _ := Fintype.ofFinite { a // e a = d };
        ∑ a : { a // e a = d }, c a) : _root_.MvPowerSeries σ R) := by
  classical
  let F : _root_.MvPowerSeries σ R := fun d ↦
    let _ := Fintype.ofFinite { a // e a = d }; ∑ a : { a // e a = d }, c a
  change HasSum (fun a ↦ monomial (e a) (c a)) F
  rw [hasSum_iff_hasSum_coeff]; intro d
  let _ := Fintype.ofFinite { a // e a = d }
  let S : Finset α := (Finset.univ : Finset { a // e a = d }).image Subtype.val
  have hsupp : ∀ a, a ∉ S → coeff d (monomial (e a) (c a)) = 0 := fun a ha ↦ by
    rw [coeff_monomial, ite_eq_right]; rintro rfl
    exact ha (Finset.mem_image.mpr ⟨⟨a, rfl⟩, Finset.mem_univ _, rfl⟩)
  have hsum : (∑ a ∈ S, coeff d (monomial (e a) (c a))) = ∑ a : { a // e a = d }, c a := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [coeff_monomial, ite_eq_left a.2.symm]
  have hF : coeff d F = ∑ a : { a // e a = d }, c a := rfl
  rw [hF, ← hsum]; exact hasSum_sum_of_ne_finset_zero hsupp

/-- Summability of a monomial family with finite fibers in `MvPowerSeries.WithPiTopology`. -/
theorem summable_monomial_of_finite_fiber {α σ R : Type*} [CommSemiring R] [TopologicalSpace R]
    {e : α → (σ →₀ ℕ)} (hfin : ∀ d, Finite { a // e a = d }) (c : α → R) :
    Summable (fun a ↦ monomial (e a) (c a)) := (hasSum_monomial_of_finite_fiber hfin c).summable

/-- Coefficient `d` of an infinite sum of monomials with finite fibers. -/
theorem coeff_tsum_monomial_of_finite_fiber {α σ R : Type*} [CommSemiring R]
    [TopologicalSpace R] [T2Space R] {e : α → (σ →₀ ℕ)} (hfin : ∀ d, Finite { a // e a = d })
    (c : α → R) (d : σ →₀ ℕ) [Fintype { a // e a = d }] :
    coeff d (∑' a, monomial (e a) (c a)) = ∑ a : { a // e a = d }, c a := by
  rw [(hasSum_monomial_of_finite_fiber hfin c).tsum_eq]
  change (let _ := Fintype.ofFinite { a // e a = d }; ∑ a : { a // e a = d }, c a) = _
  convert rfl

private lemma coeff_prod_eq_one_zero_of_forall_le {σ R : Type*} [CommRing R]
    {g : ℕ → _root_.MvPowerSeries σ R} {d : σ →₀ ℕ} {t : Finset ℕ}
    (ht : ∀ n ∈ t, ∀ e ≤ d, coeff e (g n - 1) = 0) :
    coeff 0 (∏ n ∈ t, g n) = 1 ∧ ∀ e ≤ d, e ≠ 0 → coeff e (∏ n ∈ t, g n) = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, coeff_one]; exact ⟨rfl, fun e _ hed ↦ ite_eq_right hed⟩
  | @insert a t ha ih =>
    obtain ⟨ih0, ihpos⟩ := ih fun n hn ↦ ht n (Finset.mem_insert_of_mem hn)
    have hga : ∀ e ≤ d, coeff e (g a) = if e = 0 then 1 else 0 := fun e he ↦ by
      have hsub := ht a (Finset.mem_insert_self a t) e he
      rw [map_sub, coeff_one] at hsub; exact eq_of_sub_eq_zero hsub
    rw [Finset.prod_insert ha]; refine ⟨?_, fun e he hed ↦ ?_⟩
    · rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff_apply,
        ← coeff_zero_eq_constantCoeff_apply, hga 0 bot_le, ite_eq_left rfl, ih0, one_mul]
    · rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      have hp1 : p.1 ≤ d := (le_add_right le_rfl).trans (hp ▸ he)
      have hp2 : p.2 ≤ d := (le_add_left le_rfl).trans (hp ▸ he)
      by_cases h1 : p.1 = 0
      · have h2 : p.2 ≠ 0 := fun h2 ↦ hed (by simpa [h1, h2] using hp.symm)
        rw [ihpos p.2 hp2 h2, mul_zero]
      · rw [hga p.1 hp1, ite_eq_right h1, zero_mul]

private lemma coeff_prod_eq_range_of_ge {σ R : Type*} [CommRing R]
    {g : ℕ → _root_.MvPowerSeries σ R} {d : σ →₀ ℕ} {K : ℕ}
    (hK : ∀ e ≤ d, ∀ n ≥ K, coeff e (g n - 1) = 0) {s : Finset ℕ} (hs : Finset.range K ⊆ s) :
    coeff d (∏ n ∈ s, g n) = coeff d (∏ n ∈ Finset.range K, g n) := by
  classical
  rw [← Finset.prod_sdiff hs, mul_comm, coeff_mul]
  have htail := coeff_prod_eq_one_zero_of_forall_le (d := d) (t := s \ Finset.range K)
    fun n hn e he ↦ hK e he n (not_lt.mp (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hn).2))
  rw [Finset.sum_eq_single (d, 0) (fun p hp hne ↦ ?_) (fun h ↦ absurd (by simp) h)]
  · rw [htail.1, mul_one]
  · rw [Finset.mem_antidiagonal] at hp
    have hp2 : p.2 ≤ d := (le_add_left le_rfl).trans hp.le
    rcases eq_or_ne p.2 0 with h2 | h2
    · exact absurd (Prod.ext (by simpa [h2] using hp) h2) hne
    · rw [htail.2 p.2 hp2 h2, mul_zero]

/-- Infinite product convergence in `MvPowerSeries.WithPiTopology` when `coeff d (g n - 1) = 0`
eventually in `n` for every `d`. -/
theorem hasProd_of_coeff_eventually_zero {σ R : Type*} [CommRing R] [TopologicalSpace R]
    {g : ℕ → _root_.MvPowerSeries σ R} (hg : ∀ d : σ →₀ ℕ, ∃ N, ∀ n ≥ N, coeff d (g n - 1) = 0) :
    HasProd g (∏' n, g n) := by
  classical
  choose N hN using hg
  let M : (σ →₀ ℕ) → ℕ := fun d ↦ (Finset.Iic d).sup N
  let f : _root_.MvPowerSeries σ R := fun d ↦ coeff d (∏ n ∈ Finset.range (M d), g n)
  have hf : HasProd g f := by
    rw [HasProd, tendsto_iff_coeff_tendsto]; intro d
    refine tendsto_atTop_of_eventually_const (i₀ := Finset.range (M d)) fun s hs ↦ ?_
    exact coeff_prod_eq_range_of_ge (fun e he n hn ↦
      hN e n ((Finset.le_sup (Finset.mem_Iic.mpr he)).trans hn)) hs
  exact Multipliable.hasProd ⟨f, hf⟩

/-- Coefficient `d` of an infinite product equals that of a finite prefix once `g n - 1` vanishes on
all `e ≤ d` for `n ≥ K`. -/
theorem coeff_tprod_of_coeff_eventually_zero {σ R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {g : ℕ → _root_.MvPowerSeries σ R}
    (hg : ∀ d : σ →₀ ℕ, ∃ N, ∀ n ≥ N, coeff d (g n - 1) = 0)
    {d : σ →₀ ℕ} {K : ℕ} (hK : ∀ e ≤ d, ∀ n ≥ K, coeff e (g n - 1) = 0) :
    coeff d (∏' n, g n) = coeff d (∏ n ∈ Finset.range K, g n) :=
  tendsto_nhds_unique
    ((continuous_coeff R d).continuousAt.tendsto.comp (hasProd_of_coeff_eventually_zero hg))
    (tendsto_atTop_of_eventually_const (i₀ := Finset.range K) fun _ hs ↦
      coeff_prod_eq_range_of_ge hK hs)

/-- If every factor has constant coefficient `1`, the infinite product has constant coefficient `1`.
-/
theorem constantCoeff_tprod_eq_one {σ R : Type*} [CommSemiring R] [TopologicalSpace R] [T2Space R]
    {g : ℕ → _root_.MvPowerSeries σ R} (hc : ∀ n, constantCoeff (g n) = 1) :
    constantCoeff (∏' n, g n) = 1 := by
  by_cases hg : Multipliable g
  · have hmap := hg.hasProd.map constantCoeff (continuous_constantCoeff R)
    have hmap' : HasProd (fun _ : ℕ ↦ (1 : R)) (constantCoeff (∏' n, g n)) := by
      simpa only [Function.comp_def, hc] using hmap
    exact tendsto_nhds_unique hmap' hasProd_one
  · rw [tprod_eq_one_of_not_multipliable hg, map_one]

/-- An infinite product whose factors all have constant coefficient `1` is a unit. -/
theorem isUnit_tprod_of_constantCoeff_eq_one {σ R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {g : ℕ → _root_.MvPowerSeries σ R} (hc : ∀ n, constantCoeff (g n) = 1) :
    IsUnit (∏' n, g n) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_tprod_eq_one hc]; exact isUnit_one)

/-- Left inverse characterization via `MvPowerSeries.invOfUnit g 1` when `constantCoeff g = 1`. -/
theorem eq_invOfUnit_of_mul_eq_one {σ R : Type*} [Ring R] {f g : _root_.MvPowerSeries σ R}
    (hfg : f * g = 1) (hg : constantCoeff g = 1) : f = invOfUnit g 1 := by
  calc f = f * 1 := (mul_one f).symm
    _ = f * (g * invOfUnit g 1) := by rw [mul_invOfUnit g 1 hg]
    _ = (f * g) * invOfUnit g 1 := (mul_assoc f g _).symm
    _ = invOfUnit g 1 := by rw [hfg, one_mul]

/-- Left inverse characterization over a field when `constantCoeff g ≠ 0`. -/
theorem eq_inv_of_mul_eq_one {σ k : Type*} [Field k] {f g : _root_.MvPowerSeries σ k}
    (hfg : f * g = 1) (hg : constantCoeff g ≠ 0) : f = g⁻¹ :=
  (_root_.MvPowerSeries.eq_inv_iff_mul_eq_one hg).mpr hfg

end InfiniteSumsAndProducts

end MvPowerSeries

/-- Finiteness of Young diagrams fitting in an `n × k` rectangle. -/
scoped instance instFintypeFitsInRect (n k : ℕ) :
    Fintype { μ : _root_.YoungDiagram // μ.rowLen 0 ≤ n ∧ μ.colLen 0 ≤ k } :=
  Fintype.ofEquiv (_root_.YoungDiagram.BoxDiagram k n)
    ⟨fun b ↦ ⟨b.1, (_root_.YoungDiagram.fitsInBox_iff.mp b.2).2,
        (_root_.YoungDiagram.fitsInBox_iff.mp b.2).1⟩,
     fun μ ↦ ⟨μ.1, _root_.YoungDiagram.fitsInBox_iff.mpr ⟨μ.2.2, μ.2.1⟩⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

namespace MvPowerSeries

open _root_.MvPowerSeries

section QBinomialRectangle

private lemma sum_rect_eq_one_of_zero {R : Type*} [Semiring R] (q : R) {n k : ℕ}
    (h : n = 0 ∨ k = 0) :
    (∑ μ : { μ : _root_.YoungDiagram // μ.rowLen 0 ≤ n ∧ μ.colLen 0 ≤ k }, q ^ μ.1.card) = 1 := by
  rw [Finset.sum_eq_single ⟨⊥, by simp⟩ (fun ⟨μ, hr, hc⟩ _ hne ↦ by
    have hbot : μ = ⊥ := _root_.YoungDiagram.rowLen_injective <| funext fun i ↦ by
      rw [_root_.YoungDiagram.rowLen_bot]; rcases h with rfl | rfl
      · exact Nat.eq_zero_of_le_zero ((μ.rowLen_anti 0 i (Nat.zero_le i)).trans hr)
      · exact _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le (hc.trans (Nat.zero_le i))
    exact absurd (Subtype.ext hbot) hne) (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  have hbot_card : (⊥ : _root_.YoungDiagram).card = 0 := by simp [_root_.YoungDiagram.card]
  simp [hbot_card]

private lemma sum_rect_eq_qBinom_aux {R : Type*} [Semiring R] (q : R) :
    ∀ m n k : ℕ, n + k = m →
      (∑ μ : { μ : _root_.YoungDiagram // μ.rowLen 0 ≤ n ∧ μ.colLen 0 ≤ k }, q ^ μ.1.card) =
        QAnalogue.qBinom q (n + k) k := by
  intro m; induction m with
  | zero =>
    intro n k hnk
    have hn0 : n = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hn0 hk0; rw [sum_rect_eq_one_of_zero q (Or.inl rfl)]; simp
  | succ m ih =>
    intro n k hnk; rcases n with _ | n
    · rw [sum_rect_eq_one_of_zero q (Or.inl rfl), Nat.zero_add, QAnalogue.qBinom_self]
    · rcases k with _ | k
      · rw [sum_rect_eq_one_of_zero q (Or.inr rfl), Nat.add_zero, QAnalogue.qBinom_zero_right]
      · let U := { μ : _root_.YoungDiagram // μ.rowLen 0 ≤ n + 1 ∧ μ.colLen 0 ≤ k + 1 }
        let A : Finset U := Finset.univ.filter fun μ ↦ μ.1.colLen 0 ≤ k
        let B : Finset U := Finset.univ.filter fun μ ↦ μ.1.colLen 0 = k + 1
        have hunion : A ∪ B = Finset.univ := by
          ext μ; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          rcases Nat.lt_or_eq_of_le μ.2.2 with hlt | heq
          · exact Or.inl (Nat.lt_succ_iff.mp hlt)
          · exact Or.inr heq
        have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun μ ha hb ↦ by
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; omega
        have hA : ∑ μ ∈ A, q ^ μ.1.card =
            ∑ ν : { ν : _root_.YoungDiagram // ν.rowLen 0 ≤ n + 1 ∧ ν.colLen 0 ≤ k },
              q ^ ν.1.card :=
          Finset.sum_bij (fun μ hμ ↦ ⟨μ.1, μ.2.1, (Finset.mem_filter.mp hμ).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Subtype.ext (congrArg
              (Subtype.val :
                { ν : _root_.YoungDiagram // ν.rowLen 0 ≤ n + 1 ∧ ν.colLen 0 ≤ k } → _) h))
            (fun ν _ ↦ ⟨⟨ν.1, ν.2.1, ν.2.2.trans (Nat.le_succ k)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ν.2.2⟩, rfl⟩) (fun _ _ ↦ rfl)
        have hB : ∑ μ ∈ B, q ^ μ.1.card = q ^ (k + 1) *
            ∑ ν : { ν : _root_.YoungDiagram // ν.rowLen 0 ≤ n ∧ ν.colLen 0 ≤ k + 1 },
              q ^ ν.1.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij
            (fun μ _ ↦ ⟨YoungDiagram.shiftLeft μ.1,
              by rw [YoungDiagram.rowLen_shiftLeft]; have := μ.2.1; omega,
              by rw [YoungDiagram.colLen_shiftLeft]
                 exact (μ.1.colLen_anti 0 1 (Nat.zero_le 1)).trans μ.2.2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun μ₁ h₁ μ₂ h₂ heq ↦ Subtype.ext <| by
              have hsh : YoungDiagram.shiftLeft μ₁.1 = YoungDiagram.shiftLeft μ₂.1 := congrArg
                (Subtype.val :
                  { ν : _root_.YoungDiagram // ν.rowLen 0 ≤ n ∧ ν.colLen 0 ≤ k + 1 } → _) heq
              have hc₁ : μ₁.1.transpose.rowLen 0 = k + 1 := by
                rw [_root_.YoungDiagram.rowLen_transpose]; exact (Finset.mem_filter.mp h₁).2
              have hc₂ : μ₂.1.transpose.rowLen 0 = k + 1 := by
                rw [_root_.YoungDiagram.rowLen_transpose]; exact (Finset.mem_filter.mp h₂).2
              rw [YoungDiagram.shiftLeft_def, YoungDiagram.shiftLeft_def] at hsh
              have htr := congrArg _root_.YoungDiagram.transpose hsh
              simp only [_root_.YoungDiagram.transpose_transpose] at htr
              have htr' := congrArg (fun τ : _root_.YoungDiagram ↦ τ.insertRow (k + 1)) htr
              have htr1 : μ₁.1.transpose.eraseFirstRow.insertRow (k + 1) = μ₁.1.transpose := by
                simpa [hc₁] using _root_.YoungDiagram.insertRow_eraseFirstRow μ₁.1.transpose
              have htr2 : μ₂.1.transpose.eraseFirstRow.insertRow (k + 1) = μ₂.1.transpose := by
                simpa [hc₂] using _root_.YoungDiagram.insertRow_eraseFirstRow μ₂.1.transpose
              simpa only [_root_.YoungDiagram.transpose_transpose] using
                congrArg _root_.YoungDiagram.transpose (htr1.symm.trans (htr'.trans htr2)))
            (fun ν _ ↦ by
              let μ := (ν.1.transpose.insertRow (k + 1)).transpose
              have hν0 : ν.1.transpose.rowLen 0 ≤ k + 1 := by
                rw [_root_.YoungDiagram.rowLen_transpose]; exact ν.2.2
              have hμ_col : μ.colLen 0 = k + 1 := by
                rw [_root_.YoungDiagram.colLen_transpose]
                exact _root_.YoungDiagram.rowLen_insertRow_zero_of_le hν0
              have hμ_row : μ.rowLen 0 ≤ n + 1 := by
                rw [_root_.YoungDiagram.rowLen_transpose, _root_.YoungDiagram.colLen_insertRow,
                  ite_eq_left (Nat.succ_pos k), _root_.YoungDiagram.colLen_transpose]
                exact Nat.add_le_add_right ν.2.1 1
              refine ⟨⟨μ, hμ_row, hμ_col.le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ_col⟩,
                Subtype.ext ?_⟩
              change YoungDiagram.shiftLeft μ = ν.1
              rw [YoungDiagram.shiftLeft_def]; dsimp only [μ]
              rw [_root_.YoungDiagram.transpose_transpose,
                _root_.YoungDiagram.eraseFirstRow_insertRow_of_rowLen_zero_le hν0,
                _root_.YoungDiagram.transpose_transpose])
            (fun μ hμ ↦ by
              have hcard := YoungDiagram.card_shiftLeft_add_colLen_zero μ.1
              rw [(Finset.mem_filter.mp hμ).2] at hcard; rw [← hcard, add_comm, pow_add])
        rw [← hunion, Finset.sum_union hdisj, hA, hB, add_comm, ih n (k + 1) (by omega),
          ih (n + 1) k (by omega), show n + (k + 1) = n + k + 1 from by omega,
          show n + 1 + k = n + k + 1 from by omega]
        conv_rhs => rw [show n + 1 + (k + 1) = (n + k + 1) + 1 from by omega,
          QAnalogue.qBinom_succ_succ]

/-- **$q$-binomial rectangle identity**: the size-generating polynomial of Young diagrams fitting in
an `n × k` rectangle equals `QAnalogue.qBinom q (n + k) k`. -/
theorem sum_rect_eq_qBinom {R : Type*} [Semiring R] (n k : ℕ) (q : R) :
    (∑ μ : { μ : _root_.YoungDiagram // μ.rowLen 0 ≤ n ∧ μ.colLen 0 ≤ k }, q ^ μ.1.card) =
      QAnalogue.qBinom q (n + k) k :=
  sum_rect_eq_qBinom_aux q (n + k) n k rfl

end QBinomialRectangle

section CauchyAndEulerProducts

open WithPiTopology

private lemma summable_mul_of_coeff_eventually_zero {σ R : Type*} [CommSemiring R]
    [TopologicalSpace R] (a : ℕ → _root_.MvPowerSeries σ R) {u : ℕ → _root_.MvPowerSeries σ R}
    (hu : ∀ d : σ →₀ ℕ, ∃ N, ∀ m ≥ N, coeff d (u m) = 0) :
    Summable fun m ↦ a m * u m := by
  classical
  rw [summable_iff_summable_coeff]; intro d; choose N hN using hu
  let M := (Finset.Iic d).sup N
  refine summable_of_hasFiniteSupport <| (Set.finite_Iio M).subset fun m hm ↦ ?_
  rw [Set.mem_Iio]; by_contra! hge; rw [Function.mem_support] at hm; apply hm
  change coeff d (a m * u m) = 0; rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
  rw [hN p.2 m ((Finset.le_sup (Finset.mem_Iic.mpr ((le_add_left le_rfl).trans hp.le))).trans hge),
    mul_zero]

/-- **$q$-binomial Cauchy product identity**: for `t ≥ 1` and `u, s : MvPowerSeries σ R` with
`u ^ m` vanishing coefficientwise as `m → ∞`,
`(∑' m, qBinom s (m + t - 1) (t - 1) * u ^ m) * qPochhammer u s t = 1`. -/
theorem hasSum_qBinom_mul_pow_mul_qPochhammer {σ R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] (t : ℕ) (ht : 1 ≤ t) {u s : _root_.MvPowerSeries σ R}
    (hu : ∀ d : σ →₀ ℕ, ∃ N, ∀ m ≥ N, coeff d (u ^ m) = 0) :
    (∑' m : ℕ, QAnalogue.qBinom s (m + t - 1) (t - 1) * u ^ m) *
      QAnalogue.qPochhammer u s t = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  clear ht; induction k with
  | zero =>
    simpa [QAnalogue.qBinom_zero_right] using
      ((summable_mul_of_coeff_eventually_zero (fun _ ↦ 1) hu).congr
        fun _ ↦ one_mul _).tsum_pow_mul_one_sub
  | succ k ih =>
    have ih' : (∑' m : ℕ, QAnalogue.qBinom s (m + k) k * u ^ m) *
        QAnalogue.qPochhammer u s (k + 1) = 1 := ih
    let T : ℕ → _root_.MvPowerSeries σ R := fun m ↦
      QAnalogue.qBinom s (m + (k + 1)) (k + 1) * u ^ m
    let A : ℕ → _root_.MvPowerSeries σ R := fun m ↦ QAnalogue.qBinom s (m + k) (k + 1) * u ^ m
    let B : ℕ → _root_.MvPowerSeries σ R := fun m ↦ QAnalogue.qBinom s (m + k) k * u ^ m
    have hT : Summable T := summable_mul_of_coeff_eventually_zero _ hu
    have hA : Summable A := summable_mul_of_coeff_eventually_zero _ hu
    have hB : Summable B := summable_mul_of_coeff_eventually_zero _ hu
    have hA_eq : ∑' m : ℕ, A m = u * ∑' m : ℕ, T m := by
      rw [hA.tsum_eq_zero_add]
      have hA0 : A 0 = 0 := by simp [A]
      have hA_succ : ∀ m : ℕ, A (m + 1) = u * T m := fun m ↦ by
        dsimp only [A, T]; rw [show m + 1 + k = m + (k + 1) from by omega, pow_succ']; ring
      rw [hA0, zero_add, tsum_congr hA_succ]; exact hT.tsum_mul_left u
    have hS : (∑' m : ℕ, T m) = s ^ (k + 1) * (u * ∑' m : ℕ, T m) + ∑' m : ℕ, B m := by
      have hsp : ∀ m, T m = s ^ (k + 1) * A m + B m := fun m ↦ by
        dsimp only [T, A, B]; rw [show m + (k + 1) = (m + k) + 1 from by omega,
          QAnalogue.qBinom_succ_succ]; ring
      conv_lhs => rw [tsum_congr hsp, Summable.tsum_add (hA.mul_left _) hB,
        hA.tsum_mul_left, hA_eq]
    have hrel : (∑' m : ℕ, T m) * (1 - u * s ^ (k + 1)) = ∑' m : ℕ, B m := by
      calc (∑' m : ℕ, T m) * (1 - u * s ^ (k + 1))
          = (∑' m : ℕ, T m) - s ^ (k + 1) * (u * ∑' m : ℕ, T m) := by ring
        _ = ∑' m : ℕ, B m := sub_eq_of_eq_add' hS
    calc (∑' m : ℕ, T m) * QAnalogue.qPochhammer u s (k + 2)
        = ((∑' m : ℕ, T m) * (1 - u * s ^ (k + 1))) * QAnalogue.qPochhammer u s (k + 1) := by
          rw [QAnalogue.qPochhammer_succ_right]; ring
      _ = 1 := by rw [hrel]; exact ih'

/-- Inverse form of `hasSum_qBinom_mul_pow_mul_qPochhammer` when `constantCoeff u = 0`. -/
theorem qBinom_mul_pow_eq_invOfUnit {σ R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] (t : ℕ) (ht : 1 ≤ t) {u s : _root_.MvPowerSeries σ R}
    (hu : ∀ d : σ →₀ ℕ, ∃ N, ∀ m ≥ N, coeff d (u ^ m) = 0) (hu0 : constantCoeff u = 0) :
    (∑' m : ℕ, QAnalogue.qBinom s (m + t - 1) (t - 1) * u ^ m) =
      invOfUnit (QAnalogue.qPochhammer u s t) 1 := by
  refine eq_invOfUnit_of_mul_eq_one (hasSum_qBinom_mul_pow_mul_qPochhammer t ht hu) ?_
  rw [QAnalogue.qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun k _ ↦ by simp [hu0]

private lemma coeff_X_mul_X_pow_eq_zero {R : Type*} [CommRing R] (d : Fin 2 →₀ ℕ) :
    ∃ N, ∀ m ≥ N, coeff d (((X 1 : _root_.MvPowerSeries (Fin 2) R) * X 0) ^ m) = 0 := by
  classical
  refine ⟨d 0 + 1, fun m hm ↦ ?_⟩
  rw [mul_pow, X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul, coeff_monomial, ite_eq_right]
  intro h; have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at h0; omega

private lemma summable_rowLen_card_subtype {R : Type*} [CommRing R] [TopologicalSpace R]
    (P : _root_.YoungDiagram → Prop) :
    Summable fun lam : { lam : _root_.YoungDiagram // P lam } ↦
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.rowLen 0 *
        (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.card := by
  let e : { lam : _root_.YoungDiagram // P lam } → Fin 2 →₀ ℕ := fun lam ↦
    Finsupp.single 0 (lam.1.rowLen 0) + Finsupp.single 1 lam.1.card
  have hfin : ∀ d : Fin 2 →₀ ℕ,
      Finite { lam : { lam : _root_.YoungDiagram // P lam } // e lam = d } :=
    fun d ↦ by
      have := YoungDiagram.finite_card_le (d 1)
      exact Finite.of_injective (fun x ↦ (⟨x.1.1, by
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) x.2; simp [e] at h1; omega⟩ :
        { μ : _root_.YoungDiagram // μ.card ≤ d 1 }))
        (fun _ _ h ↦ Subtype.ext (Subtype.ext
          (congrArg (Subtype.val : { μ : _root_.YoungDiagram // μ.card ≤ d 1 } → _) h)))
  exact (summable_monomial_of_finite_fiber hfin (fun _ ↦ (1 : R))).congr
    fun lam ↦ by simp [e, X_pow_eq, monomial_mul_monomial]

private def colLenLeEquivSigma (t : ℕ) :
    { lam : _root_.YoungDiagram // lam.colLen 0 ≤ t } ≃
      Σ m : ℕ, { lam : _root_.YoungDiagram // lam.colLen 0 ≤ t ∧ lam.rowLen 0 = m } :=
  ⟨fun lam ↦ ⟨lam.1.rowLen 0, ⟨lam.1, lam.2, rfl⟩⟩, fun p ↦ ⟨p.2.1, p.2.2.1⟩,
    fun _ ↦ rfl, fun ⟨m, ⟨lam, hc, hm⟩⟩ ↦ by subst hm; rfl⟩

private def dropRowOneEquivRect {t m : ℕ} (ht : 1 ≤ t) :
    { lam : _root_.YoungDiagram // lam.colLen 0 ≤ t ∧ lam.rowLen 0 = m } ≃
      { μ : _root_.YoungDiagram // μ.rowLen 0 ≤ m ∧ μ.colLen 0 ≤ t - 1 } where
  toFun lam := ⟨lam.1.eraseFirstRow,
    by rw [_root_.YoungDiagram.rowLen_eraseFirstRow]
       exact (lam.1.rowLen_anti 0 1 (Nat.zero_le 1)).trans_eq lam.2.2,
    by rw [_root_.YoungDiagram.colLen_eraseFirstRow]; have := lam.2.1; omega⟩
  invFun μ := ⟨μ.1.insertRow m,
    by rw [_root_.YoungDiagram.colLen_insertRow]; split_ifs <;> have := μ.2.2 <;> omega,
    _root_.YoungDiagram.rowLen_insertRow_zero_of_le μ.2.1⟩
  left_inv lam := Subtype.ext <| by
    have h0 := _root_.YoungDiagram.insertRow_eraseFirstRow lam.1
    simpa [lam.2.2] using h0
  right_inv μ := Subtype.ext (_root_.YoungDiagram.eraseFirstRow_insertRow_of_rowLen_zero_le μ.2.1)

/-- Bounded-column-height generating function identity in `MvPowerSeries (Fin 2) R`. -/
theorem hasSum_colLen_le_mul_qPochhammer {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] (t : ℕ) :
    (∑' lam : { lam : _root_.YoungDiagram // lam.colLen 0 ≤ t },
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.rowLen 0 *
        (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.card) *
      QAnalogue.qPochhammer (X 1 * X 0) (X 1) t = 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [tsum_eq_single ⟨⊥, by simp⟩ fun ⟨lam, h⟩ hne ↦ by
      have hbot : lam = ⊥ := _root_.YoungDiagram.rowLen_injective <| funext fun i ↦ by
        rw [_root_.YoungDiagram.rowLen_bot]
        exact _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le (h.trans (Nat.zero_le i))
      exact absurd (Subtype.ext hbot) hne]
    have hbot_card : (⊥ : _root_.YoungDiagram).card = 0 := by simp [_root_.YoungDiagram.card]
    simp [hbot_card]
  · have hsumm :=
      summable_rowLen_card_subtype (R := R) (fun lam : _root_.YoungDiagram ↦ lam.colLen 0 ≤ t)
    have hsumm' := ((colLenLeEquivSigma t).symm.summable_iff).mpr hsumm
    have htsum : (∑' lam : { lam : _root_.YoungDiagram // lam.colLen 0 ≤ t },
          (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.rowLen 0 *
            (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.card) =
        ∑' m : ℕ, QAnalogue.qBinom (X 1) (m + t - 1) (t - 1) * (X 1 * X 0) ^ m := by
      rw [← (colLenLeEquivSigma t).symm.tsum_eq]
      change ∑' c, ((fun lam : { lam : _root_.YoungDiagram // lam.colLen 0 ≤ t } ↦
          (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.rowLen 0 * (X 1) ^ lam.1.card) ∘
          (colLenLeEquivSigma t).symm) c = _
      have hfib : ∀ m, Summable
          fun lam : { lam : _root_.YoungDiagram // lam.colLen 0 ≤ t ∧ lam.rowLen 0 = m } ↦
          ((fun lam : { lam : _root_.YoungDiagram // lam.colLen 0 ≤ t } ↦
            (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.rowLen 0 * (X 1) ^ lam.1.card) ∘
            (colLenLeEquivSigma t).symm) ⟨m, lam⟩ := fun m ↦ by
        have := YoungDiagram.finite_colLen_zero_le_and_rowLen_zero_eq t m
        let _ :=
          Fintype.ofFinite { lam : _root_.YoungDiagram // lam.colLen 0 ≤ t ∧ lam.rowLen 0 = m }
        exact Summable.of_finite
      rw [Summable.tsum_sigma' hfib hsumm']
      refine tsum_congr fun m ↦ ?_
      have := YoungDiagram.finite_colLen_zero_le_and_rowLen_zero_eq t m
      let _ := Fintype.ofFinite { lam : _root_.YoungDiagram // lam.colLen 0 ≤ t ∧ lam.rowLen 0 = m }
      rw [tsum_fintype]
      have hsum_eq :
          (∑ lam : { lam : _root_.YoungDiagram // lam.colLen 0 ≤ t ∧ lam.rowLen 0 = m },
            ((fun lam : { lam : _root_.YoungDiagram // lam.colLen 0 ≤ t } ↦
              (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.rowLen 0 * (X 1) ^ lam.1.card) ∘
              (colLenLeEquivSigma t).symm) ⟨m, lam⟩) =
          ∑ μ : { μ : _root_.YoungDiagram // μ.rowLen 0 ≤ m ∧ μ.colLen 0 ≤ t - 1 },
            (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ m * (X 1) ^ (μ.1.card + m) :=
        Fintype.sum_equiv (dropRowOneEquivRect ht) _ _ fun lam ↦ by
          have hcard := _root_.YoungDiagram.card_eraseFirstRow_add_rowLen_zero lam.1
          rw [lam.2.2] at hcard
          change (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.rowLen 0 *
            (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.card = _
          rw [lam.2.2, ← hcard]; rfl
      rw [hsum_eq]
      have hpow : ∀ μ : { μ : _root_.YoungDiagram // μ.rowLen 0 ≤ m ∧ μ.colLen 0 ≤ t - 1 },
          (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ m * (X 1) ^ (μ.1.card + m) =
            (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ μ.1.card * (X 1 * X 0) ^ m := fun μ ↦ by
        rw [pow_add, mul_pow]; ring
      simp_rw [hpow, ← Finset.sum_mul,
        sum_rect_eq_qBinom m (t - 1) (X 1 : _root_.MvPowerSeries (Fin 2) R),
        show m + (t - 1) = m + t - 1 from by omega]
    rw [htsum]; exact hasSum_qBinom_mul_pow_mul_qPochhammer t ht coeff_X_mul_X_pow_eq_zero

/-- Row-length Euler generating function identity in `MvPowerSeries (Fin 2) R`. -/
theorem hasSum_euler_rowLen_mul_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] :
    (∑' lam : _root_.YoungDiagram,
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.rowLen 0 * (X 1) ^ lam.card) *
      ∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n + 1) * X 0) = 1 := by
  let f : _root_.YoungDiagram → _root_.MvPowerSeries (Fin 2) R := fun lam ↦
    (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.rowLen 0 * (X 1) ^ lam.card
  let g : ℕ → _root_.MvPowerSeries (Fin 2) R := fun n ↦
    1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n + 1) * X 0
  have hg_zero : ∀ e : Fin 2 →₀ ℕ, ∀ n ≥ e 1, coeff e (g n - 1) = 0 := fun e n hn ↦ by
    have hsub : g n - 1 = -monomial (Finsupp.single 1 (n + 1) + Finsupp.single 0 1) (1 : R) := by
      dsimp [g]; rw [sub_sub_cancel_left, X_pow_eq, X_def, monomial_mul_monomial, one_mul]
    rw [hsub, map_neg, coeff_monomial, ite_eq_right, neg_zero]
    intro h; have h1 := congrArg (fun p : Fin 2 →₀ ℕ ↦ p 1) h; simp at h1; omega
  ext d; let t := d 1
  have hP_coeff : ∀ e' ≤ d, coeff e' (∏' n, g n) =
      coeff e' (QAnalogue.qPochhammer (X 1 * X 0 : _root_.MvPowerSeries (Fin 2) R) (X 1) t) :=
    fun e' he' ↦ by
      rw [coeff_tprod_of_coeff_eventually_zero (fun e ↦ ⟨e 1, hg_zero e⟩) (K := t)
        fun e'' he'' n hn ↦ hg_zero e'' n ((he''.trans he' 1).trans hn), QAnalogue.qPochhammer_def]
      congr 1; exact Finset.prod_congr rfl fun k _ ↦ by dsimp [g]; ring
  have hF_coeff : ∀ e' ≤ d, coeff e' (∑' lam : _root_.YoungDiagram, f lam) =
      coeff e' (∑' lam : { lam : _root_.YoungDiagram // lam.colLen 0 ≤ t }, f lam.1) :=
    fun e' he' ↦ by
    have hcol : ∀ lam : _root_.YoungDiagram, lam.card ≤ t → lam.colLen 0 ≤ t := fun lam hlam ↦ by
      by_cases h0 : lam = ⊥
      · subst h0; simp
      · have := lam.rowLen_zero_add_colLen_zero_le
        have hpos : 0 < lam.rowLen 0 := by
          by_contra hle; apply h0; refine _root_.YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
          rw [_root_.YoungDiagram.rowLen_bot]
          exact Nat.eq_zero_of_le_zero ((lam.rowLen_anti 0 i (Nat.zero_le i)).trans (by omega))
        omega
    let S : Set _root_.YoungDiagram := { lam | lam.colLen 0 ≤ t }
    have h1 := summable_rowLen_card_subtype (R := R) (· ∈ S)
    have h2 := summable_rowLen_card_subtype (R := R) (· ∈ Sᶜ)
    have hsub :
        (∑' lam : S, f lam.1) + (∑' lam : ↑Sᶜ, f lam.1) = ∑' lam : _root_.YoungDiagram, f lam :=
      (HasSum.tsum_eq (HasSum.add_compl (s := S) (f := f) h1.hasSum h2.hasSum)).symm
    rw [← hsub, map_add]
    have hzero : coeff e' (∑' lam : ↑Sᶜ, f lam.1) = 0 := by
      rw [← ((h2.hasSum).map (coeff e') (continuous_coeff R e')).tsum_eq]
      refine (tsum_congr fun lam ↦ ?_).trans tsum_zero
      have hcard : t < lam.1.card := by by_contra hle; exact lam.2 (hcol lam.1 (not_lt.mp hle))
      have he1 := he' 1
      have hmon : f lam.1 =
          monomial (Finsupp.single 0 (lam.1.rowLen 0) + Finsupp.single 1 lam.1.card) (1 : R) := by
        simp [f, X_pow_eq, monomial_mul_monomial]
      change coeff e' (f lam.1) = 0
      rw [hmon, coeff_monomial, ite_eq_right]
      intro h; have h1 := congrArg (fun p : Fin 2 →₀ ℕ ↦ p 1) h; simp at h1; omega
    change coeff e' (∑' lam : S, f lam.1) + coeff e' (∑' lam : ↑Sᶜ, f lam.1) = _
    rw [hzero, add_zero]; rfl
  have hmain := congrArg (coeff d) (hasSum_colLen_le_mul_qPochhammer (R := R) t)
  rw [coeff_mul] at hmain ⊢
  calc ∑ p ∈ Finset.antidiagonal d, coeff p.1 (∑' lam, f lam) * coeff p.2 (∏' n, g n)
      = ∑ p ∈ Finset.antidiagonal d,
          coeff p.1 (∑' lam : { lam : _root_.YoungDiagram // lam.colLen 0 ≤ t }, f lam.1) *
            coeff p.2
              (QAnalogue.qPochhammer (X 1 * X 0 : _root_.MvPowerSeries (Fin 2) R) (X 1) t) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
        rw [hF_coeff p.1 ((le_add_right le_rfl).trans hp.le),
          hP_coeff p.2 ((le_add_left le_rfl).trans hp.le)]
    _ = coeff d (1 : _root_.MvPowerSeries (Fin 2) R) := hmain

/-- Column-height Euler generating function identity in `MvPowerSeries (Fin 2) R`. -/
theorem hasSum_euler_colLen_mul_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] :
    (∑' lam : _root_.YoungDiagram,
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.colLen 0 * (X 1) ^ lam.card) *
      ∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n + 1) * X 0) = 1 := by
  have heq : (∑' lam : _root_.YoungDiagram,
        (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.colLen 0 * (X 1) ^ lam.card) =
      ∑' lam : _root_.YoungDiagram,
        (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.rowLen 0 * (X 1) ^ lam.card := by
    rw [← _root_.YoungDiagram.transposeOrderIso.toEquiv.tsum_eq
      fun lam : _root_.YoungDiagram ↦
        (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.rowLen 0 * (X 1) ^ lam.card]
    simp
  rw [heq]; exact hasSum_euler_rowLen_mul_tprod

private lemma summable_prod_pow_of_const_zero {σ R : Type*} [CommRing R] [TopologicalSpace R] :
    ∀ (m : ℕ) (u : Fin m → _root_.MvPowerSeries σ R), (∀ h, constantCoeff (u h) = 0) →
      Summable fun c : Fin m → ℕ ↦ ∏ h : Fin m, (u h) ^ (c h) := by
  intro m u hu; classical rw [summable_iff_summable_coeff]; intro d
  let S : Finset (Fin m → ℕ) := Fintype.piFinset fun _ : Fin m ↦ Finset.range (d.degree + 1)
  refine summable_of_hasFiniteSupport <| S.finite_toSet.subset fun c hc ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]; intro h; rw [Finset.mem_range]; by_contra! hge
  rw [Function.mem_support] at hc; apply hc
  have hord : ((∑ i, c i : ℕ) : ℕ∞) ≤ (∏ i : Fin m, (u i) ^ (c i)).order := by
    have hle : ∀ i : Fin m, (c i : ℕ∞) ≤ ((u i) ^ (c i)).order := fun i ↦ by
      have hu1 : 1 ≤ (u i).order := one_le_order_iff_constCoeff_eq_zero.mpr (hu i)
      calc (c i : ℕ∞) = c i • (1 : ℕ∞) := by simp [nsmul_eq_mul]
        _ ≤ c i • (u i).order := by gcongr
        _ ≤ ((u i) ^ (c i)).order := le_order_pow _
    rw [Nat.cast_sum]; exact (Finset.sum_le_sum fun i _ ↦ hle i).trans (le_order_prod _ _)
  refine coeff_of_lt_order ((ENat.natCast_lt_natCast.mpr ?_).trans_le hord)
  calc d.degree < c h := by omega
    _ ≤ ∑ i : Fin m, c i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ h)

private lemma tsum_prod_pow_mul_prod_one_sub {σ R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] :
    ∀ (m : ℕ) (u : Fin m → _root_.MvPowerSeries σ R), (∀ h, constantCoeff (u h) = 0) →
      (∑' c : Fin m → ℕ, ∏ h : Fin m, (u h) ^ (c h)) * ∏ h : Fin m, (1 - u h) = 1 := by
  intro m; induction m with
  | zero =>
    intro u _; rw [tsum_eq_single (Fin.elim0 : Fin 0 → ℕ) fun _ hc ↦
      absurd (funext fun i ↦ Fin.elim0 i) hc]; simp
  | succ m ih =>
    intro u hu
    let g : (Fin (m + 1) → ℕ) → _root_.MvPowerSeries σ R := fun c ↦
      ∏ h : Fin (m + 1), (u h) ^ (c h)
    have hsumm : Summable g := summable_prod_pow_of_const_zero (m + 1) u hu
    have hsumm' : Summable fun c' : Fin m → ℕ ↦ ∏ i : Fin m, (u i.succ) ^ (c' i) :=
      summable_prod_pow_of_const_zero m (fun i ↦ u i.succ) (fun i ↦ hu i.succ)
    let S : Set (Fin (m + 1) → ℕ) := { c | c 0 = 0 }
    let e0 : (Fin m → ℕ) ≃ S :=
      ⟨fun c' ↦ ⟨Fin.cons 0 c', rfl⟩, fun c i ↦ c.1 i.succ, fun _ ↦ funext fun _ ↦ by simp,
        fun c ↦ Subtype.ext <| funext fun i ↦ Fin.cases c.2.symm (fun _ ↦ rfl) i⟩
    let e1 : (Fin (m + 1) → ℕ) ≃ ↑Sᶜ :=
      ⟨fun c ↦ ⟨Fin.cons (c 0 + 1) (fun i ↦ c i.succ), Nat.succ_ne_zero _⟩,
        fun c ↦ Fin.cons (c.1 0 - 1) (fun i ↦ c.1 i.succ),
        fun _ ↦ funext fun i ↦ Fin.cases (by simp) (fun _ ↦ rfl) i,
        fun c ↦ Subtype.ext <| funext fun i ↦ Fin.cases
          (Nat.sub_add_cancel (Nat.pos_of_ne_zero c.2)) (fun _ ↦ rfl) i⟩
    have he0_eq : ∀ c', g (e0 c').1 = ∏ i : Fin m, (u i.succ) ^ (c' i) := fun c' ↦ by
      dsimp only [g, e0]; rw [Fin.prod_univ_succ]; simp
    have he1_eq : ∀ c, g (e1 c).1 = u 0 * g c := fun c ↦ by
      dsimp only [g, e1]; rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; simp [pow_succ', mul_assoc]
    have hs : Summable (g ∘ Subtype.val : S → _root_.MvPowerSeries σ R) :=
      e0.summable_iff.mp (hsumm'.congr fun c ↦ (he0_eq c).symm)
    have hsc : Summable (g ∘ Subtype.val : ↑Sᶜ → _root_.MvPowerSeries σ R) :=
      e1.summable_iff.mp ((hsumm.mul_left (u 0)).congr fun c ↦ (he1_eq c).symm)
    have hsplit : (∑' c, g c) =
        (∑' c' : Fin m → ℕ, ∏ i : Fin m, (u i.succ) ^ (c' i)) + u 0 * ∑' c, g c := by
      have hpart := (HasSum.add_compl (s := S) (f := g) hs.hasSum hsc.hasSum).tsum_eq
      have h0 : (∑' c : S, g c.1) = ∑' c' : Fin m → ℕ, ∏ i : Fin m, (u i.succ) ^ (c' i) := by
        rw [← e0.tsum_eq]; exact tsum_congr he0_eq
      have h1 : (∑' c : ↑Sᶜ, g c.1) = u 0 * ∑' c, g c := by
        rw [← e1.tsum_eq, ← hsumm.tsum_mul_left (u 0)]; exact tsum_congr he1_eq
      have hpart' : ∑' c, g c = (∑' c : S, g c.1) + (∑' c : ↑Sᶜ, g c.1) := hpart
      conv_lhs => rw [hpart', h0, h1]
    have hmul0 : (∑' c, g c) * (1 - u 0) =
        ∑' c' : Fin m → ℕ, ∏ i : Fin m, (u i.succ) ^ (c' i) := by
      calc (∑' c, g c) * (1 - u 0) = (∑' c, g c) - u 0 * ∑' c, g c := by ring
        _ = _ := sub_eq_of_eq_add hsplit
    rw [Fin.prod_univ_succ, show (∑' c, g c) * ((1 - u 0) * ∏ i : Fin m, (1 - u i.succ)) =
      ((∑' c, g c) * (1 - u 0)) * ∏ i : Fin m, (1 - u i.succ) from by ring, hmul0]
    exact ih (fun i ↦ u i.succ) (fun i ↦ hu i.succ)

private lemma prod_one_sub_colMult_eq_qPochhammer {R : Type*} [CommRing R] (m : ℕ) :
    (∏ h : Fin m, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ ((h.1 + 2) / 2) * X 0)) =
      QAnalogue.qPochhammer (X 1 * X 0) (X 1) ((m + 1) / 2) *
        QAnalogue.qPochhammer (X 1 * X 0) (X 1) (m / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (k + k + 1) / 2 = k := by omega
      have h2 : (k + k) / 2 = k := by omega
      have h3 : (k + k + 1 + 1) / 2 = k + 1 := by omega
      simp only [h1, h2, h3]
      rw [QAnalogue.qPochhammer_succ_right,
        show (1 - (X 1 * X 0) * (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ k) =
          1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (k + 1) * X 0 from by rw [pow_succ']; ring]
      ring
    · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      have h3 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
      simp only [h1, h2, h3]
      rw [QAnalogue.qPochhammer_succ_right,
        show (1 - (X 1 * X 0) * (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ k) =
          1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (k + 1) * X 0 from by rw [pow_succ']; ring]
      ring

/-- Mork's bounded-rows odd-row-sum generating function identity in `MvPowerSeries (Fin 2) R`. -/
theorem hasSum_colLen_le_schmidtWeight_mul_qPochhammer {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] (m : ℕ) :
    (∑' ρ : { ρ : _root_.YoungDiagram // ρ.colLen 0 ≤ m },
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ ρ.1.rowLen 0 *
        (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ YoungDiagram.schmidtWeight 2 1 ρ.1) *
      QAnalogue.qPochhammer (X 1 * X 0) (X 1) ((m + 1) / 2) *
      QAnalogue.qPochhammer (X 1 * X 0) (X 1) (m / 2) = 1 := by
  let u : Fin m → _root_.MvPowerSeries (Fin 2) R := fun h ↦ (X 1) ^ ((h.1 + 2) / 2) * X 0
  have hu : ∀ h, constantCoeff (u h) = 0 := fun h ↦ by simp [u]
  have htsum : (∑' ρ : { ρ : _root_.YoungDiagram // ρ.colLen 0 ≤ m },
        (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ ρ.1.rowLen 0 *
          (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ YoungDiagram.schmidtWeight 2 1 ρ.1) =
      ∑' c : Fin m → ℕ, ∏ h : Fin m, (u h) ^ (c h) := by
    rw [← (YoungDiagram.colMultEquiv m).symm.tsum_eq]
    refine tsum_congr fun c ↦ ?_
    rw [YoungDiagram.rowLen_zero_colMultEquiv_symm,
      YoungDiagram.schmidtWeight_two_one_colMultEquiv_symm]
    simp_rw [u, mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [mul_comm, Finset.sum_congr rfl fun h _ ↦ Nat.mul_comm ((h.1 + 2) / 2) (c h)]
  rw [htsum, mul_assoc, ← prod_one_sub_colMult_eq_qPochhammer m]
  exact tsum_prod_pow_mul_prod_one_sub m u hu

end CauchyAndEulerProducts

end MvPowerSeries

end Papers.arxiv_2207_14586
