module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Göloğlu, Lukas Kölsch, "Counting the
   number of non-isotopic Taniguchi semifields", arXiv:2207.13497,
   https://arxiv.org/abs/2207.13497. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13497.Bluher

/-!
# Counting Non-Isotopic Taniguchi Semifields (`Theorem thm_count` & Section 6)

Formalization of `Theorem \label{thm_count}` (Section 5) and the asymptotic
lower bound for $3 \mid m$ (Section 6) from Faruk Göloğlu and Lukas Kölsch, *Counting the number
of non-isotopic Taniguchi semifields* (`arXiv:2207.13497`):

1. **Admissible parameter counts (`card_validAlpha`, `card_validBZero`, `card_validBOne`)**:
   For $q = p^k$, $d = \gcd(k, m)$, and $l = m / d$:
   - There are $(p^d - 2) \cdot \frac{p^m - 1}{p^d - 1}$ admissible $\alpha \in \mathbb{F}_{p^m}^*$.
   - For $a = 0$, there are $p^d \cdot \frac{p^m - 1}{p^d + 1}$ admissible $b$ when $l$ is even,
     $\frac{p^m - 1}{2}$ when $p, l$ are odd, and $0$ when $p = 2$ and $l$ is odd.
   - For $a = 1$, there are $N(p, m)$ admissible $b$ (determined by `Theorem bluher`).
2. **Orbit-counting bounds (`nonIsotopicTaniguchiCount_one_bounds`,
   `nonIsotopicTaniguchiCount_zero_bounds`, `card_quotient_totalTaniguchiSetoid`,
   `Theorem thm_count`)**:
   Denoting by $N_T(p, k, m, a)$ the number of Albert isotopy classes of Taniguchi semifields
   $T(p^k, \alpha, a, b)$ on $\mathbb{F}_{p^m} \times \mathbb{F}_{p^m}$ ($0 < k < m / 2$):
   - $\frac{(p^d - 2) N(p, m)}{m} \le N_T(p, k, m, 1) \le (p^d - 2) N(p, m)$,
   - $\frac{(p^d - 2) p^d}{m} \le N_T(p, k, m, 0) \le (p^d - 2) p^d$ if $l$ is even,
   - $\frac{p^d - 2}{m} \le N_T(p, k, m, 0) \le p^d - 2$ if $p, l$ are odd, and
     $N_T(p, k, m, 0) = 0$ if $p = 2$ and $l$ is odd.
   Summing over $1 \le k \le \lfloor (m - 1)/2 \rfloor$ (i.e. $1 \le k < m/2$) gives the exact
   cardinality of all Taniguchi isotopy classes (`card_quotient_totalTaniguchiSetoid`):
   $N_T(p, m) = \sum_{k=1}^{\lfloor (m-1)/2 \rfloor} (N_T(p, k, m, 0) + N_T(p, k, m, 1))$.
3. **Section 6 bound for $3 \mid m$**:
   When $m = 3 s$ ($s \ge 1$) and $p$ is odd,
   $N_T(p, 3s) \ge \frac{(p^s - 2)(p^{4s} - 1)}{6s(p^s + 1)}$.

## Main declarations

- `validAlpha`, `card_validAlpha`, `validBZero`, `card_validBZero`, `validBOne`, `card_validBOne`:
  admissible parameter sets and exact cardinalities.
- `taniguchiIsotopySetoid`, `nonIsotopicTaniguchiCount`, `totalNonIsotopicTaniguchiCount`,
  `totalTaniguchiSetoid`: Albert isotopy class counts $N_T(p, k, m, a)$ and $N_T(p, m)$.
- `nonIsotopicTaniguchiCount_one_bounds`, `nonIsotopicTaniguchiCount_zero_bounds`,
  `nonIsotopicTaniguchiCount_zero_eq_zero`, `card_quotient_totalTaniguchiSetoid`:
  `Theorem thm_count`.
- `totalNonIsotopicTaniguchiCount_div_three_bound`: Section 6 lower bound when $3 \mid m$.

## Source correspondence

- `taniguchi_sf_final_faruk.tex`:
  - Theorem `\label{thm_count}`: `nonIsotopicTaniguchiCount_one_bounds`,
    `nonIsotopicTaniguchiCount_zero_bounds`, `nonIsotopicTaniguchiCount_zero_eq_zero`,
    `totalNonIsotopicTaniguchiCount`, `card_quotient_totalTaniguchiSetoid`.
  - Section 6: `totalNonIsotopicTaniguchiCount_div_three_bound`.

## Formalization notes

- In `Theorem thm_count` (`taniguchi_sf_final_faruk.tex`, line 596), the total count $N_T(p, m)$
  is printed as a sum over $1 \le k \le \lfloor m / 2 \rfloor$, whereas the theorem hypothesis
  (line 589) and proof (line 603) restrict to $1 \le k < m / 2$, i.e.
  $1 \le k \le \lfloor (m - 1) / 2 \rfloor$ (excluding $k = m / 2$ when $m$ is even; see
  `Papers/arxiv_2207_13497/README.md` under `## Formalization Notes` and `Counterexamples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2207_13497

section ParameterCounts

/-- Finset of admissible `α ∈ F` (`α ≠ 0` and `-α` is not a `(p ^ k - 1)`-st power in `F`). -/
def validAlpha (p k : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset F :=
  Finset.univ.filter (fun α : F ↦ α ≠ 0 ∧ ∀ c : F, c ^ (p ^ k - 1) ≠ -α)

/-- Finset of admissible `b ∈ F` for `a = 0` (`b ≠ 0` and `x ^ (p ^ k + 1) + b = 0` has no root). -/
def validBZero (p k : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset F :=
  Finset.univ.filter (fun b : F ↦ b ≠ 0 ∧ ∀ x : F, x ^ (p ^ k + 1) + b ≠ 0)

/-- Finset of admissible `b ∈ F` for `a = 1`
(`b ≠ 0` and `x ^ (p ^ k + 1) + x + b = 0` has no root). -/
def validBOne (p k : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset F :=
  Finset.univ.filter (fun b : F ↦ b ≠ 0 ∧ ∀ x : F, x ^ (p ^ k + 1) + x + b ≠ 0)

private theorem card_powMonoidHom_units_range {p m : ℕ} (F : Type*)
    [Field F] [Fintype F] (hcard : Fintype.card F = p ^ m) (n : ℕ) (hn : 0 < n) :
    Nat.card ↥((powMonoidHom n : Fˣ →* Fˣ).range) = (p ^ m - 1) / Nat.gcd n (p ^ m - 1) := by
  classical
  have hlag := Subgroup.card_mul_index (powMonoidHom n : Fˣ →* Fˣ).ker
  have hker := card_powMonoidHom_units_ker F n
  have hrng := Nat.card_congr
    (QuotientGroup.quotientKerEquivRange (powMonoidHom n : Fˣ →* Fˣ)).toEquiv
  rw [hker, hcard, Nat.gcd_comm] at hlag
  rw [← hrng, ← Subgroup.index_eq_card]
  have hpos : 0 < Nat.gcd n (p ^ m - 1) := Nat.gcd_pos_of_pos_left _ hn
  rw [Nat.card_eq_fintype_card, Fintype.card_units, hcard] at hlag
  exact Nat.eq_div_of_mul_eq_right hpos.ne' hlag

/-- Cardinality of `validAlpha p k F` is `(p ^ d - 2) * ((p ^ m - 1) / (p ^ d - 1))` where
`d = gcd(k, m)` and `|F| = p ^ m`. -/
theorem card_validAlpha {p m : ℕ} [Fact (Nat.Prime p)] (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (hcard : Fintype.card F = p ^ m) (_hm : 0 < m) (k : ℕ) (hk : 0 < k) :
    (validAlpha p k F).card =
      (p ^ Nat.gcd k m - 2) * ((p ^ m - 1) / (p ^ Nat.gcd k m - 1)) := by
  let d := Nat.gcd k m
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m hk
  have hq_sub_pos : 0 < p ^ k - 1 := by
    have : 2 ≤ p ^ k := by
      calc
        2 ≤ p := (Fact.out : Nat.Prime p).two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hk
    omega
  have hd_ge2 : 2 ≤ p ^ d := by
    calc
      2 ≤ p := (Fact.out : Nat.Prime p).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ d := Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hd_pos
  let H := (powMonoidHom (p ^ k - 1) : Fˣ →* Fˣ).range
  have hH_card : Nat.card ↥H = (p ^ m - 1) / (p ^ d - 1) := by
    have h1 := card_powMonoidHom_units_range F hcard (p ^ k - 1) hq_sub_pos
    rwa [gcd_prime_pow_sub_one_prime_pow_sub_one] at h1
  let badU : Finset Fˣ := Finset.univ.filter (fun u : Fˣ ↦ (-u) ∈ H)
  have hbad_card : badU.card = (p ^ m - 1) / (p ^ d - 1) := by
    rw [← hH_card, Nat.card_eq_fintype_card]
    refine Finset.card_bij
      (fun u hu ↦ (⟨-u, (Finset.mem_filter.mp hu).2⟩ : ↥H))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun u₁ _ u₂ _ h ↦ neg_injective (congrArg Subtype.val h))
      (fun v _ ↦ ⟨-(v : Fˣ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        Subtype.ext (neg_neg (v : Fˣ))⟩)
  have hbij : (validAlpha p k F).card = (Finset.univ \ badU).card := by
    refine Finset.card_bij
      (fun α hα ↦ Units.mk0 α (Finset.mem_filter.mp hα).2.1)
      (fun α hα ↦ ?_)
      (fun α₁ _ α₂ _ h ↦ congrArg Units.val h)
      (fun u hu ↦ ?_)
    · obtain ⟨_, hnot⟩ := (Finset.mem_filter.mp hα).2
      rw [Finset.mem_sdiff, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun ⟨_, hmem⟩ ↦ ?_⟩
      rcases hmem with ⟨c, hc⟩
      exact hnot (c : F) (congrArg Units.val hc)
    · refine ⟨(u : F), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.ne_zero, fun c hc ↦ ?_⟩,
        Units.mk0_val u _⟩
      have hc0 : c ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow hq_sub_pos.ne'] at hc
        exact neg_ne_zero.mpr u.ne_zero hc.symm
      apply (Finset.mem_sdiff.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Units.mk0 c hc0, ?_⟩⟩
      ext; exact hc
  rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ badU), Finset.card_univ,
    Fintype.card_units, hcard, hbad_card]
  have hdvd : p ^ d - 1 ∣ p ^ m - 1 := by
    rw [← gcd_prime_pow_sub_one_prime_pow_sub_one p k m]
    exact Nat.gcd_dvd_right _ _
  have hmul : (p ^ d - 1) * ((p ^ m - 1) / (p ^ d - 1)) = p ^ m - 1 :=
    Nat.mul_div_cancel' hdvd
  dsimp [d] at hmul hd_ge2 ⊢
  set q := (p ^ m - 1) / (p ^ Nat.gcd k m - 1)
  calc
    p ^ m - 1 - q = (p ^ Nat.gcd k m - 1) * q - q := by rw [hmul]
    _ = ((p ^ Nat.gcd k m - 2) + 1) * q - q := by congr 2; omega
    _ = (p ^ Nat.gcd k m - 2) * q + q - q := by rw [add_mul, one_mul]
    _ = (p ^ Nat.gcd k m - 2) * q := Nat.add_sub_cancel _ _

/-- Cardinality of `validBZero p k F` is `(p ^ m - 1) - (p ^ m - 1) / gcd(p ^ m - 1, p ^ k + 1)`. -/
theorem card_validBZero {p m : ℕ} [Fact (Nat.Prime p)] (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (hcard : Fintype.card F = p ^ m) (_hm : 0 < m) (k : ℕ) (_hk : 0 < k) :
    let d := Nat.gcd k m
    let l := m / d
    (validBZero p k F).card =
      if Even l then p ^ d * ((p ^ m - 1) / (p ^ d + 1))
      else if p = 2 then 0
      else (p ^ m - 1) / 2 := by
  intro d l
  let g := Nat.gcd (p ^ m - 1) (p ^ k + 1)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by positivity)
  let H := (powMonoidHom (p ^ k + 1) : Fˣ →* Fˣ).range
  have hH_card : Nat.card ↥H = (p ^ m - 1) / g := by
    have h1 := card_powMonoidHom_units_range F hcard (p ^ k + 1) (by positivity)
    rwa [Nat.gcd_comm] at h1
  let badU : Finset Fˣ := Finset.univ.filter (fun u : Fˣ ↦ (-u) ∈ H)
  have hbad_card : badU.card = (p ^ m - 1) / g := by
    rw [← hH_card, Nat.card_eq_fintype_card]
    refine Finset.card_bij
      (fun u hu ↦ (⟨-u, (Finset.mem_filter.mp hu).2⟩ : ↥H))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun u₁ _ u₂ _ h ↦ neg_injective (congrArg Subtype.val h))
      (fun v _ ↦ ⟨-(v : Fˣ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        Subtype.ext (neg_neg (v : Fˣ))⟩)
  have hbij : (validBZero p k F).card = (Finset.univ \ badU).card := by
    refine Finset.card_bij
      (fun b hb ↦ Units.mk0 b (Finset.mem_filter.mp hb).2.1)
      (fun b hb ↦ ?_)
      (fun b₁ _ b₂ _ h ↦ congrArg Units.val h)
      (fun u hu ↦ ?_)
    · obtain ⟨_, hnot⟩ := (Finset.mem_filter.mp hb).2
      rw [Finset.mem_sdiff, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun ⟨_, hmem⟩ ↦ ?_⟩
      rcases hmem with ⟨c, hc⟩
      have hc_eq : (c : F) ^ (p ^ k + 1) = -b := congrArg Units.val hc
      exact hnot (c : F) (by linear_combination hc_eq)
    · refine ⟨(u : F), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.ne_zero, fun x hx ↦ ?_⟩,
        Units.mk0_val u _⟩
      have hx0 : x ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow (by positivity), zero_add] at hx
        exact u.ne_zero hx
      apply (Finset.mem_sdiff.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Units.mk0 x hx0, ?_⟩⟩
      ext
      have hx_eq : x ^ (p ^ k + 1) = -(u : F) := by linear_combination hx
      exact hx_eq
  rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ badU), Finset.card_univ,
    Fintype.card_units, hcard, hbad_card]
  have hg_val : g = if Even l then p ^ d + 1 else if p = 2 then 1 else 2 := by
    dsimp [g, d, l]
    rw [Nat.gcd_comm]
    exact gcd_prime_pow_add_one_prime_pow_sub_one k m
  have hg_dvd : g ∣ p ^ m - 1 := Nat.gcd_dvd_left _ _
  have hmul : g * ((p ^ m - 1) / g) = p ^ m - 1 := Nat.mul_div_cancel' hg_dvd
  rw [hg_val] at hmul ⊢
  split_ifs with hl_even hp2
  · have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p (Fact.out : Nat.Prime p).pos
    have h2 : (p ^ m - 1) / (p ^ d + 1) ≤ p ^ m - 1 := Nat.div_le_self _ _
    simp only [hl_even, ↓reduceIte] at hmul
    zify [h1, h2] at hmul ⊢
    linear_combination -hmul
  · simp
  · simp only [hl_even, hp2, ↓reduceIte] at hmul
    have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p (Fact.out : Nat.Prime p).pos
    have h2 : (p ^ m - 1) / 2 ≤ p ^ m - 1 := Nat.div_le_self _ _
    zify [h1, h2] at hmul ⊢
    linear_combination -hmul

/-- Cardinality of `validBOne p k F` equals `N(p, m)` from `Theorem bluher`. -/
theorem card_validBOne {p m : ℕ} [Fact (Nat.Prime p)] (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [CharP F p] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ m) (hm : 0 < m)
    (k : ℕ) (hk : 0 < k) :
    let d := Nat.gcd k m
    let l := m / d
    (validBOne p k F).card =
      if Even l then (p ^ (m + d) - p ^ d) / (2 * (p ^ d + 1))
      else if p = 2 then (p ^ (m + d) + p ^ d) / (2 * (p ^ d + 1))
      else (p ^ (m + d) - 1) / (2 * (p ^ d + 1)) := by
  have heq : validBOne p k F =
      Finset.univ.filter (fun b : F ↦ ∀ x : F, x ^ (p ^ k + 1) + x + b ≠ 0) := by
    ext b
    simp only [validBOne, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro h hb0
    exact h 0 (by simp [hb0])
  rw [heq]
  exact bluher_projPoly_no_root_card F hcard hm k hk

end ParameterCounts

section OrbitCounting

/-- Setoid of Albert isotopy over `ZMod p` on admissible `(α, b)` parameter pairs for fixed
`(p, m, k, a)`. -/
def taniguchiIsotopySetoid (p m k : ℕ) [Fact (Nat.Prime p)] (F : Type*) [Field F] [Fintype F]
    [CharP F p] [Algebra (ZMod p) F] (a : F) :
    Setoid {ab : F × F // IsTaniguchiParam p m k F ab.1 a ab.2} where
  r x y := NonAssocRing.AreIsotopic (ZMod p)
    (TaniguchiMul F p k x.1.1 a x.1.2) (TaniguchiMul F p k y.1.1 a y.1.2)
  iseqv :=
    { refl := fun _ ↦ NonAssocRing.AreIsotopic.refl _ _
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

/-- Number `N_T(p, k, m, a)` of pairwise non-isotopic Taniguchi pre-semifields
`T(p ^ k, α, a, b)` over `F`. -/
noncomputable def nonIsotopicTaniguchiCount (p m k : ℕ) [Fact (Nat.Prime p)] (F : Type*)
    [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] (a : F) : ℕ :=
  Nat.card (Quotient (taniguchiIsotopySetoid p m k F a))

/-- Total number `N_T(p, m)` of pairwise non-isotopic Taniguchi semifields of order `p ^ (2 * m)`
with `1 ≤ k < m / 2` (`Theorem thm_count`, corrected upper limit `⌊(m - 1) / 2⌋`). -/
noncomputable def totalNonIsotopicTaniguchiCount (p m : ℕ) [Fact (Nat.Prime p)] (F : Type*)
    [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] : ℕ :=
  ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
    (nonIsotopicTaniguchiCount p m k F 0 + nonIsotopicTaniguchiCount p m k F 1)

/-- General finite fiber-size bound: if `q : α → β` is surjective on finite types and every fiber
`q ⁻¹' {y}` satisfies `L ≤ #{x | q x = y} ≤ U`, then `L * #β ≤ #α` and `#α ≤ U * #β`. -/
private lemma card_bounds_of_fiber_bounds {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (q : α → β) (hq : Function.Surjective q) (L U : ℕ)
    (hfib : ∀ y : β, L ≤ (Finset.univ.filter (fun x : α ↦ q x = y)).card ∧
      (Finset.univ.filter (fun x : α ↦ q x = y)).card ≤ U) :
    L * Fintype.card β ≤ Fintype.card α ∧ Fintype.card α ≤ U * Fintype.card β := by
  have hpart : Fintype.card α = ∑ y : β, (Finset.univ.filter (fun x : α ↦ q x = y)).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image q Finset.univ]
    have himg : Finset.univ.image q = Finset.univ :=
      Finset.eq_univ_of_forall fun y ↦ Finset.mem_image.mpr ⟨(hq y).choose, Finset.mem_univ _,
        (hq y).choose_spec⟩
    rw [himg]
  rw [hpart]
  constructor
  · calc
      L * Fintype.card β = ∑ _y : β, L := by simp [mul_comm]
      _ ≤ ∑ y : β, (Finset.univ.filter (fun x : α ↦ q x = y)).card :=
        Finset.sum_le_sum fun y _ ↦ (hfib y).1
  · calc
      ∑ y : β, (Finset.univ.filter (fun x : α ↦ q x = y)).card ≤ ∑ _y : β, U :=
        Finset.sum_le_sum fun y _ ↦ (hfib y).2
      _ = U * Fintype.card β := by simp [mul_comm]

/-- First part of `Theorem thm_count`: for `0 < k < m / 2` and `(p, m) ≠ (2, 6)`,
`((p ^ d - 2) * N(p, m)) / m ≤ N_T(p, k, m, 1) ≤ (p ^ d - 2) * N(p, m)`. -/
theorem nonIsotopicTaniguchiCount_one_bounds {p m k : ℕ} [Fact (Nat.Prime p)] (F : Type*)
    [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m) (hk1 : 1 ≤ k) (hk2 : 2 * k < m)
    (hnot_exc : ¬ p.IsZsigmondyException m) :
    let d := Nat.gcd k m
    let Npm := (validBOne p k F).card
    (p ^ d - 2) * Npm ≤ m * nonIsotopicTaniguchiCount p m k F 1 ∧
      nonIsotopicTaniguchiCount p m k F 1 ≤ (p ^ d - 2) * Npm := by
  classical
  intro d Npm
  have hm : 0 < m := by omega
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m hk1
  have hq_sub_pos : 0 < p ^ k - 1 := by
    have : 2 ≤ p ^ k := by
      calc
        2 ≤ p := (Fact.out : Nat.Prime p).two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hk1
    omega
  let P1 := {ab : F × F // IsTaniguchiParam p m k F ab.1 1 ab.2}
  have hP1_eqv : P1 ≃ (validAlpha p k F × validBOne p k F) :=
    { toFun := fun x ↦ ⟨⟨x.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.alpha_ne_zero,
          x.2.not_pow_sub_one⟩⟩,
        ⟨x.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.b_ne_zero, fun z hz ↦ by
          have h := x.2.projPoly_ne_zero z; simp only [one_mul] at h; exact h hz⟩⟩⟩
      invFun := fun y ↦ ⟨(y.1.1, y.2.1),
        ⟨Fact.out, hm, hcard, hk1, by omega, by omega,
          (Finset.mem_filter.mp y.1.2).2.2,
          fun x h ↦ by
            simp only [one_mul] at h
            exact (Finset.mem_filter.mp y.2.2).2.2 x h⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  let H := (powMonoidHom (p ^ k - 1) : Fˣ →* Fˣ).range
  have hH_card : Nat.card ↥H = (p ^ m - 1) / (p ^ d - 1) := by
    have h1 := card_powMonoidHom_units_range F hcard (p ^ k - 1) hq_sub_pos
    rwa [gcd_prime_pow_sub_one_prime_pow_sub_one] at h1
  let cosetSize := (p ^ m - 1) / (p ^ d - 1)
  have hcoset_pos : 0 < cosetSize := by
    dsimp [cosetSize]
    have hdvd : p ^ d - 1 ∣ p ^ m - 1 := by
      rw [← gcd_prime_pow_sub_one_prime_pow_sub_one p k m]; exact Nat.gcd_dvd_right _ _
    have h1 : 1 ≤ p ^ m - 1 := by
      have : 2 ≤ p ^ m := by
        calc
          2 ≤ p := (Fact.out : Nat.Prime p).two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ m := Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hm
      omega
    exact Nat.div_pos (Nat.le_of_dvd h1 hdvd) (by
      have : 2 ≤ p ^ d := by
        calc
          2 ≤ p := (Fact.out : Nat.Prime p).two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ d := Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hd_pos
      omega)
  let q : P1 → Quotient (taniguchiIsotopySetoid p m k F 1) := Quotient.mk _
  have hfib : ∀ y : Quotient (taniguchiIsotopySetoid p m k F 1),
      cosetSize ≤ (Finset.univ.filter (fun x : P1 ↦ q x = y)).card ∧
      (Finset.univ.filter (fun x : P1 ↦ q x = y)).card ≤ m * cosetSize := by
    intro y
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep y
    let fiberT := fun t : Fin m ↦ Finset.univ.filter (fun x : P1 ↦
      (∃ u : Fˣ, (u : F) ^ (p ^ k - 1) = x.1.1 ^ (p ^ t.val) / x₀.1.1) ∧
      x₀.1.2 = x.1.2 ^ (p ^ t.val))
    have hfib_union : Finset.univ.filter (fun x : P1 ↦ q x = Quotient.mk _ x₀) =
        Finset.univ.biUnion fiberT := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiberT]
      dsimp only [q]
      rw [Quotient.eq]
      change NonAssocRing.AreIsotopic (ZMod p)
        (TaniguchiMul F p k x.1.1 1 x.1.2) (TaniguchiMul F p k x₀.1.1 1 x₀.1.2) ↔ _
      rw [taniguchi_isotopy_classification_lt x.2 x₀.2 hk2 (by omega)
        (Or.inr rfl) (Or.inr rfl) hnot_exc]
      simp
    have hfibT_card : ∀ t : Fin m, (fiberT t).card = cosetSize := by
      intro t
      let α₀u : Fˣ := Units.mk0 x₀.1.1 x₀.2.alpha_ne_zero
      let b₀_inv : F := x₀.1.2 ^ (p ^ (m - t.val))
      have hb₀_pow : b₀_inv ^ (p ^ t.val) = x₀.1.2 := by
        dsimp [b₀_inv]
        rw [← pow_mul, ← pow_add, show m - t.val + t.val = m by omega, x₀.2.pow_prime_pow_m]
      let φ : ↥H ≃ fiberT t :=
        { toFun := fun h ↦
            let α_val := (h.1 * α₀u : Fˣ).val ^ (p ^ (m - t.val))
            have hα_pow : α_val ^ (p ^ t.val) = (h.1 * α₀u : Fˣ).val := by
              dsimp [α_val]
              rw [← pow_mul, ← pow_add, show m - t.val + t.val = m by omega, x₀.2.pow_prime_pow_m]
            have hα_ad : IsTaniguchiParam p m k F α_val 1 b₀_inv := by
              refine ⟨Fact.out, hm, hcard, hk1, by omega, by omega, fun c hc ↦ ?_, fun z hz ↦ ?_⟩
              · have hc_pow := congrArg (fun w : F ↦ w ^ (p ^ t.val)) hc
                rw [← pow_mul, mul_comm (p ^ k - 1), pow_mul,
                  x₀.2.neg_pow_prime_pow] at hc_pow
                rw [hα_pow] at hc_pow
                rcases h.2 with ⟨u, hu⟩
                have hu' : (u : F) ^ (p ^ k - 1) = (h.1 : F) := by
                  simpa [powMonoidHom_apply, Units.val_pow_eq_pow_val] using congrArg Units.val hu
                have h1 : ((c ^ (p ^ t.val)) * (u : F)⁻¹) ^ (p ^ k - 1) = -x₀.1.1 := by
                  rw [mul_pow, inv_pow, hc_pow, Units.val_mul, hu']
                  have hα₀ : (α₀u : F) = x₀.1.1 := rfl
                  have hh_ne : ((h.1 : Fˣ) : F) ≠ 0 := Units.ne_zero _
                  rw [hα₀]
                  field_simp [hh_ne]
                exact x₀.2.not_pow_sub_one _ h1
              · have hz_pow := congrArg (fun w : F ↦ w ^ (p ^ t.val)) hz
                rw [one_mul, x₀.2.add_pow_prime_pow, x₀.2.add_pow_prime_pow,
                  ← pow_mul, mul_comm (p ^ k + 1), pow_mul, hb₀_pow] at hz_pow
                exact x₀.2.projPoly_ne_zero (z ^ (p ^ t.val))
                  (by simpa [one_mul,
                    zero_pow (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero)] using hz_pow)
            ⟨⟨(α_val, b₀_inv), hα_ad⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rcases h.2 with ⟨u, hu⟩
              refine ⟨⟨u, ?_⟩, hb₀_pow.symm⟩
              have hα₀ : (α₀u : F) = x₀.1.1 := rfl
              rw [hα_pow, Units.val_mul, hα₀, mul_div_cancel_right₀ _ x₀.2.alpha_ne_zero]
              simpa [powMonoidHom_apply] using congrArg Units.val hu⟩⟩
          invFun := fun x ↦
            let αu : Fˣ := Units.mk0 (x.1.1.1 ^ (p ^ t.val)) (pow_ne_zero _ x.1.2.alpha_ne_zero)
            ⟨αu / α₀u, by
              obtain ⟨⟨u, hu⟩, _⟩ := (Finset.mem_filter.mp x.2).2
              refine ⟨u, ?_⟩
              simp only [powMonoidHom_apply, Units.ext_iff, Units.val_pow_eq_pow_val,
                Units.val_div_eq_div_val]
              exact hu⟩
          left_inv := fun h ↦ by
            apply Subtype.ext
            apply Units.ext
            simp only [Units.val_div_eq_div_val, Units.val_mk0, α₀u]
            rw [← pow_mul, ← pow_add, show m - t.val + t.val = m by omega, x₀.2.pow_prime_pow_m,
              Units.val_mul, Units.val_mk0, mul_div_cancel_right₀ _ x₀.2.alpha_ne_zero]
          right_inv := fun x ↦ by
            obtain ⟨⟨u, hu⟩, hb_eq⟩ := (Finset.mem_filter.mp x.2).2
            apply Subtype.ext
            apply Subtype.ext
            apply Prod.ext
            · simp only [Units.val_div_eq_div_val, Units.val_mk0, α₀u, Units.val_mul,
                div_mul_cancel₀ _ x₀.2.alpha_ne_zero, ← pow_mul, ← pow_add]
              rw [show t.val + (m - t.val) = m by omega, x₀.2.pow_prime_pow_m]
            · dsimp [b₀_inv]
              rw [hb_eq, ← pow_mul, ← pow_add, show t.val + (m - t.val) = m by omega,
                x.1.2.pow_prime_pow_m] }
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_congr φ, hH_card]
    rw [hfib_union]
    constructor
    · let t₀ : Fin m := ⟨0, hm⟩
      have hsub : fiberT t₀ ⊆ Finset.univ.biUnion fiberT :=
        Finset.subset_biUnion_of_mem fiberT (Finset.mem_univ t₀)
      calc
        cosetSize = (fiberT t₀).card := (hfibT_card t₀).symm
        _ ≤ (Finset.univ.biUnion fiberT).card := Finset.card_le_card hsub
    · calc
        (Finset.univ.biUnion fiberT).card ≤ ∑ t : Fin m, (fiberT t).card := Finset.card_biUnion_le
        _ = m * cosetSize := by simp [hfibT_card]
  have hP1_card : Fintype.card P1 = (p ^ d - 2) * cosetSize * Npm := by
    rw [Fintype.card_congr hP1_eqv, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
      card_validAlpha F hcard hm k hk1]
  have hbnd := card_bounds_of_fiber_bounds q Quotient.mk_surjective cosetSize (m * cosetSize) hfib
  rw [hP1_card, ← Nat.card_eq_fintype_card] at hbnd
  constructor
  · have h1 : (p ^ d - 2) * Npm * cosetSize ≤
        (m * nonIsotopicTaniguchiCount p m k F 1) * cosetSize := by
      calc
        (p ^ d - 2) * Npm * cosetSize = (p ^ d - 2) * cosetSize * Npm := by ring
        _ ≤ m * cosetSize * nonIsotopicTaniguchiCount p m k F 1 := hbnd.2
        _ = m * nonIsotopicTaniguchiCount p m k F 1 * cosetSize := by ring
    exact Nat.le_of_mul_le_mul_right h1 hcoset_pos
  · have h2 : nonIsotopicTaniguchiCount p m k F 1 * cosetSize ≤ (p ^ d - 2) * Npm * cosetSize := by
      calc
        nonIsotopicTaniguchiCount p m k F 1 * cosetSize =
            cosetSize * nonIsotopicTaniguchiCount p m k F 1 := by ring
        _ ≤ (p ^ d - 2) * cosetSize * Npm := hbnd.1
        _ = (p ^ d - 2) * Npm * cosetSize := by ring
    exact Nat.le_of_mul_le_mul_right h2 hcoset_pos

/-- Case `p = 2` and `l = m / gcd(k, m)` odd of `Theorem thm_count`: `N_T(2, k, m, 0) = 0`. -/
theorem nonIsotopicTaniguchiCount_zero_eq_zero {m k : ℕ} (F : Type*)
    [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    (hcard : Fintype.card F = 2 ^ m) (hm : 0 < m) (hk : 0 < k)
    (hl_odd : Odd (m / Nat.gcd k m)) :
    nonIsotopicTaniguchiCount 2 m k F 0 = 0 := by
  classical
  have hB0 : (validBZero 2 k F).card = 0 := by
    have hc := card_validBZero (p := 2) F hcard hm k hk
    simp only [Nat.not_even_iff_odd.mpr hl_odd, ↓reduceIte] at hc
    exact hc
  have hempty : IsEmpty {ab : F × F // IsTaniguchiParam 2 m k F ab.1 0 ab.2} := by
    refine ⟨fun x ↦ ?_⟩
    have hb_mem : x.1.2 ∈ validBZero 2 k F :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.b_ne_zero, fun z hz ↦ by
        have h := x.2.projPoly_ne_zero z
        simp only [zero_mul, add_zero] at h
        exact h hz⟩
    rw [Finset.card_eq_zero.mp hB0] at hb_mem
    exact Finset.notMem_empty _ hb_mem
  rw [nonIsotopicTaniguchiCount, Nat.card_eq_zero]
  exact Or.inl inferInstance

/-- Second part of `Theorem thm_count`: for `0 < k < m / 2`, `(p, m) ≠ (2, 6)`, and
`¬ (p = 2 ∧ Odd l)`:
- if `l` is even: `(p ^ d - 2) * p ^ d ≤ m * N_T(p, k, m, 0)` and
  `N_T(p, k, m, 0) ≤ (p ^ d - 2) * p ^ d`,
- if `p, l` are odd: `p ^ d - 2 ≤ m * N_T(p, k, m, 0)` and `N_T(p, k, m, 0) ≤ p ^ d - 2`. -/
theorem nonIsotopicTaniguchiCount_zero_bounds {p m k : ℕ} [Fact (Nat.Prime p)] (F : Type*)
    [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m) (hk1 : 1 ≤ k) (hk2 : 2 * k < m)
    (hnot_exc : ¬ p.IsZsigmondyException m)
    (hnot_even_odd : ¬ (p = 2 ∧ Odd (m / Nat.gcd k m))) :
    let d := Nat.gcd k m
    let l := m / d
    let C0 := if Even l then (p ^ d - 2) * p ^ d else p ^ d - 2
    C0 ≤ m * nonIsotopicTaniguchiCount p m k F 0 ∧
      nonIsotopicTaniguchiCount p m k F 0 ≤ C0 := by
  classical
  intro d l C0
  have hm : 0 < m := by omega
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m hk1
  have hq_sub_pos : 0 < p ^ k - 1 := by
    have : 2 ≤ p ^ k := by
      calc
        2 ≤ p := (Fact.out : Nat.Prime p).two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hk1
    omega
  let P0 := {ab : F × F // IsTaniguchiParam p m k F ab.1 0 ab.2}
  have hP0_eqv : P0 ≃ (validAlpha p k F × validBZero p k F) :=
    { toFun := fun x ↦ ⟨⟨x.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.alpha_ne_zero,
          x.2.not_pow_sub_one⟩⟩,
        ⟨x.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.b_ne_zero, fun z hz ↦ by
          have h := x.2.projPoly_ne_zero z; simp only [zero_mul, add_zero] at h; exact h hz⟩⟩⟩
      invFun := fun y ↦ ⟨(y.1.1, y.2.1),
        ⟨Fact.out, hm, hcard, hk1, by omega, by omega,
          (Finset.mem_filter.mp y.1.2).2.2,
          fun z h ↦ by
            simp only [zero_mul, add_zero] at h
            exact (Finset.mem_filter.mp y.2.2).2.2 z h⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  let H₁ := (powMonoidHom (p ^ k - 1) : Fˣ →* Fˣ).range
  let H₂ := (powMonoidHom (p ^ k + 1) : Fˣ →* Fˣ).range
  let g₂ := Nat.gcd (p ^ m - 1) (p ^ k + 1)
  have hg₂_pos : 0 < g₂ := Nat.gcd_pos_of_pos_right _ (by positivity)
  have hH₁_card : Nat.card ↥H₁ = (p ^ m - 1) / (p ^ d - 1) := by
    have h1 := card_powMonoidHom_units_range F hcard (p ^ k - 1) hq_sub_pos
    rwa [gcd_prime_pow_sub_one_prime_pow_sub_one] at h1
  have hH₂_card : Nat.card ↥H₂ = (p ^ m - 1) / g₂ := by
    have h1 := card_powMonoidHom_units_range F hcard (p ^ k + 1) (by omega)
    rwa [Nat.gcd_comm] at h1
  let cosetSize := ((p ^ m - 1) / (p ^ d - 1)) * ((p ^ m - 1) / g₂)
  have hcoset_pos : 0 < cosetSize := by
    have h1 : 0 < (p ^ m - 1) / (p ^ d - 1) := by
      have hdvd : p ^ d - 1 ∣ p ^ m - 1 := by
        rw [← gcd_prime_pow_sub_one_prime_pow_sub_one p k m]; exact Nat.gcd_dvd_right _ _
      have hpm1 : 1 ≤ p ^ m - 1 := by
        have : 2 ≤ p ^ m := by
          calc
            2 ≤ p := (Fact.out : Nat.Prime p).two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ m := Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hm
        omega
      exact Nat.div_pos (Nat.le_of_dvd hpm1 hdvd) (by
        have : 2 ≤ p ^ d := by
          calc
            2 ≤ p := (Fact.out : Nat.Prime p).two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ d := Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hd_pos
        omega)
    have h2 : 0 < (p ^ m - 1) / g₂ := by
      have hpm1 : 1 ≤ p ^ m - 1 := by
        have : 2 ≤ p ^ m := by
          calc
            2 ≤ p := (Fact.out : Nat.Prime p).two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ m := Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hm
        omega
      exact Nat.div_pos (Nat.le_of_dvd hpm1 (Nat.gcd_dvd_left _ _)) hg₂_pos
    exact Nat.mul_pos h1 h2
  let q : P0 → Quotient (taniguchiIsotopySetoid p m k F 0) := Quotient.mk _
  have hfib : ∀ y : Quotient (taniguchiIsotopySetoid p m k F 0),
      cosetSize ≤ (Finset.univ.filter (fun x : P0 ↦ q x = y)).card ∧
      (Finset.univ.filter (fun x : P0 ↦ q x = y)).card ≤ m * cosetSize := by
    intro y
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep y
    let fiberT := fun t : Fin m ↦ Finset.univ.filter (fun x : P0 ↦
      (∃ u : Fˣ, (u : F) ^ (p ^ k - 1) = x.1.1 ^ (p ^ t.val) / x₀.1.1) ∧
      (∃ w : Fˣ, (w : F) ^ (p ^ k + 1) = x.1.2 ^ (p ^ t.val) / x₀.1.2))
    have hfib_union : Finset.univ.filter (fun x : P0 ↦ q x = Quotient.mk _ x₀) =
        Finset.univ.biUnion fiberT := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiberT]
      dsimp only [q]
      rw [Quotient.eq]
      change NonAssocRing.AreIsotopic (ZMod p)
        (TaniguchiMul F p k x.1.1 0 x.1.2) (TaniguchiMul F p k x₀.1.1 0 x₀.1.2) ↔ _
      rw [taniguchi_isotopy_classification_lt x.2 x₀.2 hk2 (by omega)
        (Or.inl rfl) (Or.inl rfl) hnot_exc]
      simp
    have hfibT_card : ∀ t : Fin m, (fiberT t).card = cosetSize := by
      intro t
      let α₀u : Fˣ := Units.mk0 x₀.1.1 x₀.2.alpha_ne_zero
      let b₀u : Fˣ := Units.mk0 x₀.1.2 x₀.2.b_ne_zero
      let φ : (↥H₁ × ↥H₂) ≃ fiberT t :=
        { toFun := fun hw ↦
            let α_val := (hw.1.1 * α₀u : Fˣ).val ^ (p ^ (m - t.val))
            let b_val := (hw.2.1 * b₀u : Fˣ).val ^ (p ^ (m - t.val))
            have hα_pow : α_val ^ (p ^ t.val) = (hw.1.1 * α₀u : Fˣ).val := by
              dsimp [α_val]
              rw [← pow_mul, ← pow_add, show m - t.val + t.val = m by omega, x₀.2.pow_prime_pow_m]
            have hb_pow : b_val ^ (p ^ t.val) = (hw.2.1 * b₀u : Fˣ).val := by
              dsimp [b_val]
              rw [← pow_mul, ← pow_add, show m - t.val + t.val = m by omega, x₀.2.pow_prime_pow_m]
            have hα_ad : IsTaniguchiParam p m k F α_val 0 b_val := by
              refine ⟨Fact.out, hm, hcard, hk1, by omega, by omega, fun c hc ↦ ?_, fun z hz ↦ ?_⟩
              · have hc_pow := congrArg (fun w : F ↦ w ^ (p ^ t.val)) hc
                rw [← pow_mul, mul_comm (p ^ k - 1), pow_mul,
                  x₀.2.neg_pow_prime_pow] at hc_pow
                rw [hα_pow] at hc_pow
                rcases hw.1.2 with ⟨u, hu⟩
                have hu' : (u : F) ^ (p ^ k - 1) = (hw.1.1 : F) := by
                  simpa [powMonoidHom_apply, Units.val_pow_eq_pow_val] using congrArg Units.val hu
                have h1 : ((c ^ (p ^ t.val)) * (u : F)⁻¹) ^ (p ^ k - 1) = -x₀.1.1 := by
                  rw [mul_pow, inv_pow, hc_pow, Units.val_mul, hu']
                  have hα₀ : (α₀u : F) = x₀.1.1 := rfl
                  have hh_ne : ((hw.1.1 : Fˣ) : F) ≠ 0 := Units.ne_zero _
                  rw [hα₀]
                  field_simp [hh_ne]
                exact x₀.2.not_pow_sub_one _ h1
              · have hz_pow := congrArg (fun w : F ↦ w ^ (p ^ t.val)) hz
                rw [zero_mul, add_zero, x₀.2.add_pow_prime_pow,
                  ← pow_mul, mul_comm (p ^ k + 1), pow_mul, hb_pow,
                  zero_pow (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero)] at hz_pow
                rcases hw.2.2 with ⟨w, hw_eq⟩
                have hw' : (w : F) ^ (p ^ k + 1) = (hw.2.1 : F) := by
                  simpa [powMonoidHom_apply, Units.val_pow_eq_pow_val] using
                    congrArg Units.val hw_eq
                have h1 : ((z ^ (p ^ t.val)) * (w : F)⁻¹) ^ (p ^ k + 1) + x₀.1.2 = 0 := by
                  have hb₀_val : (b₀u : F) = x₀.1.2 := rfl
                  rw [Units.val_mul, hb₀_val, ← hw'] at hz_pow
                  have hz' :
                      (z ^ (p ^ t.val)) ^ (p ^ k + 1) = -((w : F) ^ (p ^ k + 1) * x₀.1.2) :=
                    eq_neg_of_add_eq_zero_left hz_pow
                  rw [mul_pow, inv_pow, hz']
                  field_simp [w.ne_zero, pow_ne_zero _ w.ne_zero]
                  ring
                exact x₀.2.projPoly_ne_zero _ (by simpa only [zero_mul, add_zero] using h1)
            ⟨⟨(α_val, b_val), hα_ad⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rcases hw.1.2 with ⟨u, hu⟩
              rcases hw.2.2 with ⟨w, hw_eq⟩
              refine ⟨⟨u, ?_⟩, ⟨w, ?_⟩⟩
              · have hα₀ : (α₀u : F) = x₀.1.1 := rfl
                rw [hα_pow, Units.val_mul, hα₀, mul_div_cancel_right₀ _ x₀.2.alpha_ne_zero]
                simpa [powMonoidHom_apply] using congrArg Units.val hu
              · have hb₀ : (b₀u : F) = x₀.1.2 := rfl
                rw [hb_pow, Units.val_mul, hb₀, mul_div_cancel_right₀ _ x₀.2.b_ne_zero]
                simpa [powMonoidHom_apply] using congrArg Units.val hw_eq⟩⟩
          invFun := fun x ↦
            let αu : Fˣ := Units.mk0 (x.1.1.1 ^ (p ^ t.val)) (pow_ne_zero _ x.1.2.alpha_ne_zero)
            let bu : Fˣ := Units.mk0 (x.1.1.2 ^ (p ^ t.val)) (pow_ne_zero _ x.1.2.b_ne_zero)
            ⟨⟨αu / α₀u, by
                obtain ⟨⟨u, hu⟩, _⟩ := (Finset.mem_filter.mp x.2).2
                refine ⟨u, ?_⟩
                simp only [powMonoidHom_apply, Units.ext_iff, Units.val_pow_eq_pow_val,
                  Units.val_div_eq_div_val]
                exact hu⟩,
             ⟨bu / b₀u, by
                obtain ⟨_, ⟨w, hw⟩⟩ := (Finset.mem_filter.mp x.2).2
                refine ⟨w, ?_⟩
                simp only [powMonoidHom_apply, Units.ext_iff, Units.val_pow_eq_pow_val,
                  Units.val_div_eq_div_val]
                exact hw⟩⟩
          left_inv := fun hw ↦ by
            apply Prod.ext
            · apply Subtype.ext; apply Units.ext
              simp only [Units.val_div_eq_div_val, Units.val_mk0, α₀u]
              rw [← pow_mul, ← pow_add, show m - t.val + t.val = m by omega, x₀.2.pow_prime_pow_m,
                Units.val_mul, Units.val_mk0]
              exact mul_div_cancel_right₀ _ x₀.2.alpha_ne_zero
            · apply Subtype.ext; apply Units.ext
              simp only [Units.val_div_eq_div_val, Units.val_mk0, b₀u]
              rw [← pow_mul, ← pow_add, show m - t.val + t.val = m by omega, x₀.2.pow_prime_pow_m,
                Units.val_mul, Units.val_mk0]
              exact mul_div_cancel_right₀ _ x₀.2.b_ne_zero
          right_inv := fun x ↦ by
            obtain ⟨⟨u, hu⟩, ⟨w, hw_eq⟩⟩ := (Finset.mem_filter.mp x.2).2
            apply Subtype.ext; apply Subtype.ext; apply Prod.ext
            · simp only [Units.val_div_eq_div_val, Units.val_mk0, α₀u, Units.val_mul,
                div_mul_cancel₀ _ x₀.2.alpha_ne_zero, ← pow_mul, ← pow_add]
              rw [show t.val + (m - t.val) = m by omega, x₀.2.pow_prime_pow_m]
            · simp only [Units.val_div_eq_div_val, Units.val_mk0, b₀u, Units.val_mul,
                div_mul_cancel₀ _ x₀.2.b_ne_zero, ← pow_mul, ← pow_add]
              rw [show t.val + (m - t.val) = m by omega, x₀.2.pow_prime_pow_m] }
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_congr φ, Nat.card_prod,
        hH₁_card, hH₂_card]
    rw [hfib_union]
    constructor
    · let t₀ : Fin m := ⟨0, hm⟩
      have hsub : fiberT t₀ ⊆ Finset.univ.biUnion fiberT :=
        Finset.subset_biUnion_of_mem fiberT (Finset.mem_univ t₀)
      calc
        cosetSize = (fiberT t₀).card := (hfibT_card t₀).symm
        _ ≤ (Finset.univ.biUnion fiberT).card := Finset.card_le_card hsub
    · calc
        (Finset.univ.biUnion fiberT).card ≤ ∑ t : Fin m, (fiberT t).card := Finset.card_biUnion_le
        _ = m * cosetSize := by simp [hfibT_card]
  have hB0_card := card_validBZero F hcard hm k hk1
  have hP0_card : Fintype.card P0 = C0 * cosetSize := by
    rw [Fintype.card_congr hP0_eqv, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
      card_validAlpha F hcard hm k hk1, hB0_card]
    by_cases hl_even : Even l
    · simp only [hl_even, ↓reduceIte, C0, cosetSize, g₂, d, l]
      have hg_val : Nat.gcd (p ^ m - 1) (p ^ k + 1) = p ^ Nat.gcd k m + 1 := by
        rw [Nat.gcd_pow_sub_one_pow_add_one (Fact.out : Nat.Prime p).pos, Nat.gcd_comm m k]
        simp [show Even (m / Nat.gcd k m) from hl_even]
      rw [hg_val]
      ring
    · simp only [hl_even, ↓reduceIte, C0, cosetSize, g₂, d, l]
      have hp_ne2 : p ≠ 2 := fun hp2 ↦ hnot_even_odd ⟨hp2, Nat.not_even_iff_odd.mp hl_even⟩
      simp only [hp_ne2, ↓reduceIte]
      have hg_val : Nat.gcd (p ^ m - 1) (p ^ k + 1) = 2 := by
        rw [Nat.gcd_pow_sub_one_pow_add_one (Fact.out : Nat.Prime p).pos, Nat.gcd_comm m k]
        have hnot_even' : ¬ Even (m / Nat.gcd k m) := hl_even
        have hnot_even_p : ¬ Even p := by
          intro hev
          have h2 : p = 2 := (Nat.Prime.even_iff (Fact.out : Nat.Prime p)).mp hev
          exact hp_ne2 h2
        simp [hnot_even', hnot_even_p]
      rw [hg_val]
      ring
  have hbnd := card_bounds_of_fiber_bounds q Quotient.mk_surjective cosetSize (m * cosetSize) hfib
  rw [hP0_card, ← Nat.card_eq_fintype_card] at hbnd
  constructor
  · have h1 : C0 * cosetSize ≤ (m * nonIsotopicTaniguchiCount p m k F 0) * cosetSize := by
      calc
        C0 * cosetSize ≤ m * cosetSize * nonIsotopicTaniguchiCount p m k F 0 := hbnd.2
        _ = m * nonIsotopicTaniguchiCount p m k F 0 * cosetSize := by ring
    exact Nat.le_of_mul_le_mul_right h1 hcoset_pos
  · have h2 : nonIsotopicTaniguchiCount p m k F 0 * cosetSize ≤ C0 * cosetSize := by
      calc
        nonIsotopicTaniguchiCount p m k F 0 * cosetSize =
            cosetSize * nonIsotopicTaniguchiCount p m k F 0 := by ring
        _ ≤ C0 * cosetSize := hbnd.1
    exact Nat.le_of_mul_le_mul_right h2 hcoset_pos

end OrbitCounting

section SectionSix

/-- Section 6 lower bound on the total number `N_T(p, m)` of non-isotopic Taniguchi semifields of
order `p ^ (2 * m)`: for any `1 ≤ k` with `2 * k < m` and `(p, m) ≠ (2, 6)`,
`m * N_T(p, m) ≥ (p ^ gcd(k, m) - 2) * N(p, m)`. -/
theorem totalNonIsotopicTaniguchiCount_lower_bound {p m k : ℕ} [Fact (Nat.Prime p)] (F : Type*)
    [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m) (hk1 : 1 ≤ k) (hk2 : 2 * k < m)
    (hnot_exc : ¬ p.IsZsigmondyException m) :
    (p ^ Nat.gcd k m - 2) * (validBOne p k F).card ≤
      m * totalNonIsotopicTaniguchiCount p m F := by
  have hk_mem : k ∈ Finset.Icc 1 ((m - 1) / 2) := by
    rw [Finset.mem_Icc]; omega
  have hbnd := nonIsotopicTaniguchiCount_one_bounds F hcard hk1 hk2 hnot_exc
  have hsum_ge : nonIsotopicTaniguchiCount p m k F 1 ≤ totalNonIsotopicTaniguchiCount p m F := by
    calc
      nonIsotopicTaniguchiCount p m k F 1 ≤
          nonIsotopicTaniguchiCount p m k F 0 + nonIsotopicTaniguchiCount p m k F 1 :=
        Nat.le_add_left _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 ((m - 1) / 2),
          (nonIsotopicTaniguchiCount p m j F 0 + nonIsotopicTaniguchiCount p m j F 1) :=
        Finset.single_le_sum
          (f := fun j ↦ nonIsotopicTaniguchiCount p m j F 0 + nonIsotopicTaniguchiCount p m j F 1)
          (fun _ _ ↦ Nat.zero_le _) hk_mem
  exact le_trans hbnd.1 (Nat.mul_le_mul_left m hsum_ge)

/-- Section 6 explicit lower bound when `3 ∣ m` (`m = 3 * s`, `s ≥ 1`, `p` odd):
`3 * s * N_T(p, 3 * s) ≥ (p ^ s - 2) * ((p ^ (4 * s) - 1) / (2 * (p ^ s + 1)))`. -/
theorem totalNonIsotopicTaniguchiCount_div_three_bound {p s : ℕ} [Fact (Nat.Prime p)]
    (hp2 : p ≠ 2) (F : Type*) [Field F] [Fintype F] [CharP F p]
    [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ (3 * s)) (hs : 1 ≤ s) :
    (p ^ s - 2) * ((p ^ (4 * s) - 1) / (2 * (p ^ s + 1))) ≤
      (3 * s) * totalNonIsotopicTaniguchiCount p (3 * s) F := by
  classical
  have hnot_exc : ¬ p.IsZsigmondyException (3 * s) := by
    rintro (⟨h3s, _⟩ | ⟨_, hp_eq⟩)
    · omega
    · exact hp2 hp_eq
  have hlow := totalNonIsotopicTaniguchiCount_lower_bound (p := p) (m := 3 * s) (k := s)
    F hcard hs (by omega) hnot_exc
  have hgcd : Nat.gcd s (3 * s) = s := Nat.gcd_eq_left ⟨3, by ring⟩
  have hdiv : (3 * s) / s = 3 := Nat.mul_div_cancel _ (by omega)
  have hb1 := card_validBOne (p := p) (m := 3 * s) F hcard (by omega) s hs
  dsimp only at hb1
  rw [hgcd, hdiv] at hb1
  have hnot_even : ¬ Even 3 := by decide
  simp only [hnot_even, hp2, ↓reduceIte] at hb1
  rw [hgcd, hb1, show 3 * s + s = 4 * s by ring] at hlow
  exact hlow

/-- Setoid of Albert isotopy over `ZMod p` on all admissible Taniguchi parameters `(k, α, a, b)`
over `F` (including all `1 ≤ k ≤ m - 1` with `2 * k ≠ m` and arbitrary `a : F`). -/
def totalTaniguchiSetoid (p m : ℕ) [Fact (Nat.Prime p)] (F : Type*) [Field F] [Fintype F]
    [CharP F p] [Algebra (ZMod p) F] :
    Setoid {kab : ℕ × F × F × F // IsTaniguchiParam p m kab.1 F kab.2.1 kab.2.2.1 kab.2.2.2} where
  r x y := NonAssocRing.AreIsotopic (ZMod p)
    (TaniguchiMul F p x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2)
    (TaniguchiMul F p y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2)
  iseqv :=
    { refl := fun _ ↦ NonAssocRing.AreIsotopic.refl _ _
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

/-- Exact total-count summation identity in `Theorem thm_count`: when `(p, m) ≠ (2, 6)`, the total
number of Albert isotopy classes of Taniguchi pre-semifields over `F` (`k ≠ m / 2`) equals
`totalNonIsotopicTaniguchiCount p m F`, the sum of `N_T(p, k, m, 0) + N_T(p, k, m, 1)` over
`1 ≤ k ≤ (m - 1) / 2`. -/
theorem card_quotient_totalTaniguchiSetoid {p m : ℕ} [Fact (Nat.Prime p)] (F : Type*)
    [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    (hnot_exc : ¬ p.IsZsigmondyException m) :
    Nat.card (Quotient (totalTaniguchiSetoid p m F)) = totalNonIsotopicTaniguchiCount p m F := by
  classical
  let Q0 := fun k : ℕ ↦ Quotient (taniguchiIsotopySetoid p m k F 0)
  let Q1 := fun k : ℕ ↦ Quotient (taniguchiIsotopySetoid p m k F 1)
  let f : (Σ k : ↥(Finset.Icc 1 ((m - 1) / 2)), Q0 k.1 ⊕ Q1 k.1) →
      Quotient (totalTaniguchiSetoid p m F) :=
    fun ⟨k, s⟩ ↦ match s with
      | Sum.inl q => Quotient.liftOn q
          (fun x ↦ Quotient.mk (totalTaniguchiSetoid p m F) ⟨(k.1, x.1.1, 0, x.1.2), x.2⟩)
          (fun _ _ h ↦ Quotient.sound h)
      | Sum.inr q => Quotient.liftOn q
          (fun x ↦ Quotient.mk (totalTaniguchiSetoid p m F) ⟨(k.1, x.1.1, 1, x.1.2), x.2⟩)
          (fun _ _ h ↦ Quotient.sound h)
  have hlt_half : ∀ k : ↥(Finset.Icc 1 ((m - 1) / 2)), 1 ≤ k.1 ∧ 2 * k.1 < m := by
    intro k
    have hk := Finset.mem_Icc.mp k.2
    omega
  have hinj : Function.Injective f := by
    rintro ⟨k₁, s₁⟩ ⟨k₂, s₂⟩ hfeq
    obtain ⟨hk₁_ge, hk₁_lt⟩ := hlt_half k₁
    obtain ⟨hk₂_ge, hk₂_lt⟩ := hlt_half k₂
    by_cases hk_eq : k₁.1 = k₂.1
    · have hk_sub : k₁ = k₂ := Subtype.ext hk_eq
      subst hk_sub
      rcases s₁ with q₁ | q₁ <;> rcases s₂ with q₂ | q₂
      · obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
        have hiso : NonAssocRing.AreIsotopic (ZMod p)
            (TaniguchiMul F p k₁.1 x₁.1.1 0 x₁.1.2)
            (TaniguchiMul F p k₁.1 x₂.1.1 0 x₂.1.2) := Quotient.exact hfeq
        exact congrArg (fun q : Q0 k₁.1 ↦
            (⟨k₁, Sum.inl q⟩ : Σ k : ↥(Finset.Icc 1 ((m - 1) / 2)), Q0 k.1 ⊕ Q1 k.1))
          (Quotient.sound (s := taniguchiIsotopySetoid p m k₁.1 F 0) hiso)
      · obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
        have hiso : NonAssocRing.AreIsotopic (ZMod p)
            (TaniguchiMul F p k₁.1 x₁.1.1 0 x₁.1.2)
            (TaniguchiMul F p k₁.1 x₂.1.1 1 x₂.1.2) := Quotient.exact hfeq
        rcases (taniguchi_isotopy_classification_lt x₁.2 x₂.2 hk₁_lt hk₁_lt.le
            (Or.inl rfl) (Or.inr rfl) hnot_exc).mp hiso with ⟨_, _, hcase⟩
        rcases hcase with ⟨_, h01, _⟩ | ⟨h01, _⟩
        · exact absurd h01 one_ne_zero
        · exact absurd h01 zero_ne_one
      · obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
        have hiso : NonAssocRing.AreIsotopic (ZMod p)
            (TaniguchiMul F p k₁.1 x₁.1.1 1 x₁.1.2)
            (TaniguchiMul F p k₁.1 x₂.1.1 0 x₂.1.2) := Quotient.exact hfeq
        rcases (taniguchi_isotopy_classification_lt x₁.2 x₂.2 hk₁_lt hk₁_lt.le
            (Or.inr rfl) (Or.inl rfl) hnot_exc).mp hiso with ⟨_, _, hcase⟩
        rcases hcase with ⟨h10, _⟩ | ⟨_, h10, _⟩
        · exact absurd h10 one_ne_zero
        · exact absurd h10 zero_ne_one
      · obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
        have hiso : NonAssocRing.AreIsotopic (ZMod p)
            (TaniguchiMul F p k₁.1 x₁.1.1 1 x₁.1.2)
            (TaniguchiMul F p k₁.1 x₂.1.1 1 x₂.1.2) := Quotient.exact hfeq
        exact congrArg (fun q : Q1 k₁.1 ↦
            (⟨k₁, Sum.inr q⟩ : Σ k : ↥(Finset.Icc 1 ((m - 1) / 2)), Q0 k.1 ⊕ Q1 k.1))
          (Quotient.sound (s := taniguchiIsotopySetoid p m k₁.1 F 1) hiso)
    · exfalso
      rcases s₁ with q₁ | q₁ <;> rcases s₂ with q₂ | q₂
      · obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
        exact taniguchi_not_areIsotopic_of_k_ne x₁.2 x₂.2 (by omega) hk_eq (by omega) hnot_exc
          (Quotient.exact hfeq)
      · obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
        exact taniguchi_not_areIsotopic_of_k_ne x₁.2 x₂.2 (by omega) hk_eq (by omega) hnot_exc
          (Quotient.exact hfeq)
      · obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
        exact taniguchi_not_areIsotopic_of_k_ne x₁.2 x₂.2 (by omega) hk_eq (by omega) hnot_exc
          (Quotient.exact hfeq)
      · obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
        exact taniguchi_not_areIsotopic_of_k_ne x₁.2 x₂.2 (by omega) hk_eq (by omega) hnot_exc
          (Quotient.exact hfeq)
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨⟨⟨k, α, a, b⟩, hp⟩, rfl⟩ := Quotient.exists_rep y
    have hnorm : ∀ {j : ℕ} {α₀ a₀ b₀ : F} (hj : j ∈ Finset.Icc 1 ((m - 1) / 2))
        (hq : IsTaniguchiParam p m j F α₀ a₀ b₀),
        ∃ z : Q0 j ⊕ Q1 j, f ⟨⟨j, hj⟩, z⟩ =
          Quotient.mk (totalTaniguchiSetoid p m F) ⟨(j, α₀, a₀, b₀), hq⟩ := by
      intro j α₀ a₀ b₀ hj hq
      by_cases ha0 : a₀ = 0
      · subst ha0
        refine ⟨Sum.inl (Quotient.mk _ ⟨(α₀, b₀), hq⟩), Quotient.sound ?_⟩
        exact NonAssocRing.AreIsotopic.refl _ _
      · let b₁ := b₀ / (a₀ ^ (p ^ (m - j))) ^ (p ^ j + 1)
        refine ⟨Sum.inr (Quotient.mk _ ⟨(α₀, b₁), isTaniguchiParam_one_of_ne_zero hq ha0⟩),
          Quotient.sound ?_⟩
        exact (taniguchi_areIsotopic_one_of_ne_zero hq ha0).symm
    have hk1 := hp.one_le_k
    have hkm := hp.k_le_sub_one
    have hk2 := hp.two_mul_k_ne
    by_cases hk_lt : 2 * k < m
    · have hk_mem : k ∈ Finset.Icc 1 ((m - 1) / 2) := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
      obtain ⟨z, hz⟩ := hnorm hk_mem hp
      exact ⟨⟨⟨k, hk_mem⟩, z⟩, hz⟩
    · have hmk_mem : m - k ∈ Finset.Icc 1 ((m - 1) / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      obtain ⟨α₁, a₁, b₁, hp₁, hiso₁⟩ := taniguchi_exists_normalized_dual hp
      obtain ⟨z, hz⟩ := hnorm hmk_mem hp₁
      refine ⟨⟨⟨m - k, hmk_mem⟩, z⟩, hz.trans (Quotient.sound hiso₁.symm)⟩
  have hfin0 : ∀ k : ℕ, Finite (Q0 k) := fun _ ↦ inferInstance
  have hfin1 : ∀ k : ℕ, Finite (Q1 k) := fun _ ↦ inferInstance
  have hcard_eq := Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  rw [← hcard_eq, Nat.card_sigma]
  have hsum_eq : (∑ k : ↥(Finset.Icc 1 ((m - 1) / 2)), Nat.card (Q0 k.1 ⊕ Q1 k.1)) =
      ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        (nonIsotopicTaniguchiCount p m k F 0 + nonIsotopicTaniguchiCount p m k F 1) := by
    have h1 : ∀ k : ↥(Finset.Icc 1 ((m - 1) / 2)), Nat.card (Q0 k.1 ⊕ Q1 k.1) =
        nonIsotopicTaniguchiCount p m k.1 F 0 + nonIsotopicTaniguchiCount p m k.1 F 1 := fun k ↦ by
      rw [Nat.card_sum]; rfl
    simp_rw [h1]
    exact Finset.sum_coe_sort (Finset.Icc 1 ((m - 1) / 2))
      (fun k ↦ nonIsotopicTaniguchiCount p m k F 0 + nonIsotopicTaniguchiCount p m k F 1)
  exact hsum_eq

end SectionSix

end Papers.arxiv_2207_13497
