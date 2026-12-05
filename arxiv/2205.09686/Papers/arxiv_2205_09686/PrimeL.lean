module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Kassie Archer', 'Christina Gravies'], "A
   new statistic on Dyck paths for counting 3-dimensional Catalan words", arXiv:2205.09686 (v1),
   https://arxiv.org/abs/2205.09686, DOI:
   https://doi.org/https://doi.org/10.1016/j.disc.2022.113247. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2205_09686.DyckStats
public import Papers.arxiv_2205_09686.MotzkinBallot
public import Papers.arxiv_2205_09686.MotzkinWords
public import Papers.arxiv_2205_09686.SingleStarEnum
public import Papers.arxiv_2205_09686.SingleStarHit1
public import Papers.arxiv_2205_09686.SingleStarHit2
public import Papers.arxiv_2205_09686.StarBijection

import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Dyck Paths with $L(D) = p$ for Prime $p$

Formalizes Section 4 of Archer–Graves: prime-value factorization of the product
$L(D) = \prod_{i=1}^{n-1} \binom{r_i(D) + s_i(D)}{r_i(D)}$, enumeration and generating function for
$|\mathcal{D}_n^2|$, explicit verification of the six semilength-6 paths with $L(D) = 2$, and
enumeration and generating function for $|\mathcal{D}_n^p|$ for every odd prime $p \ge 3$.

## Main declarations

- `choose_eq_prime_iff`, `lStat_eq_prime_iff`: characterization of $\binom{r+s}{r} = p$ and
  $L(D) = p$ for prime $p$.
- `dyckWithLTwoEquiv`, `theoremL2`, `card_dyckWithL_zero_two`, `card_dyckWithL_one_two`,
  `card_dyckWithL_two_two`, `card_dyckWithL_three_two`, `theoremL2_series`,
  `dyckWithLTwoEquivMotzkin`: enumeration, generating series, and direct bijection for $L(D) = 2$.
- `figure_L2`: verification of all six Dyck paths of semilength $6$ with $L(D) = 2$.
- `dyckWithLOddPrimeEquiv`, `theoremLp`, `theoremLp_of_add_two_le`, `theoremLp_lt`,
  `theoremLp_series`: enumeration and generating series for odd primes $p \ge 3$.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:567–639` (`Theorem \ref{TheoremL2}`, `Figure \ref{L2Figure}`): `dyckWithLTwoEquiv`,
  `theoremL2`, `card_dyckWithL_two_two`, `card_dyckWithL_three_two`, `theoremL2_series`,
  `dyckWithLTwoEquivMotzkin`, `figure_L2`.
- `main.tex:643–649` (`Theorem \ref{TheoremLp}`): `dyckWithLOddPrimeEquiv`, `theoremLp`,
  `theoremLp_of_add_two_le`, `theoremLp_series`.

## Formalization Notes

None.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_09686

/-! ### Prime factorization of $L(D) = p$ -/

private lemma add_lt_choose_of_two_le :
    ∀ a b : ℕ, (a + 2) + (b + 2) < ((a + 2) + (b + 2)).choose (a + 2)
  | 0, 0 => by decide
  | 0, b + 1 => by
    have ih := add_lt_choose_of_two_le 0 b
    have hstep : (2 + (b + 3)).choose 2 = (1 + (b + 3)).choose 1 + (1 + (b + 3)).choose 2 := by
      simpa [show 2 + (b + 3) = (1 + (b + 3)) + 1 by omega] using
        Nat.choose_succ_succ (1 + (b + 3)) 1
    have h1 : (1 + (b + 3)).choose 1 = b + 4 := by simp [Nat.choose_one_right]; omega
    have h2 : (1 + (b + 3)).choose 2 = (2 + (b + 2)).choose 2 := by congr 1; omega
    simp only [zero_add] at ih ⊢
    rw [hstep, h1, h2]; omega
  | a + 1, b => by
    have ih := add_lt_choose_of_two_le a b
    have hstep : ((a + 3) + (b + 2)).choose (a + 3) =
        ((a + 2) + (b + 2)).choose (a + 2) + ((a + 2) + (b + 2)).choose (a + 3) := by
      simpa [show (a + 3) + (b + 2) = ((a + 2) + (b + 2)) + 1 by omega] using
        Nat.choose_succ_succ ((a + 2) + (b + 2)) (a + 2)
    have hpos : 1 ≤ ((a + 2) + (b + 2)).choose (a + 3) := Nat.choose_pos (by omega)
    rw [hstep]; omega

/-- For positive integers $r, s \ge 1$ and prime $p$, $\binom{r+s}{r} = p$ holds if and only if
$(r, s) = (1, p - 1)$ or $(r, s) = (p - 1, 1)$. -/
theorem choose_eq_prime_iff {r s p : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hp : Nat.Prime p) :
    (r + s).choose r = p ↔ (r = 1 ∧ s = p - 1) ∨ (r = p - 1 ∧ s = 1) := by
  have hp2 := hp.two_le
  constructor
  · intro heq
    by_cases hr1 : r = 1
    · subst hr1; simp only [Nat.choose_one_right] at heq; left; omega
    · by_cases hs1 : s = 1
      · subst hs1
        rw [Nat.choose_symm_add, Nat.choose_one_right] at heq; right; omega
      · obtain ⟨a, rfl⟩ : ∃ a, r = a + 2 := ⟨r - 2, by omega⟩
        obtain ⟨b, rfl⟩ : ∃ b, s = b + 2 := ⟨s - 2, by omega⟩
        have hlt := add_lt_choose_of_two_le a b
        have hdvd : p ∣ ((a + 2) + (b + 2)).factorial := by
          refine ⟨(a + 2).factorial * (b + 2).factorial, ?_⟩
          rw [← heq, ← mul_assoc]
          have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (a + 2) (b + 2))
          simpa [Nat.add_sub_cancel_left] using h.symm
        have hle := hp.dvd_factorial.mp hdvd
        omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [Nat.choose_one_right]; omega
    · rw [Nat.choose_symm_add, Nat.choose_one_right]; omega

private lemma list_prod_eq_prime_of_two_le {p : ℕ} (hp : Nat.Prime p) :
    ∀ {l : List ℕ}, (∀ x ∈ l, 2 ≤ x) → l.prod = p → l = [p]
  | [], _, h => absurd h.symm hp.ne_one
  | [a], _, h => by simp at h; simp [h]
  | a :: b :: rest, hge, h => by
    have ha : 2 ≤ a := hge a (by simp)
    have hb : 2 ≤ b := hge b (by simp)
    have hrest : 1 ≤ rest.prod :=
      List.one_le_prod_of_one_le fun x hx ↦ le_trans (by decide : 1 ≤ 2) (hge x (by simp [hx]))
    simp only [List.prod_cons] at h
    have hdvd : a ∣ p := ⟨b * rest.prod, h.symm⟩
    rcases (Nat.dvd_prime hp).mp hdvd with rfl | rfl
    · omega
    · have hb1 : 2 ≤ b * rest.prod := by
        calc 2 = 2 * 1 := rfl
          _ ≤ b * rest.prod := Nat.mul_le_mul hb hrest
      have hp_pos := hp.pos
      nlinarith

private lemma two_le_choose_of_pos {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    2 ≤ (r + s).choose r := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by omega, Nat.choose_succ_succ, Nat.succ_eq_add_one]
  have h1 := Nat.choose_pos (by omega : a ≤ a + b + 1)
  have h2 := Nat.choose_pos (by omega : a + 1 ≤ a + b + 1)
  omega

/-- For prime $p$, a Dyck path $D \in \mathcal{D}_n$ satisfies $L(D) = p$ if and only if
$D \in \mathcal{D}_n^{1, p-1}$ or $D \in \mathcal{D}_n^{p-1, 1}$. -/
theorem lStat_eq_prime_iff {n p : ℕ} (hp : Nat.Prime p) (D : DyckPathN n) :
    lStat D.1 = p ↔ IsDyckSingleStar n 1 (p - 1) D ∨ IsDyckSingleStar n (p - 1) 1 D := by
  have hp2 := hp.two_le
  by_cases hn : 1 ≤ n
  · constructor
    · intro hl
      rw [lStat_eq_prod_star_positions hn D] at hl
      set si := starIndices (starMotzkinOfDyck hn D).1
      have hge2 : ∀ x ∈ si.map (fun j ↦
          (rStep D.1 (j + 1) + sStep D.1 (j + 1)).choose (rStep D.1 (j + 1))), 2 ≤ x := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hj_mem := (mem_starIndices_iff _ j).mp hj
        have hj_lt : j < n - 1 := by
          rw [← (starMotzkinOfDyck hn D).2.1]
          exact (List.getElem?_eq_some_iff.mp hj_mem).1
        rw [starMotzkinOfDyck_getElem? hn D j hj_lt] at hj_mem
        have hrs : 0 < rStep D.1 (j + 1) ∧ 0 < sStep D.1 (j + 1) := by
          by_cases hr : 0 < rStep D.1 (j + 1) <;> by_cases hs : 0 < sStep D.1 (j + 1) <;>
            simp [hr, hs] at hj_mem ⊢
        exact two_le_choose_of_pos hrs.1 hrs.2
      have hmap_eq := list_prod_eq_prime_of_two_le hp hge2 hl
      have hlen1 : si.length = 1 := by
        have := congrArg List.length hmap_eq; simpa using this
      obtain ⟨j, hsi_eq⟩ := List.length_eq_one_iff.mp hlen1
      have hcnt1 : (starMotzkinOfDyck hn D).1.count .star = 1 := by
        rw [← starIndices_length]; exact hlen1
      rw [hsi_eq, List.map_singleton, List.cons.injEq] at hmap_eq
      have hj_mem : (starMotzkinOfDyck hn D).1[j]? = some .star :=
        (mem_starIndices_iff _ j).mp (by simp [si, hsi_eq])
      have hj_lt : j < n - 1 := by
        rw [← (starMotzkinOfDyck hn D).2.1]
        exact (List.getElem?_eq_some_iff.mp hj_mem).1
      rw [starMotzkinOfDyck_getElem? hn D j hj_lt] at hj_mem
      have hrs : 1 ≤ rStep D.1 (j + 1) ∧ 1 ≤ sStep D.1 (j + 1) := by
        by_cases hr : 0 < rStep D.1 (j + 1) <;> by_cases hs : 0 < sStep D.1 (j + 1) <;>
          simp [hr, hs] at hj_mem ⊢; omega
      rcases (choose_eq_prime_iff hrs.1 hrs.2 hp).mp hmap_eq.1 with ⟨hr_v, hs_v⟩ | ⟨hr_v, hs_v⟩
      · left; rw [isDyckSingleStar_iff]
        exact ⟨hn, hcnt1, j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hrs.1, hrs.2, hr_v, hs_v⟩
      · right; rw [isDyckSingleStar_iff]
        exact ⟨hn, hcnt1, j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hrs.1, hrs.2, hr_v, hs_v⟩
    · rintro (h | h)
      · have := h.lStat_eq; rw [this, ← Nat.choose_symm_add, Nat.choose_one_right]; omega
      · have := h.lStat_eq; rw [this, Nat.choose_one_right]; omega
  · have hn0 : n = 0 := by omega
    subst hn0
    refine ⟨fun hl ↦ ?_, fun h ↦ ?_⟩
    · rw [lStat_def, D.2] at hl; simp at hl; omega
    · rcases h with h | h <;> exact absurd h.one_le_n (by decide)

private lemma isDyckSingleStar_unique_rs {n r₁ s₁ r₂ s₂ : ℕ} {D : DyckPathN n}
    (h₁ : IsDyckSingleStar n r₁ s₁ D) (h₂ : IsDyckSingleStar n r₂ s₂ D) :
    r₁ = r₂ ∧ s₁ = s₂ := by
  obtain ⟨hn, hcnt, k₁, hk₁, hr₁, hs₁, rfl, rfl⟩ := (isDyckSingleStar_iff n r₁ s₁ D).mp h₁
  obtain ⟨_, _, k₂, hk₂, hr₂, hs₂, rfl, rfl⟩ := (isDyckSingleStar_iff n r₂ s₂ D).mp h₂
  rw [Finset.mem_Icc] at hk₁ hk₂
  have hmem₁ : k₁ - 1 ∈ starIndices (starMotzkinOfDyck hn D).1 := by
    rw [mem_starIndices_iff, starMotzkinOfDyck_getElem? hn D (k₁ - 1) (by omega),
      show k₁ - 1 + 1 = k₁ by omega]
    simp [hr₁, hs₁]
  have hmem₂ : k₂ - 1 ∈ starIndices (starMotzkinOfDyck hn D).1 := by
    rw [mem_starIndices_iff, starMotzkinOfDyck_getElem? hn D (k₂ - 1) (by omega),
      show k₂ - 1 + 1 = k₂ by omega]
    simp [hr₂, hs₂]
  obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp (by rw [starIndices_length, hcnt])
  rw [hj, List.mem_singleton] at hmem₁ hmem₂
  have hk_eq : k₁ = k₂ := by omega
  subst hk_eq; exact ⟨rfl, rfl⟩

/-! ### Dyck Paths with $L(D) = 2$ -/

/-- Equivalence $\mathcal{D}_n^2 \simeq \mathcal{D}_n^{1,1}$. -/
def dyckWithLTwoEquiv (n : ℕ) : dyckWithL n 2 ≃ dyckSingleStar n 1 1 where
  toFun D := ⟨D.1, by
    have h := (lStat_eq_prime_iff Nat.prime_two D.1).mp D.2
    simpa using h⟩
  invFun D := ⟨D.1, (lStat_eq_prime_iff Nat.prime_two D.1).mpr (Or.inl D.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private def sigmaOneOneEquiv (n : ℕ) (hn : 4 ≤ n) :
    (Σ i : { i : ℕ // i ≤ n - 2 - 1 - 1 },
      Fin (i.1 + 1) × MotzkinListWord i.1 × MotzkinBallotPath (n - 4 - i.1) (1 + 1 - 1)) ≃
    Fin (n - 3) × MotzkinListWord (n - 4) where
  toFun
    | ⟨⟨i, hi⟩, j, M, P⟩ =>
      have hi_eq : i = n - 4 := by
        have h0 : n - 4 - i = 0 := ballot_one_len_zero P
        omega
      (Fin.cast (by dsimp only; omega) j, hi_eq ▸ M)
  invFun
    | (j, M) =>
      let P0 : MotzkinBallotPath (n - 4 - (n - 4)) (1 + 1 - 1) :=
        ofBallotList [] (by simp) isMotzkinStepList_nil
          ((isMotzkinBallotList_iff _ 1 []).mpr ⟨le_rfl, Or.inl ⟨by omega, by simp⟩⟩)
      ⟨⟨n - 4, by omega⟩, Fin.cast (by dsimp only; omega) j, M, P0⟩
  left_inv
    | ⟨⟨i, hi⟩, j, M, P⟩ => by
      have hi_eq : i = n - 4 := by
        have h0 : n - 4 - i = 0 := ballot_one_len_zero P
        omega
      subst hi_eq
      refine Sigma.ext (Subtype.ext rfl) (heq_of_eq (Prod.ext (Fin.ext (by simp))
        (Prod.ext rfl ?_)))
      have hcard1 : Fintype.card (MotzkinBallotPath (n - 4 - (n - 4)) 1) = 1 := by
        rw [← motzkinBallot_def, show n - 4 - (n - 4) = 0 by omega, motzkinBallot_one]; simp
      exact @Subsingleton.elim _ (Fintype.card_le_one_iff_subsingleton.mp hcard1.le) _ _
  right_inv
    | (j, M) => Prod.ext (Fin.ext (by simp)) rfl

/-- Direct bijection $\mathcal{D}_n^2 \simeq \mathrm{Fin}(n - 3) \times \mathcal{M}_{n - 4}$ for
$n \ge 4$. -/
def dyckWithLTwoEquivMotzkin (n : ℕ) (hn : 4 ≤ n) :
    dyckWithL n 2 ≃ Fin (n - 3) × MotzkinListWord (n - 4) := by
  have heq1 : dyckSingleStar n 1 1 ≃ { D : dyckSingleStar n 1 1 // returnsCount D.1 = 1 } :=
    { toFun := fun D ↦
        have hn1 := D.2.one_le_n
        have hss := (isDyckSingleStar_iff n 1 1 D.1).mp D.2
        have hnot2 : returnsCount D.1 ≠ 2 := fun h2 ↦ by
          have P := rSHit2Equiv n 1 1 le_rfl le_rfl (by omega) ⟨D, h2⟩
          have := ballot_one_len_zero P; omega
        ⟨D, (returnsCount_eq_one_or_two_of_starCount_one hn1 D.1 hss.2.1).resolve_right hnot2⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  exact (dyckWithLTwoEquiv n).trans
    (heq1.trans ((rSHit1Equiv n 1 1 le_rfl le_rfl hn).trans (sigmaOneOneEquiv n hn)))

/-- For $n \ge 4$, the number of Dyck paths of semilength $n$ with $L(D) = 2$ equals
$(n - 3) M_{n - 4}$. -/
theorem theoremL2 {n : ℕ} (hn : 4 ≤ n) :
    Fintype.card (dyckWithL n 2) = (n - 3) * Nat.motzkin (n - 4) := by
  rw [Fintype.card_congr (dyckWithLTwoEquivMotzkin n hn), Fintype.card_prod, Fintype.card_fin,
    card_motzkinListWord]

/-- Boundary case $|\mathcal{D}_0^2| = 0$. -/
theorem card_dyckWithL_zero_two : Fintype.card (dyckWithL 0 2) = 0 := by
  rw [Fintype.card_congr (dyckWithLTwoEquiv 0)]; exact oneterm_lt (by omega)

/-- Boundary case $|\mathcal{D}_1^2| = 0$. -/
theorem card_dyckWithL_one_two : Fintype.card (dyckWithL 1 2) = 0 := by
  rw [Fintype.card_congr (dyckWithLTwoEquiv 1)]; exact oneterm_lt (by omega)

/-- Boundary case $|\mathcal{D}_2^2| = 1$. -/
theorem card_dyckWithL_two_two : Fintype.card (dyckWithL 2 2) = 1 := by
  rw [Fintype.card_congr (dyckWithLTwoEquiv 2), oneterm le_rfl le_rfl (by omega)]
  simp [motzkinBallot_one]

/-- Boundary case $|\mathcal{D}_3^2| = 0$. -/
theorem card_dyckWithL_three_two : Fintype.card (dyckWithL 3 2) = 0 := by
  rw [Fintype.card_congr (dyckWithLTwoEquiv 3), oneterm le_rfl le_rfl (by omega)]
  simp [motzkinBallot_one]

/-- Formal power series generating function for $|\mathcal{D}_n^2|$:
$\sum_{n=0}^{\infty} |\mathcal{D}_n^2| X^n = X^2 + X^4 (X M(X))'$. -/
theorem theoremL2_series {R : Type*} [CommRing R] :
    PowerSeries.mk (fun n ↦ (Fintype.card (dyckWithL n 2) : R)) =
      PowerSeries.X ^ 2 + PowerSeries.X ^ 4 *
        PowerSeries.derivative (R := R) (PowerSeries.X * PowerSeries.motzkinSeries R) := by
  have heq : PowerSeries.mk (fun n ↦ (Fintype.card (dyckWithL n 2) : R)) =
      PowerSeries.mk (fun n ↦ (Fintype.card (dyckSingleStar n 1 1) : R)) := by
    ext n; simp [Fintype.card_congr (dyckWithLTwoEquiv n)]
  rw [heq, oneterm_series (R := R) (r := 1) (s := 1) le_rfl le_rfl,
    show 1 + 1 - 2 = 0 from rfl, pow_zero, mul_one]
  ring

/-- Verification of all six Dyck paths of semilength $6$ having $L(D) = 2$ and their modified
Motzkin words $u*hhd, uh*hd, uhh*d, u*udd, uu*dd, uud*d$. -/
theorem figure_L2 :
    Fintype.card (dyckWithL 6 2) = 6 ∧
    ∃ L : List (dyckWithL 6 2),
      L.Nodup ∧ L.length = 6 ∧ L.toFinset = Finset.univ ∧
      L.map (fun D ↦ (starMotzkinOfDyck (by decide) D.1).1) =
        [[.up, .star, .level, .level, .down],
         [.up, .level, .star, .level, .down],
         [.up, .level, .level, .star, .down],
         [.up, .star, .up, .down, .down],
         [.up, .up, .star, .down, .down],
         [.up, .up, .down, .star, .down]] := by
  have hcard : Fintype.card (dyckWithL 6 2) = 6 := by
    rw [theoremL2 (by decide)]; simp [Nat.motzkin_two]
  refine ⟨hcard, ?_⟩
  let mhh : MotzkinListWord 2 := ⟨[.level, .level], rfl, by decide⟩
  let mud : MotzkinListWord 2 := ⟨[.up, .down], rfl, by decide⟩
  let pairs : List (Fin 3 × MotzkinListWord 2) :=
    [(0, mhh), (1, mhh), (2, mhh), (0, mud), (1, mud), (2, mud)]
  let e := (dyckWithLTwoEquivMotzkin 6 (by decide)).symm
  let L := pairs.map e
  have hnodup_p : pairs.Nodup := by decide
  have hnodup : L.Nodup := hnodup_p.map e.injective
  have hlen : L.length = 6 := by simp [L, pairs]
  have huniv : L.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ ((List.toFinset_card_of_nodup hnodup).trans (hlen.trans hcard.symm))
  refine ⟨L, hnodup, hlen, huniv, ?_⟩
  have heval : ∀ p : Fin 3 × MotzkinListWord 2,
      (starMotzkinOfDyck (by decide) (e p).1).1 =
        (buildRSHit1Sides p.1.1 p.2.1 [] []).1.map motzkinStepToStar ++ [.star] ++
          (buildRSHit1Sides p.1.1 p.2.1 [] []).2.map motzkinStepToStar := fun ⟨j, M⟩ ↦ by
    simp only [e, dyckWithLTwoEquivMotzkin, Equiv.symm_trans_apply, dyckWithLTwoEquiv,
      sigmaOneOneEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
    rw [rSHit1Equiv_symm_starList le_rfl le_rfl (by decide)]
    have h0a : ∀ {m : ℕ} (Q : MotzkinBallotPath m 1), List.ofFn Q.1.step = [] := fun Q ↦ by
      obtain rfl := ballot_one_len_zero Q; simp
    simp only [Fin.val_cast, h0a]
  simp only [L, pairs, List.map_cons, List.map_nil, heval]
  simp [mhh, mud, buildRSHit1Sides_def, nthIndex_cons, nthIndex_nil, reverseMotzkinList_def]

/-! ### Dyck Paths with $L(D) = p$ for Odd Primes $p \ge 3$ -/

/-- Decomposition $\mathcal{D}_n^p \simeq \mathcal{D}_n^{1, p-1} \oplus \mathcal{D}_n^{p-1, 1}$
for any odd prime $p \ge 3$. -/
def dyckWithLOddPrimeEquiv (n p : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    dyckWithL n p ≃ dyckSingleStar n 1 (p - 1) ⊕ dyckSingleStar n (p - 1) 1 where
  toFun D :=
    if h1 : IsDyckSingleStar n 1 (p - 1) D.1 then Sum.inl ⟨D.1, h1⟩
    else Sum.inr ⟨D.1, ((lStat_eq_prime_iff hp D.1).mp D.2).resolve_left h1⟩
  invFun
    | Sum.inl D => ⟨D.1, (lStat_eq_prime_iff hp D.1).mpr (Or.inl D.2)⟩
    | Sum.inr D => ⟨D.1, (lStat_eq_prime_iff hp D.1).mpr (Or.inr D.2)⟩
  left_inv D := by dsimp only; split_ifs <;> rfl
  right_inv
    | Sum.inl ⟨D, h1⟩ => by dsimp only; simp [h1]
    | Sum.inr ⟨D, h2⟩ => by
      dsimp only
      have hnot1 : ¬ IsDyckSingleStar n 1 (p - 1) D := fun h1 ↦ by
        have heq := (isDyckSingleStar_unique_rs h1 h2).1; omega
      simp [hnot1]

/-- For an odd prime $p \ge 3$ and $n \ge p$,
$|\mathcal{D}_n^p| = 2 \left(T_{n-2, p-1} + \sum_{i < n-1-p} (i+1) M_i T_{n-4-i, p-1}\right)$. -/
theorem theoremLp {n p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hn : p ≤ n) :
    Fintype.card (dyckWithL n p) =
      2 * (motzkinBallot (n - 2) (p - 1) +
        ∑ i ∈ Finset.range (n - 1 - p),
          (i + 1) * Nat.motzkin i * motzkinBallot (n - 4 - i) (p - 1)) := by
  rw [Fintype.card_congr (dyckWithLOddPrimeEquiv n p hp hp3), Fintype.card_sum,
    ← card_dyckSingleStar_eq_of_add_eq n le_rfl (by omega : 1 ≤ p - 1) (by omega) le_rfl
      (by omega),
    ← two_mul, oneterm le_rfl (by omega) (by omega)]
  have h1 : 1 + (p - 1) - 1 = p - 1 := by omega
  have h2 : n - 1 - 1 - (p - 1) = n - 1 - p := by omega
  rw [h1, h2]

/-- Closed-interval form of `theoremLp` when $n \ge p + 2$. -/
theorem theoremLp_of_add_two_le {n p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hn : p + 2 ≤ n) :
    Fintype.card (dyckWithL n p) =
      2 * (motzkinBallot (n - 2) (p - 1) +
        ∑ i ∈ Finset.Icc 0 (n - 2 - p),
          (i + 1) * Nat.motzkin i * motzkinBallot (n - 4 - i) (p - 1)) := by
  rw [theoremLp hp hp3 (by omega)]
  have hset : Finset.range (n - 1 - p) = Finset.Icc 0 (n - 2 - p) := by
    ext i; simp only [Finset.mem_range, Finset.mem_Icc, Nat.zero_le, true_and]; omega
  rw [hset]

/-- When $n < p$ for prime $p$, $\mathcal{D}_n^p$ is empty. -/
theorem theoremLp_lt {n p : ℕ} (hp : Nat.Prime p) (hn : n < p) :
    Fintype.card (dyckWithL n p) = 0 := by
  rcases eq_or_lt_of_le hp.two_le with rfl | hpgt
  · rcases n with _ | _ | n
    · exact card_dyckWithL_zero_two
    · exact card_dyckWithL_one_two
    · omega
  · rw [Fintype.card_congr (dyckWithLOddPrimeEquiv n p hp hpgt), Fintype.card_sum,
      oneterm_lt (by omega), oneterm_lt (by omega)]

/-- Formal power series generating function for $|\mathcal{D}_n^p|$ for any odd prime $p \ge 3$:
$\sum_{n=0}^{\infty} |\mathcal{D}_n^p| X^n =
2 X^p (1 + X M(X))^{p-2} (X^2 (X M(X))' + 1)$. -/
theorem theoremLp_series {R : Type*} [CommRing R] {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    PowerSeries.mk (fun n ↦ (Fintype.card (dyckWithL n p) : R)) =
      2 * PowerSeries.X ^ p *
        (1 + PowerSeries.X * PowerSeries.motzkinSeries R) ^ (p - 2) *
        (PowerSeries.X ^ 2 *
          PowerSeries.derivative (R := R) (PowerSeries.X * PowerSeries.motzkinSeries R) + 1) := by
  have heq : PowerSeries.mk (fun n ↦ (Fintype.card (dyckWithL n p) : R)) =
      2 * PowerSeries.mk (fun n ↦ (Fintype.card (dyckSingleStar n 1 (p - 1)) : R)) := by
    ext n
    rw [PowerSeries.coeff_mk,
      show (2 : PowerSeries R) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, Fintype.card_congr (dyckWithLOddPrimeEquiv n p hp hp3),
      Fintype.card_sum, ← card_dyckSingleStar_eq_of_add_eq n le_rfl (by omega : 1 ≤ p - 1)
        (by omega) le_rfl (by omega),
      ← two_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [heq, oneterm_series (R := R) (r := 1) (s := p - 1) le_rfl (by omega),
    show 1 + (p - 1) = p by omega, show p - 2 = p - 2 from rfl]
  ring

end Papers.arxiv_2205_09686
