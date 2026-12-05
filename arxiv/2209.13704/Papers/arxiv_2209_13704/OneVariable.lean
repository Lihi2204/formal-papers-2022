module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Satisfiability degrees
   for BCK-algebras", arXiv:2209.13704, https://arxiv.org/abs/2209.13704. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13704.RomanowskaTraczyk
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.NormNum

/-!
# Equations in One Variable: Excluded Middle Degree and Double Negation Degree

This module formalizes Section 4 and Appendix Lemma 6.1 of C. Matthew Evans, *Satisfiability
degrees for BCK-algebras* (`arXiv:2209.13704`), using standard Lean axioms:

- **Section 4.1 (Excluded middle degree)**:
  - The one-variable equation $x \vee \neg x = 1$ (`emdEq`), basic lower bounds and positive
    implicative characterization (`emd_eq_one_iff_isPositiveImplicative`).
  - Lemma 4.1 (`card_emdSet_bckChain`, `emd_bckChain`, `emd_threeC`):
    $\mathrm{emd}(\mathbf{C}_n) = 2/n$ for $n \ge 2$.
  - Theorem 4.2 (`emd_eq_one_or_le_two_thirds`, `hasFiniteSatGap_emd`): excluded middle has finite
    satisfiability gap $1/3$ in the class of finite bounded commutative BCK-algebras, realized by
    $\mathbf{3}^{\mathrm{c}} = \mathbf{C}_3$.
  - Proposition 4.3 (`eqOneEq`, `negEqOneEq`, `satDeg_eqOneEq`,
    `satDeg_negEqOneEq_of_isCommutative`, `hasFiniteSatGap_eqOneEq`, `hasFiniteSatGap_negEqOneEq`):
    $x = 1$ and $\neg x = 1$ each have finite satisfiability gap $1/2$ in finite bounded
    commutative BCK-algebras, realized by $\mathbf{2}$.
- **Section 4.2 (Double negation degree) and Appendix Lemma 6.1**:
  - The one-variable equation $\neg\neg x = x$ (`dndEq`), basic bounds, commutativity sufficiency,
    and $\mathrm{dnd}(\mathbf{3}^{\mathrm{p}}) = 2/3$.
  - **Formalization note #2 (Case 1, repairable)**: the paper's claim that every bounded
    non-commutative BCK-algebra of order $n$ satisfies $\mathrm{dnd}(A) \le (n-1)/n$ is refuted by
    the 4-element linear involutive non-commutative BCK-algebra `InvolutiveNonCommFour`
    (`dnd_nonComm_upper_bound_counterexample`), and repaired under the exact condition
    $\neg \forall x,\, \neg\neg x = x$ (`dnd_le_max_bound_of_not_forall_bckNeg_bckNeg`).
  - Theorem 4.5 (`card_dndSet_isekiExt`, `dnd_isekiExt`, `exists_bounded_nonComm_dnd_eq_min`):
    for every $n \ge 3$, Iséki's extension realizes the minimum double negation degree $2/n$.
  - The family `EvansD n` ($\mathbf{D}_n$, $n \ge 3$) and Appendix Lemma 6.1
    (`EvansD.instBoundedSubtractiveBCKAlgebra`, `evansD_not_isCommutative`, `card_dndSet_evansD`,
    `dnd_evansD`): $\mathbf{D}_n$ is a bounded non-commutative BCK-algebra of order $n + 1$ with
    $\mathrm{dnd}(\mathbf{D}_n) = n / (n + 1)$.
  - Theorem 4.6 (`exists_bounded_nonComm_dnd_eq_max`): for every $n \ge 3$, there is a bounded
    non-commutative BCK-algebra of order $n$ with $\mathrm{dnd}(A) = (n - 1) / n$.
  - Corollary 4.7 (`dnd_hasNoFiniteSatGap`, `hasNoFiniteSatGap_dnd`): double negation has no
    finite satisfiability gap among bounded BCK-algebras.
  - Conjecture 4.8 (`DoubleNegationSpectrumConjecture`, `exists_dnd_eq_rat_of_spectrumConjecture`):
    spectrum conjecture and its consequence that every rational in $(0, 1]$ is realized.

## Main declarations

- `Papers.arxiv_2209_13704.emdEq`, `Papers.arxiv_2209_13704.emd_bckChain`,
  `Papers.arxiv_2209_13704.emd_eq_one_or_le_two_thirds`,
  `Papers.arxiv_2209_13704.hasFiniteSatGap_emd`.
- `Papers.arxiv_2209_13704.eqOneEq`, `Papers.arxiv_2209_13704.negEqOneEq`,
  `Papers.arxiv_2209_13704.hasFiniteSatGap_eqOneEq`,
  `Papers.arxiv_2209_13704.hasFiniteSatGap_negEqOneEq`.
- `Papers.arxiv_2209_13704.dndEq`, `Papers.arxiv_2209_13704.InvolutiveNonCommFour`,
  `Papers.arxiv_2209_13704.dnd_nonComm_upper_bound_counterexample`,
  `Papers.arxiv_2209_13704.dnd_le_max_bound_of_not_forall_bckNeg_bckNeg`.
- `Papers.arxiv_2209_13704.exists_bounded_nonComm_dnd_eq_min`,
  `Papers.arxiv_2209_13704.EvansD`, `Papers.arxiv_2209_13704.evansD_not_isCommutative`,
  `Papers.arxiv_2209_13704.exists_bounded_nonComm_dnd_eq_max`.
- `Papers.arxiv_2209_13704.dnd_hasNoFiniteSatGap`,
  `Papers.arxiv_2209_13704.hasNoFiniteSatGap_dnd`,
  `Papers.arxiv_2209_13704.DoubleNegationSpectrumConjecture`,
  `Papers.arxiv_2209_13704.exists_dnd_eq_rat_of_spectrumConjecture`.

## Source correspondence

- `Sat_deg_for_BCK_algs.tex:260-275` (Lemma `\label{emd C_n}`): `emdEq`, `satDeg_emdEq_eq_emd`,
  `emd_eq_one_iff_isPositiveImplicative`, `card_emdSet_bckChain`, `emd_bckChain`, `emd_threeC`.
- `Sat_deg_for_BCK_algs.tex:277-285` (Theorem `\label{EM has finite gap}`):
  `emd_eq_one_or_le_two_thirds`, `hasFiniteSatGap_emd`.
- `Sat_deg_for_BCK_algs.tex:287-298` (Proposition `\label{x=1}`): `eqOneEq`, `negEqOneEq`,
  `satDeg_eqOneEq`, `satDeg_negEqOneEq_of_isCommutative`, `satDeg_eqOneEq_eq_one_or_le_half`,
  `satDeg_negEqOneEq_eq_one_or_le_half`, `hasFiniteSatGap_eqOneEq`, `hasFiniteSatGap_negEqOneEq`,
  `satDeg_eqOneEq_bckTwo`, `satDeg_negEqOneEq_bckTwo`.
- `Sat_deg_for_BCK_algs.tex:127, 310-317`: `dndEq`, `satDeg_dndEq_eq_dnd`, `dnd_threeP`,
  `InvolutiveNonCommFour`, `dnd_nonComm_upper_bound_counterexample`,
  `dnd_le_max_bound_of_not_forall_bckNeg_bckNeg`.
- `Sat_deg_for_BCK_algs.tex:318-324` (Theorem `\label{min dnd}`): `card_dndSet_isekiExt`,
  `dnd_isekiExt`, `exists_bounded_nonComm_dnd_eq_min`.
- `Sat_deg_for_BCK_algs.tex:328-368, 774-812` (Appendix Lemma `\label{D_n is BCK}` and Theorem
  `\label{max dnd}`): `EvansD`, `EvansD.instBoundedSubtractiveBCKAlgebra`,
  `evansD_not_isCommutative`, `card_dndSet_evansD`, `dnd_evansD`,
  `exists_bounded_nonComm_dnd_eq_max`.
- `Sat_deg_for_BCK_algs.tex:370-378` (Corollary and Conjecture): `dnd_hasNoFiniteSatGap`,
  `hasNoFiniteSatGap_dnd`, `DoubleNegationSpectrumConjecture`,
  `exists_dnd_eq_rat_of_spectrumConjecture`.

## Formalization notes

- `Sat_deg_for_BCK_algs.tex:127, 316`: claims that every bounded non-commutative BCK-algebra of
  order $n$ satisfies $\mathrm{dnd}(A) \le (n-1)/n$. This is false because bounded non-commutative
  involutive BCK-algebras exist (witnessed by `InvolutiveNonCommFour`, of order $4$, linear,
  non-commutative, with $\mathrm{dnd} = 1$). The sharp upper bound $(n-1)/n$ holds precisely under
  the hypothesis $\neg \forall x,\, \neg\neg x = x$
  (`dnd_le_max_bound_of_not_forall_bckNeg_bckNeg`).
-/

public section

namespace Papers.arxiv_2209_13704

open SubtractiveBCKAlgebra

/-! ### Auxiliary One-Variable Utilities -/

private lemma zero_ne_one_of_nontrivial {A : Type*} [BoundedSubtractiveBCKAlgebra A]
    [Nontrivial A] : (0 : A) ≠ 1 := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  exact hx (eq_zero_of_le_zero (h ▸ le_one x))

private lemma satDeg_fin1_eq {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p] :
    satDeg A (fun v : Fin 1 → A ↦ p (v 0)) =
      ((Finset.univ.filter p).card : ℚ) / (Fintype.card A : ℚ) := by
  rw [satDeg_def, pow_one]
  congr 1
  norm_cast
  refine Finset.card_bij (fun v _ ↦ v 0) ?_ ?_ ?_
  · intro v hv
    rw [mem_satSet] at hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  · intro v₁ _ v₂ _ h
    funext i
    have hi : i = 0 := Fin.eq_zero i
    rw [hi, h]
  · intro a ha
    rw [Finset.mem_filter] at ha
    refine ⟨fun _ ↦ a, ?_, rfl⟩
    rw [mem_satSet]
    exact ha.2

/-! ### Section 4.1: Excluded Middle Degree -/

/-- The one-variable excluded middle equation $x_0 \vee \neg x_0 = 1$ in the language of bounded
BCK-algebras. -/
def emdEq : BoundedBCKEq 1 :=
  ⟨.join (.var 0) (.neg (.var 0)), .one⟩

/-- The degree of satisfiability of `emdEq` equals `emd`. -/
theorem satDeg_emdEq_eq_emd (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] :
    satDeg A (fun v ↦ emdEq.holds v) = emd A := by
  have hcongr : satDeg A (fun v ↦ emdEq.holds v) =
      satDeg A (fun v : Fin 1 → A ↦ bckJoin (v 0) (bckNeg (v 0)) = 1) := by
    refine satDeg_congr fun v ↦ ?_
    simp [emdEq]
  rw [hcongr, satDeg_fin1_eq (fun x : A ↦ bckJoin x (bckNeg x) = 1), emd_def]
  have hset : (Finset.univ.filter fun x : A ↦ bckJoin x (bckNeg x) = 1) = emdSet A := by
    ext x
    simp
  rw [hset]

/-- Zero satisfies the law of the excluded middle in any bounded BCK-algebra. -/
theorem zero_mem_emdSet {A : Type*} [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    (0 : A) ∈ emdSet A := by
  rw [mem_emdSet]
  exact zero_bckJoin_bckNeg_zero

/-- The top element $1$ satisfies the law of the excluded middle in any bounded BCK-algebra. -/
theorem one_mem_emdSet {A : Type*} [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    (1 : A) ∈ emdSet A := by
  rw [mem_emdSet]
  exact one_bckJoin_bckNeg_one

/-- Every nontrivial finite bounded BCK-algebra has at least two elements satisfying excluded
middle. -/
theorem two_le_card_emdSet (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] [Nontrivial A] : 2 ≤ (emdSet A).card := by
  have hsub : ({0, 1} : Finset A) ⊆ emdSet A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact zero_mem_emdSet
    · exact one_mem_emdSet
  have hpair : ({0, 1} : Finset A).card = 2 := Finset.card_pair zero_ne_one_of_nontrivial
  calc 2 = ({0, 1} : Finset A).card := hpair.symm
    _ ≤ (emdSet A).card := Finset.card_le_card hsub

/-- Every nontrivial finite bounded BCK-algebra satisfies $\mathrm{emd}(A) \ge 2 / |A|$. -/
theorem emd_ge_two_div_card (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] [Nontrivial A] :
    2 / (Fintype.card A : ℚ) ≤ emd A := by
  rw [emd_def]
  exact div_le_div_of_nonneg_right (by exact_mod_cast two_le_card_emdSet A) (by positivity)

/-- A finite bounded commutative BCK-algebra has excluded middle degree $1$ if and only if it is
positive implicative. -/
theorem emd_eq_one_iff_isPositiveImplicative (A : Type*) [BoundedSubtractiveBCKAlgebra A]
    [Fintype A] [DecidableEq A] (hcomm : IsCommutative A) :
    emd A = 1 ↔ IsPositiveImplicative A := by
  have : Nonempty A := ⟨0⟩
  rw [← satDeg_emdEq_eq_emd, satDeg_eq_one_iff,
    ← forall_bckJoin_bckNeg_eq_one_iff_isPositiveImplicative A hcomm]
  constructor
  · intro h x
    simpa [emdEq] using h (fun _ ↦ x)
  · intro h v
    simpa [emdEq] using h (v 0)

/-- In the finite BCK-chain $\mathbf{C}_n$ ($n \ge 2$), exactly $0$ and $1$ satisfy the law of
the excluded middle. -/
theorem card_emdSet_bckChain (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    (emdSet (BCKChain n)).card = 2 := by
  have hset : emdSet (BCKChain n) = {0, 1} := by
    ext x
    simp only [mem_emdSet, Finset.mem_insert, Finset.mem_singleton, BCKChain.ext_iff, Fin.ext_iff,
      BCKChain.val_bckJoin, BCKChain.val_bckNeg, BCKChain.val_one, BCKChain.val_zero]
    have hx := x.toFin.2
    omega
  rw [hset]
  apply Finset.card_pair
  intro h
  have hv := congrArg (fun x : BCKChain n ↦ x.toFin.1) h
  simp only [BCKChain.val_zero, BCKChain.val_one] at hv
  omega

/-- The excluded middle degree of the finite BCK-chain $\mathbf{C}_n$ ($n \ge 2$) is $2/n$. -/
theorem emd_bckChain (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    emd (BCKChain n) = 2 / (n : ℚ) := by
  rw [emd_def, card_emdSet_bckChain n hn, BCKChain.card_bckChain]
  norm_num

/-- The 3-element commutative BCK-algebra $\mathbf{3}^{\mathrm{c}}$ has excluded middle degree
$2/3$. -/
theorem emd_threeC : emd ThreeC = 2 / 3 := by
  simpa using emd_bckChain 3 (by omega)

/-- Every finite bounded commutative BCK-algebra has excluded middle degree either $1$ or at most
$2/3$. -/
theorem emd_eq_one_or_le_two_thirds (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] (hcomm : IsCommutative A) :
    emd A = 1 ∨ emd A ≤ 2 / 3 := by
  have h := sufficient_condition_bounded_comm emdEq (m₀ := 3) (fun m _ hm hlt ↦ by
    rw [satDeg_emdEq_eq_emd, emd_bckChain m hm] at hlt ⊢
    rw [satDeg_emdEq_eq_emd, emd_bckChain 3 (by omega), Nat.cast_ofNat]
    have hm3 : 3 ≤ m := by
      by_contra hlt3
      have hm2 : m = 2 := by omega
      subst hm2
      norm_num at hlt
    have hm3Q : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm3
    have hpos : (0 : ℚ) < (m : ℚ) := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℚ) < 3)]
    linarith) A hcomm
  rw [satDeg_emdEq_eq_emd, satDeg_emdEq_eq_emd] at h
  simpa [emd_threeC] using h

/-- The excluded middle equation has finite satisfiability gap $1/3$ over any indexed family of
finite bounded commutative BCK-algebras. -/
theorem hasFiniteSatGap_emd {ι : Type*} (F : ι → Type*)
    [∀ i, BoundedSubtractiveBCKAlgebra (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (hcomm : ∀ i, IsCommutative (F i)) :
    HasFiniteSatGap (fun i ↦ emd (F i)) (1 / 3) := by
  rw [hasFiniteSatGap_iff]
  refine ⟨by norm_num, fun i ↦ ?_⟩
  rcases emd_eq_one_or_le_two_thirds (F i) (hcomm i) with h1 | hle
  · exact Or.inl h1
  · exact Or.inr (by linarith)

/-- The one-variable equation $x_0 = 1$ in the language of bounded BCK-algebras. -/
def eqOneEq : BoundedBCKEq 1 :=
  ⟨.var 0, .one⟩

/-- The one-variable equation $\neg x_0 = 1$ in the language of bounded BCK-algebras. -/
def negEqOneEq : BoundedBCKEq 1 :=
  ⟨.neg (.var 0), .one⟩

/-- The degree of satisfiability of $x = 1$ in any finite bounded BCK-algebra $A$ is $1 / |A|$. -/
theorem satDeg_eqOneEq (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    satDeg A (fun v ↦ eqOneEq.holds v) = 1 / (Fintype.card A : ℚ) := by
  have hcongr : satDeg A (fun v ↦ eqOneEq.holds v) =
      satDeg A (fun v : Fin 1 → A ↦ v 0 = 1) := by
    refine satDeg_congr fun v ↦ ?_
    simp [eqOneEq]
  rw [hcongr, satDeg_fin1_eq (fun x : A ↦ x = 1)]
  have hfilt : (Finset.univ.filter fun x : A ↦ x = 1) = {1} := by
    ext x
    simp
  rw [hfilt, Finset.card_singleton, Nat.cast_one]

/-- The degree of satisfiability of $\neg x = 1$ in any finite bounded commutative BCK-algebra $A$
is $1 / |A|$. -/
theorem satDeg_negEqOneEq_of_isCommutative (A : Type*) [BoundedSubtractiveBCKAlgebra A]
    [Fintype A] [DecidableEq A] (hcomm : IsCommutative A) :
    satDeg A (fun v ↦ negEqOneEq.holds v) = 1 / (Fintype.card A : ℚ) := by
  have hcongr : satDeg A (fun v ↦ negEqOneEq.holds v) =
      satDeg A (fun v : Fin 1 → A ↦ bckNeg (v 0) = 1) := by
    refine satDeg_congr fun v ↦ ?_
    simp [negEqOneEq]
  rw [hcongr, satDeg_fin1_eq (fun x : A ↦ bckNeg x = 1)]
  have hfilt : (Finset.univ.filter fun x : A ↦ bckNeg x = 1) = {0} := by
    ext x
    simp [bckNeg_eq_one_iff_of_isCommutative hcomm]
  rw [hfilt, Finset.card_singleton, Nat.cast_one]

private lemma one_div_card_eq_one_or_le_half (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℚ) / (n : ℚ) = 1 ∨ (1 : ℚ) / (n : ℚ) ≤ 1 / 2 := by
  by_cases hn1 : n = 1
  · left
    subst hn1
    norm_num
  · right
    have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (show 2 ≤ n by omega)
    have hpos : (0 : ℚ) < (n : ℚ) := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℚ) < 2)]
    linarith

/-- In every finite bounded BCK-algebra, the degree of satisfiability of $x = 1$ is either $1$
(when $|A| = 1$) or at most $1/2$ (when $|A| \ge 2$). -/
theorem satDeg_eqOneEq_eq_one_or_le_half (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] :
    satDeg A (fun v ↦ eqOneEq.holds v) = 1 ∨ satDeg A (fun v ↦ eqOneEq.holds v) ≤ 1 / 2 := by
  rw [satDeg_eqOneEq]
  have : Nonempty A := ⟨0⟩
  exact one_div_card_eq_one_or_le_half (Fintype.card A) Fintype.card_pos

/-- In every finite bounded commutative BCK-algebra, the degree of satisfiability of $\neg x = 1$
is either $1$ (when $|A| = 1$) or at most $1/2$ (when $|A| \ge 2$). -/
theorem satDeg_negEqOneEq_eq_one_or_le_half (A : Type*) [BoundedSubtractiveBCKAlgebra A]
    [Fintype A] [DecidableEq A] (hcomm : IsCommutative A) :
    satDeg A (fun v ↦ negEqOneEq.holds v) = 1 ∨
      satDeg A (fun v ↦ negEqOneEq.holds v) ≤ 1 / 2 := by
  rw [satDeg_negEqOneEq_of_isCommutative A hcomm]
  have : Nonempty A := ⟨0⟩
  exact one_div_card_eq_one_or_le_half (Fintype.card A) Fintype.card_pos

/-- The equation $x = 1$ has finite satisfiability gap $1/2$ over any indexed family of finite
bounded BCK-algebras. -/
theorem hasFiniteSatGap_eqOneEq {ι : Type*} (F : ι → Type*)
    [∀ i, BoundedSubtractiveBCKAlgebra (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] :
    HasFiniteSatGap (fun i ↦ satDeg (F i) (fun v ↦ eqOneEq.holds v)) (1 / 2) := by
  rw [hasFiniteSatGap_iff]
  refine ⟨by norm_num, fun i ↦ ?_⟩
  rcases satDeg_eqOneEq_eq_one_or_le_half (F i) with h1 | hle
  · exact Or.inl h1
  · exact Or.inr (by linarith)

/-- The equation $\neg x = 1$ has finite satisfiability gap $1/2$ over any indexed family of finite
bounded commutative BCK-algebras. -/
theorem hasFiniteSatGap_negEqOneEq {ι : Type*} (F : ι → Type*)
    [∀ i, BoundedSubtractiveBCKAlgebra (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (hcomm : ∀ i, IsCommutative (F i)) :
    HasFiniteSatGap (fun i ↦ satDeg (F i) (fun v ↦ negEqOneEq.holds v)) (1 / 2) := by
  rw [hasFiniteSatGap_iff]
  refine ⟨by norm_num, fun i ↦ ?_⟩
  rcases satDeg_negEqOneEq_eq_one_or_le_half (F i) (hcomm i) with h1 | hle
  · exact Or.inl h1
  · exact Or.inr (by linarith)

/-- On the 2-element BCK-algebra $\mathbf{2}$, the equation $x = 1$ has satisfiability degree
$1/2$, realizing the finite satisfiability gap $1/2$. -/
theorem satDeg_eqOneEq_bckTwo : satDeg BCKTwo (fun v ↦ eqOneEq.holds v) = 1 / 2 := by
  rw [satDeg_eqOneEq, BCKChain.card_bckChain]
  norm_num

/-- On the 2-element BCK-algebra $\mathbf{2}$, the equation $\neg x = 1$ has satisfiability degree
$1/2$, realizing the finite satisfiability gap $1/2$. -/
theorem satDeg_negEqOneEq_bckTwo : satDeg BCKTwo (fun v ↦ negEqOneEq.holds v) = 1 / 2 := by
  rw [satDeg_negEqOneEq_of_isCommutative BCKTwo bckTwo_isCommutative, BCKChain.card_bckChain]
  norm_num

/-! ### Section 4.2: Double Negation Degree and Involutive Non-Commutative Counterexample -/

/-- The one-variable double negation equation $\neg\neg x_0 = x_0$ in the language of bounded
BCK-algebras. -/
def dndEq : BoundedBCKEq 1 :=
  ⟨.neg (.neg (.var 0)), .var 0⟩

/-- The degree of satisfiability of `dndEq` equals `dnd`. -/
theorem satDeg_dndEq_eq_dnd (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] :
    satDeg A (fun v ↦ dndEq.holds v) = dnd A := by
  have hcongr : satDeg A (fun v ↦ dndEq.holds v) =
      satDeg A (fun v : Fin 1 → A ↦ bckNeg (bckNeg (v 0)) = v 0) := by
    refine satDeg_congr fun v ↦ ?_
    simp [dndEq]
  rw [hcongr, satDeg_fin1_eq (fun x : A ↦ bckNeg (bckNeg x) = x), dnd_def]
  have hset : (Finset.univ.filter fun x : A ↦ bckNeg (bckNeg x) = x) = dndSet A := by
    ext x
    simp
  rw [hset]

/-- Zero is fixed by double negation in any bounded BCK-algebra. -/
theorem zero_mem_dndSet {A : Type*} [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    (0 : A) ∈ dndSet A := by
  simp [mem_dndSet]

/-- The top element $1$ is fixed by double negation in any bounded BCK-algebra. -/
theorem one_mem_dndSet {A : Type*} [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    (1 : A) ∈ dndSet A := by
  simp [mem_dndSet]

/-- Every nontrivial finite bounded BCK-algebra has at least two elements fixed by double
negation. -/
theorem two_le_card_dndSet (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] [Nontrivial A] : 2 ≤ (dndSet A).card := by
  have hsub : ({0, 1} : Finset A) ⊆ dndSet A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact zero_mem_dndSet
    · exact one_mem_dndSet
  have hpair : ({0, 1} : Finset A).card = 2 := Finset.card_pair zero_ne_one_of_nontrivial
  calc 2 = ({0, 1} : Finset A).card := hpair.symm
    _ ≤ (dndSet A).card := Finset.card_le_card hsub

/-- Every nontrivial finite bounded BCK-algebra satisfies $\mathrm{dnd}(A) \ge 2 / |A|$. -/
theorem dnd_ge_two_div_card (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] [Nontrivial A] :
    2 / (Fintype.card A : ℚ) ≤ dnd A := by
  rw [dnd_def]
  exact div_le_div_of_nonneg_right (by exact_mod_cast two_le_card_dndSet A) (by positivity)

/-- A finite bounded BCK-algebra has double negation degree $1$ if and only if double negation is
the identity map. -/
theorem dnd_eq_one_iff (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    dnd A = 1 ↔ ∀ x : A, bckNeg (bckNeg x) = x := by
  have : Nonempty A := ⟨0⟩
  rw [← satDeg_dndEq_eq_dnd, satDeg_eq_one_iff]
  constructor
  · intro h x
    simpa [dndEq] using h (fun _ ↦ x)
  · intro h v
    simpa [dndEq] using h (v 0)

/-- Every finite bounded commutative BCK-algebra has double negation degree $1$. -/
theorem dnd_eq_one_of_isCommutative (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] (hcomm : IsCommutative A) : dnd A = 1 :=
  (dnd_eq_one_iff A).mpr (bckNeg_bckNeg_of_isCommutative hcomm)

/-- The 3-element algebra $\mathbf{3}^{\mathrm{p}}$ has double negation degree $2/3$. -/
theorem dnd_threeP : dnd ThreeP = 2 / 3 := by
  have hnt : Nontrivial ThreeP := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [ThreeP.card_threeP]; decide)
  have h01 : (0 : ThreeP) ≠ 1 := zero_ne_one_of_nontrivial
  have hpair_lt : ({0, 1} : Finset ThreeP).card < (Finset.univ : Finset ThreeP).card := by
    rw [Finset.card_pair h01, Finset.card_univ, ThreeP.card_threeP]
    decide
  obtain ⟨m, -, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm_not
  have huniv : ({m, 0, 1} : Finset ThreeP) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [hm_not.1, hm_not.2]), Finset.card_pair h01,
      ThreeP.card_threeP]
  have hm_mem : ∀ x : ThreeP, x = m ∨ x = 0 ∨ x = 1 := fun x ↦ by
    have hx : x ∈ ({m, 0, 1} : Finset ThreeP) := huniv.symm ▸ Finset.mem_univ x
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have hneg_m : bckNeg m = 1 := by
    rcases hm_mem (bckNeg m) with h | h | h
    · exfalso
      have hpi := (isPositiveImplicative_iff ThreeP).mp ThreeP.isPositiveImplicative 1 m
      rw [← bckNeg_def, h, bckSub_self] at hpi
      exact hm_not.1 hpi.symm
    · exact absurd (bckNeg_eq_zero_iff.mp h) hm_not.2
    · exact h
  have hnot_dnd_m : bckNeg (bckNeg m) ≠ m := by
    rw [hneg_m, bckNeg_one]
    exact Ne.symm hm_not.1
  have hset : dndSet ThreeP = {0, 1} := by
    ext x
    simp only [mem_dndSet, Finset.mem_insert, Finset.mem_singleton]
    rcases hm_mem x with rfl | rfl | rfl
    · simp [hnot_dnd_m, hm_not.1, hm_not.2]
    · simp
    · simp
  rw [dnd_def, ThreeP.card_threeP, hset, Finset.card_pair h01]
  norm_num

/-- A 4-element linear bounded non-commutative BCK-algebra in which every element is fixed by
double negation ($\neg\neg x = x$), refuting the unguarded claim that every bounded
non-commutative BCK-algebra of order $n$ satisfies $\mathrm{dnd}(A) \le (n-1)/n$. -/
inductive InvolutiveNonCommFour : Type
  | c0 : InvolutiveNonCommFour
  | c1 : InvolutiveNonCommFour
  | c2 : InvolutiveNonCommFour
  | c3 : InvolutiveNonCommFour
  deriving DecidableEq

namespace InvolutiveNonCommFour

/-- Equivalence between `InvolutiveNonCommFour` and `Fin 4`. -/
def equivFin4 : InvolutiveNonCommFour ≃ Fin 4 where
  toFun
    | .c0 => 0
    | .c1 => 1
    | .c2 => 2
    | .c3 => 3
  invFun
    | ⟨0, _⟩ => .c0
    | ⟨1, _⟩ => .c1
    | ⟨2, _⟩ => .c2
    | ⟨3, _⟩ => .c3
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨_ | _ | _ | _ | n, h⟩ <;> try rfl
    omega

instance instFintype : Fintype InvolutiveNonCommFour :=
  Fintype.ofEquiv (Fin 4) equivFin4.symm

@[simp]
theorem card_involutiveNonCommFour : Fintype.card InvolutiveNonCommFour = 4 := by
  rw [Fintype.card_congr equivFin4, Fintype.card_fin]

/-- Cayley table for `InvolutiveNonCommFour`: bottom `c0`, top `c3`, `c2 · c1 = c2`,
`c3 · c1 = c2`, `c3 · c2 = c1`, `x · c0 = x`, and `x · y = c0` for `x ≤ y`. -/
def sub : InvolutiveNonCommFour → InvolutiveNonCommFour → InvolutiveNonCommFour
  | .c0, _ => .c0
  | x, .c0 => x
  | .c1, .c1 => .c0
  | .c1, .c2 => .c0
  | .c1, .c3 => .c0
  | .c2, .c1 => .c2
  | .c2, .c2 => .c0
  | .c2, .c3 => .c0
  | .c3, .c1 => .c2
  | .c3, .c2 => .c1
  | .c3, .c3 => .c0

instance instBoundedSubtractiveBCKAlgebra :
    BoundedSubtractiveBCKAlgebra InvolutiveNonCommFour where
  zero := .c0
  one := .c3
  le x y := sub x y = .c0
  bckSub := sub
  bckSub_trans x y z := by cases x <;> cases y <;> cases z <;> rfl
  bckSub_bckSub_self x y := by cases x <;> cases y <;> rfl
  bckSub_self x := by cases x <;> rfl
  zero_bckSub x := by cases x <;> rfl
  bckSub_antisymm {x y} hxy hyx := by
    cases x <;> cases y <;> first | rfl | contradiction
  le_iff_bckSub_eq_zero _ _ := Iff.rfl
  bckSub_one x := by cases x <;> rfl

/-- `InvolutiveNonCommFour` is linear. -/
theorem isLinearBCK : IsLinearBCK InvolutiveNonCommFour := by
  rw [isLinearBCK_iff]
  intro x y
  cases x <;> cases y <;> first | (left; rfl) | (right; rfl)

/-- `InvolutiveNonCommFour` is not commutative: `c1 ∧ c2 = c0 ≠ c1 = c2 ∧ c1`. -/
theorem not_isCommutative : ¬ IsCommutative InvolutiveNonCommFour := by
  intro hcomm
  have h12 : bckMeet InvolutiveNonCommFour.c1 InvolutiveNonCommFour.c2 =
      bckMeet InvolutiveNonCommFour.c2 InvolutiveNonCommFour.c1 := hcomm .c1 .c2
  revert h12
  decide

/-- Every element of `InvolutiveNonCommFour` is fixed by double negation. -/
theorem bckNeg_bckNeg (x : InvolutiveNonCommFour) : bckNeg (bckNeg x) = x := by
  rw [bckNeg_def, bckNeg_def]
  cases x <;> rfl

/-- `InvolutiveNonCommFour` has double negation degree $1$. -/
theorem dnd_eq_one : dnd InvolutiveNonCommFour = 1 :=
  (dnd_eq_one_iff InvolutiveNonCommFour).mpr bckNeg_bckNeg

end InvolutiveNonCommFour

/-- Counterexample to the unguarded upper bound $\mathrm{dnd}(A) \le (|A|-1)/|A|$ for bounded
non-commutative BCK-algebras: `InvolutiveNonCommFour` is a 4-element linear bounded
non-commutative BCK-algebra with $\neg\neg x = x$ for all $x$ and $\mathrm{dnd} = 1 > 3/4$. -/
theorem dnd_nonComm_upper_bound_counterexample :
    Fintype.card InvolutiveNonCommFour = 4 ∧
    IsLinearBCK InvolutiveNonCommFour ∧
    ¬ IsCommutative InvolutiveNonCommFour ∧
    (∀ x : InvolutiveNonCommFour, bckNeg (bckNeg x) = x) ∧
    dnd InvolutiveNonCommFour = 1 ∧
    ((Fintype.card InvolutiveNonCommFour : ℚ) - 1) /
      (Fintype.card InvolutiveNonCommFour : ℚ) < dnd InvolutiveNonCommFour := by
  refine ⟨InvolutiveNonCommFour.card_involutiveNonCommFour,
    InvolutiveNonCommFour.isLinearBCK,
    InvolutiveNonCommFour.not_isCommutative,
    InvolutiveNonCommFour.bckNeg_bckNeg,
    InvolutiveNonCommFour.dnd_eq_one, ?_⟩
  rw [InvolutiveNonCommFour.card_involutiveNonCommFour, InvolutiveNonCommFour.dnd_eq_one]
  norm_num

/-- Sharp cardinality upper bound on $D(A)$: if a finite bounded BCK-algebra is not involutive,
then $|D(A)| \le |A| - 1$. -/
theorem card_dndSet_le_sub_one_of_not_forall_bckNeg_bckNeg (A : Type*)
    [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    (hnot : ¬ ∀ x : A, bckNeg (bckNeg x) = x) :
    (dndSet A).card ≤ Fintype.card A - 1 := by
  push Not at hnot
  obtain ⟨a, ha⟩ := hnot
  have hsub : dndSet A ⊆ Finset.univ.erase a := by
    intro x hx
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ x⟩
    rintro rfl
    exact ha ((mem_dndSet x).mp hx)
  calc (dndSet A).card ≤ (Finset.univ.erase a).card := Finset.card_le_card hsub
    _ = Fintype.card A - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

/-- Sharp upper bound on $\mathrm{dnd}(A)$: if a finite bounded BCK-algebra fails double negation,
then $\mathrm{dnd}(A) \le (|A| - 1) / |A|$. -/
theorem dnd_le_max_bound_of_not_forall_bckNeg_bckNeg (A : Type*)
    [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    (hnot : ¬ ∀ x : A, bckNeg (bckNeg x) = x) :
    dnd A ≤ ((Fintype.card A : ℚ) - 1) / (Fintype.card A : ℚ) := by
  have : Nonempty A := ⟨0⟩
  have hpos : 1 ≤ Fintype.card A := Fintype.card_pos
  have hcard : (dndSet A).card ≤ Fintype.card A - 1 :=
    card_dndSet_le_sub_one_of_not_forall_bckNeg_bckNeg A hnot
  have hcardQ : ((dndSet A).card : ℚ) ≤ (Fintype.card A : ℚ) - 1 := by
    have h1 : ((dndSet A).card : ℚ) ≤ ((Fintype.card A - 1 : ℕ) : ℚ) := by exact_mod_cast hcard
    rwa [Nat.cast_sub hpos, Nat.cast_one] at h1
  rw [dnd_def]
  exact div_le_div_of_nonneg_right hcardQ (by positivity)

/-- Sharp two-sided bounds on $\mathrm{dnd}(A)$ for a nontrivial finite bounded BCK-algebra that
fails double negation: $2 / |A| \le \mathrm{dnd}(A) \le (|A| - 1) / |A|$. -/
theorem dnd_bounds_of_not_forall_bckNeg_bckNeg (A : Type*)
    [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] [Nontrivial A]
    (hnot : ¬ ∀ x : A, bckNeg (bckNeg x) = x) :
    2 / (Fintype.card A : ℚ) ≤ dnd A ∧
      dnd A ≤ ((Fintype.card A : ℚ) - 1) / (Fintype.card A : ℚ) :=
  ⟨dnd_ge_two_div_card A, dnd_le_max_bound_of_not_forall_bckNeg_bckNeg A hnot⟩

/-! ### Minimum Double Negation Degree via Iséki's Extension -/

/-- In Iséki's extension $A \oplus \top$ of any finite BCK-algebra $A$, exactly $0$ and $\top$ are
fixed by double negation. -/
theorem card_dndSet_isekiExt (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    (dndSet (IsekiExt A)).card = 2 := by
  have hset : dndSet (IsekiExt A) = {.of 0, .top} := by
    ext x
    cases x with
    | of a =>
      simp only [mem_dndSet, IsekiExt.bckNeg_of, IsekiExt.bckNeg_top, IsekiExt.zero_def,
        Finset.mem_insert, Finset.mem_singleton, IsekiExt.of.injEq, reduceCtorEq, or_false]
      exact eq_comm
    | top =>
      simp only [mem_dndSet, IsekiExt.bckNeg_top, IsekiExt.zero_def, IsekiExt.bckNeg_of,
        Finset.mem_insert, Finset.mem_singleton, or_true]
  rw [hset]
  exact Finset.card_pair (by intro h; cases h)

/-- The double negation degree of Iséki's extension $A \oplus \top$ is $2 / (|A| + 1)$. -/
theorem dnd_isekiExt (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    dnd (IsekiExt A) = 2 / ((Fintype.card A : ℚ) + 1) := by
  rw [dnd_def, card_dndSet_isekiExt, IsekiExt.card_isekiExt]
  push_cast
  rfl

/-- For every $n \ge 3$, there exists a bounded non-commutative BCK-algebra $B$ of order $n$
realizing the minimum double negation degree $\mathrm{dnd}(B) = 2/n$. -/
theorem exists_bounded_nonComm_dnd_eq_min (n : ℕ) (hn : 3 ≤ n) :
    ∃ (B : Type) (_ : BoundedSubtractiveBCKAlgebra B) (_ : Fintype B) (_ : DecidableEq B),
      Fintype.card B = n ∧ ¬ IsCommutative B ∧ dnd B = 2 / (n : ℚ) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  have : Nontrivial (BCKChain (n - 1)) :=
    ⟨⟨0, 1, fun h ↦ by
      have hv := congrArg (fun x : BCKChain (n - 1) ↦ x.toFin.1) h
      simp only [BCKChain.val_zero, BCKChain.val_one] at hv
      omega⟩⟩
  refine ⟨IsekiExt (BCKChain (n - 1)), inferInstance, inferInstance, inferInstance, ?_,
    IsekiExt.not_isCommutative, ?_⟩
  · rw [IsekiExt.card_isekiExt, BCKChain.card_bckChain]
    omega
  · rw [dnd_isekiExt, BCKChain.card_bckChain]
    have h1 : 1 ≤ n := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
    ring

/-! ### The Family `EvansD n` ($\mathbf{D}_n$) and Appendix Verification -/

/-- The one-element extension $\mathbf{D}_n = \{0, 1, \dots, n\}$ of the BCK-chain $\mathbf{C}_n$
with new top element $n$, defined for $n \ge 3$ by $n \cdot 0 = n$,
$n \cdot k = n - k - 1$ for $1 \le k \le n - 2$, $n \cdot (n - 1) = 1$, and $k \cdot n = 0$. -/
@[ext]
structure EvansD (n : ℕ) where
  /-- Underlying index in `Fin (n + 1)`. -/
  toFin : Fin (n + 1)
  deriving DecidableEq

namespace EvansD

/-- Equivalence between `EvansD n` and `Fin (n + 1)`. -/
def equivFin (n : ℕ) : EvansD n ≃ Fin (n + 1) where
  toFun := toFin
  invFun := mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance instFintype (n : ℕ) : Fintype (EvansD n) :=
  Fintype.ofEquiv (Fin (n + 1)) (equivFin n).symm

@[simp]
theorem card_evansD (n : ℕ) : Fintype.card (EvansD n) = n + 1 := by
  rw [Fintype.card_congr (equivFin n), Fintype.card_fin]

/-- Subtraction operation on $\mathbf{D}_n$. -/
def evansDSub (n : ℕ) (x y : EvansD n) : EvansD n :=
  ⟨⟨if y.toFin.1 = n then 0
    else if x.toFin.1 < n then x.toFin.1 - y.toFin.1
    else if y.toFin.1 = 0 then n
    else if y.toFin.1 = n - 1 then 1
    else n - y.toFin.1 - 1, by
    have hx := x.toFin.2
    have hy := y.toFin.2
    split_ifs <;> omega⟩⟩

/-- Value of `evansDSub` in $\mathbb{N}$. -/
theorem val_evansDSub (n : ℕ) (x y : EvansD n) :
    (evansDSub n x y).toFin.1 =
      if y.toFin.1 = n then 0
      else if x.toFin.1 < n then x.toFin.1 - y.toFin.1
      else if y.toFin.1 = 0 then n
      else if y.toFin.1 = n - 1 then 1
      else n - y.toFin.1 - 1 := by
  rfl

private lemma val_evansDSub_of_right_eq {n : ℕ} {x y : EvansD n} (hy : y.toFin.1 = n) :
    (evansDSub n x y).toFin.1 = 0 := by
  rw [val_evansDSub, ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]

private lemma val_evansDSub_of_lt {n : ℕ} {x y : EvansD n} (hx : x.toFin.1 < n)
    (hy : y.toFin.1 < n) : (evansDSub n x y).toFin.1 = x.toFin.1 - y.toFin.1 := by
  rw [val_evansDSub, ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

private lemma val_evansDSub_top_zero {n : ℕ} (hn : 1 ≤ n) {x y : EvansD n} (hx : x.toFin.1 = n)
    (hy : y.toFin.1 = 0) : (evansDSub n x y).toFin.1 = n := by
  rw [val_evansDSub, ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]

private lemma val_evansDSub_top_pred {n : ℕ} (hn : 3 ≤ n) {x y : EvansD n} (hx : x.toFin.1 = n)
    (hy : y.toFin.1 = n - 1) : (evansDSub n x y).toFin.1 = 1 := by
  rw [val_evansDSub, ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]

private lemma val_evansDSub_top_mid {n : ℕ} {x y : EvansD n} (hx : x.toFin.1 = n)
    (hy0 : 0 < y.toFin.1) (hy1 : y.toFin.1 < n - 1) :
    (evansDSub n x y).toFin.1 = n - y.toFin.1 - 1 := by
  rw [val_evansDSub, ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_right_iff.mpr (fun h ↦ by omega)]

private lemma val_evansDSub_eq_zero_iff {n : ℕ} (hn : 3 ≤ n) (x y : EvansD n) :
    (evansDSub n x y).toFin.1 = 0 ↔ x.toFin.1 ≤ y.toFin.1 := by
  have hx := x.toFin.2
  have hy := y.toFin.2
  by_cases hyn : y.toFin.1 = n
  · rw [val_evansDSub_of_right_eq hyn]
    exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  · by_cases hxn : x.toFin.1 < n
    · rw [val_evansDSub_of_lt hxn (by omega)]
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    · have hxeq : x.toFin.1 = n := by omega
      by_cases hy0 : y.toFin.1 = 0
      · rw [val_evansDSub_top_zero (by omega) hxeq hy0]
        exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · by_cases hyn1 : y.toFin.1 = n - 1
        · rw [val_evansDSub_top_pred hn hxeq hyn1]
          exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · rw [val_evansDSub_top_mid hxeq (by omega) (by omega)]
          exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

private lemma val_evansDSub_zero {n : ℕ} (x : EvansD n) :
    (evansDSub n x ⟨⟨0, Nat.succ_pos n⟩⟩).toFin.1 = x.toFin.1 := by
  rw [val_evansDSub]
  dsimp only
  have hx := x.toFin.2
  split_ifs <;> omega

private lemma val_evansDSub_mono_left {n : ℕ} (hn : 3 ≤ n) {a b : EvansD n}
    (hab : a.toFin.1 ≤ b.toFin.1) (c : EvansD n) :
    (evansDSub n a c).toFin.1 ≤ (evansDSub n b c).toFin.1 := by
  rw [val_evansDSub, val_evansDSub]
  have ha := a.toFin.2
  have hb := b.toFin.2
  have hc := c.toFin.2
  split_ifs <;> omega

private lemma val_top_evansDSub_anti {n : ℕ} (hn : 3 ≤ n) {a b : EvansD n}
    (hab : a.toFin.1 ≤ b.toFin.1) :
    (evansDSub n ⟨⟨n, Nat.lt_succ_self n⟩⟩ b).toFin.1 ≤
      (evansDSub n ⟨⟨n, Nat.lt_succ_self n⟩⟩ a).toFin.1 := by
  rw [val_evansDSub, val_evansDSub]
  dsimp only
  have ha := a.toFin.2
  have hb := b.toFin.2
  split_ifs <;> omega

private lemma val_evansDSub_bck2 {n : ℕ} (hn : 3 ≤ n) (x y : EvansD n) :
    (evansDSub n (evansDSub n x (evansDSub n x y)) y).toFin.1 = 0 := by
  rw [val_evansDSub_eq_zero_iff hn]
  have hxlt := x.toFin.2
  have hylt := y.toFin.2
  by_cases hy : y.toFin.1 = n
  · have := (evansDSub n x (evansDSub n x y)).toFin.2
    omega
  · by_cases hx : x.toFin.1 < n
    · have hxy : (evansDSub n x y).toFin.1 = x.toFin.1 - y.toFin.1 :=
        val_evansDSub_of_lt hx (by omega)
      rw [val_evansDSub_of_lt hx (by omega), hxy]
      omega
    · have hxn : x.toFin.1 = n := by omega
      by_cases hy0 : y.toFin.1 = 0
      · have hxy : (evansDSub n x y).toFin.1 = n := val_evansDSub_top_zero (by omega) hxn hy0
        rw [val_evansDSub_of_right_eq hxy]
        exact Nat.zero_le _
      · by_cases hyn1 : y.toFin.1 = n - 1
        · have hxy : (evansDSub n x y).toFin.1 = 1 := val_evansDSub_top_pred hn hxn hyn1
          rw [val_evansDSub_top_mid hxn (by omega) (by omega), hxy]
          omega
        · have hxy : (evansDSub n x y).toFin.1 = n - y.toFin.1 - 1 :=
            val_evansDSub_top_mid hxn (by omega) (by omega)
          rw [val_evansDSub_top_mid hxn (by omega) (by omega), hxy]
          omega

private lemma val_evansDSub_bck1 {n : ℕ} (hn : 3 ≤ n) (x y z : EvansD n) :
    (evansDSub n (evansDSub n (evansDSub n x y) (evansDSub n x z)) (evansDSub n z y)).toFin.1 =
      0 := by
  have hx2 := x.toFin.2
  have hy2 := y.toFin.2
  have hz2 := z.toFin.2
  -- Case 1: y = n
  by_cases hyn : y.toFin.1 = n
  · have hxy0 : (evansDSub n x y).toFin.1 = 0 := val_evansDSub_of_right_eq hyn
    rw [val_evansDSub_eq_zero_iff hn]
    have h0 : (evansDSub n (evansDSub n x y) (evansDSub n x z)).toFin.1 = 0 := by
      rw [val_evansDSub_eq_zero_iff hn, hxy0]
      exact Nat.zero_le _
    rw [h0]
    exact Nat.zero_le _
  -- Case 2: z = n
  · by_cases hzn : z.toFin.1 = n
    · have hxz0 : (evansDSub n x z).toFin.1 = 0 := val_evansDSub_of_right_eq hzn
      have hleft : (evansDSub n (evansDSub n x y) (evansDSub n x z)).toFin.1 =
          (evansDSub n x y).toFin.1 := by
        have hxz : evansDSub n x z = ⟨⟨0, Nat.succ_pos n⟩⟩ := EvansD.ext (Fin.ext hxz0)
        rw [hxz, val_evansDSub_zero]
      rw [val_evansDSub_eq_zero_iff hn, hleft]
      exact val_evansDSub_mono_left hn (by omega) y
    -- Case 3: x < n (all three lie in the subalgebra C_n)
    · by_cases hxn : x.toFin.1 < n
      · have hxy : (evansDSub n x y).toFin.1 = x.toFin.1 - y.toFin.1 :=
          val_evansDSub_of_lt hxn (by omega)
        have hxz : (evansDSub n x z).toFin.1 = x.toFin.1 - z.toFin.1 :=
          val_evansDSub_of_lt hxn (by omega)
        have hzy : (evansDSub n z y).toFin.1 = z.toFin.1 - y.toFin.1 :=
          val_evansDSub_of_lt (by omega) (by omega)
        have h1 : (evansDSub n (evansDSub n x y) (evansDSub n x z)).toFin.1 =
            x.toFin.1 - y.toFin.1 - (x.toFin.1 - z.toFin.1) := by
          rw [val_evansDSub_of_lt (by omega) (by omega), hxy, hxz]
        rw [val_evansDSub_eq_zero_iff hn, h1, hzy]
        omega
      -- Case 4: x = n, y < n, z < n
      · have hx_val : x.toFin.1 = n := by omega
        have hx_eq : x = ⟨⟨n, Nat.lt_succ_self n⟩⟩ := EvansD.ext (Fin.ext hx_val)
        by_cases hy0 : y.toFin.1 = 0
        · -- Subcase y = 0 reduces to (BCK2)
          have hy_eq : y = ⟨⟨0, Nat.succ_pos n⟩⟩ := EvansD.ext (Fin.ext hy0)
          have hxy : evansDSub n x y = x := by
            rw [hy_eq]
            exact EvansD.ext (Fin.ext (val_evansDSub_zero x))
          have hzy : evansDSub n z y = z := by
            rw [hy_eq]
            exact EvansD.ext (Fin.ext (val_evansDSub_zero z))
          rw [hxy, hzy]
          exact val_evansDSub_bck2 hn x z
        · by_cases hz0 : z.toFin.1 = 0
          · -- Subcase z = 0: (n · y) · n = 0
            have hxz : (evansDSub n x z).toFin.1 = n :=
              val_evansDSub_top_zero (by omega) hx_val hz0
            rw [val_evansDSub_eq_zero_iff hn, val_evansDSub_of_right_eq hxz]
            exact Nat.zero_le _
          · -- Subcase 0 < y, z < n
            by_cases hzy_le : z.toFin.1 ≤ y.toFin.1
            · -- Subcase z ≤ y: n · y ≤ n · z by antitonicity
              rw [val_evansDSub_eq_zero_iff hn]
              have h0 : (evansDSub n (evansDSub n x y) (evansDSub n x z)).toFin.1 = 0 := by
                rw [val_evansDSub_eq_zero_iff hn, hx_eq]
                exact val_top_evansDSub_anti hn hzy_le
              rw [h0]
              exact Nat.zero_le _
            · -- Subcase 0 < y < z < n, so 1 ≤ y ≤ n - 2
              have hny : (evansDSub n x y).toFin.1 = n - y.toFin.1 - 1 :=
                val_evansDSub_top_mid hx_val (by omega) (by omega)
              have hzy : (evansDSub n z y).toFin.1 = z.toFin.1 - y.toFin.1 :=
                val_evansDSub_of_lt (by omega) (by omega)
              rw [val_evansDSub_eq_zero_iff hn, hzy]
              by_cases hzn1 : z.toFin.1 = n - 1
              · have hnz : (evansDSub n x z).toFin.1 = 1 :=
                  val_evansDSub_top_pred hn hx_val hzn1
                rw [val_evansDSub_of_lt (by omega) (by omega), hny, hnz]
                omega
              · have hnz : (evansDSub n x z).toFin.1 = n - z.toFin.1 - 1 :=
                  val_evansDSub_top_mid hx_val (by omega) (by omega)
                rw [val_evansDSub_of_lt (by omega) (by omega), hny, hnz]
                omega

/-- For $n \ge 3$, $\mathbf{D}_n$ is a bounded subtractive BCK-algebra. -/
instance instBoundedSubtractiveBCKAlgebra (n : ℕ) [Fact (3 ≤ n)] :
    BoundedSubtractiveBCKAlgebra (EvansD n) where
  zero := ⟨⟨0, Nat.succ_pos n⟩⟩
  one := ⟨⟨n, Nat.lt_succ_self n⟩⟩
  le x y := x.toFin.1 ≤ y.toFin.1
  bckSub := evansDSub n
  bckSub_trans x y z := by exact EvansD.ext (Fin.ext (val_evansDSub_bck1 Fact.out x y z))
  bckSub_bckSub_self x y := by exact EvansD.ext (Fin.ext (val_evansDSub_bck2 Fact.out x y))
  bckSub_self x := by
    exact EvansD.ext (Fin.ext ((val_evansDSub_eq_zero_iff Fact.out x x).mpr (le_refl _)))
  zero_bckSub x := by
    exact EvansD.ext (Fin.ext ((val_evansDSub_eq_zero_iff Fact.out _ x).mpr (Nat.zero_le _)))
  bckSub_antisymm {x y} hxy hyx := by
    have h1 := (val_evansDSub_eq_zero_iff Fact.out x y).mp (congrArg (fun z ↦ z.toFin.1) hxy)
    have h2 := (val_evansDSub_eq_zero_iff Fact.out y x).mp (congrArg (fun z ↦ z.toFin.1) hyx)
    exact EvansD.ext (Fin.ext (le_antisymm h1 h2))
  le_iff_bckSub_eq_zero x y := by
    rw [EvansD.ext_iff, Fin.ext_iff]
    exact (val_evansDSub_eq_zero_iff Fact.out x y).symm
  bckSub_one x := by
    apply EvansD.ext
    apply Fin.ext
    exact val_evansDSub_of_right_eq rfl

@[simp]
theorem val_zero (n : ℕ) [Fact (3 ≤ n)] : (0 : EvansD n).toFin.1 = 0 := by rfl

@[simp]
theorem val_one (n : ℕ) [Fact (3 ≤ n)] : (1 : EvansD n).toFin.1 = n := by rfl

@[simp]
theorem le_iff_val_le {n : ℕ} [Fact (3 ≤ n)] (x y : EvansD n) :
    x ≤ y ↔ x.toFin.1 ≤ y.toFin.1 := by rfl

@[simp]
theorem val_bckSub (n : ℕ) [Fact (3 ≤ n)] (x y : EvansD n) :
    (bckSub x y).toFin.1 =
      if y.toFin.1 = n then 0
      else if x.toFin.1 < n then x.toFin.1 - y.toFin.1
      else if y.toFin.1 = 0 then n
      else if y.toFin.1 = n - 1 then 1
      else n - y.toFin.1 - 1 := by
  rfl

@[simp]
theorem val_bckNeg (n : ℕ) [Fact (3 ≤ n)] (x : EvansD n) :
    (bckNeg x).toFin.1 =
      if x.toFin.1 = n then 0
      else if x.toFin.1 = 0 then n
      else if x.toFin.1 = n - 1 then 1
      else n - x.toFin.1 - 1 := by
  rw [bckNeg_def, val_bckSub, val_one]
  simp

end EvansD

/-- For every $n \ge 3$, $\mathbf{D}_n$ is non-commutative:
$(n - 1) \wedge n = n - 2 \neq n - 1 = n \wedge (n - 1)$. -/
theorem evansD_not_isCommutative (n : ℕ) [Fact (3 ≤ n)] : ¬ IsCommutative (EvansD n) := by
  have hn : 3 ≤ n := Fact.out
  intro hcomm
  let a : EvansD n := ⟨⟨n - 1, by omega⟩⟩
  have h := congrArg (fun z : EvansD n ↦ z.toFin.1) (hcomm a 1)
  rw [one_bckMeet, bckMeet_one, EvansD.val_bckNeg, EvansD.val_bckNeg] at h
  have h1 : (n - 1 : ℕ) ≠ n := by omega
  have h2 : (n - 1 : ℕ) ≠ 0 := by omega
  have h3 : (1 : ℕ) ≠ n := by omega
  have h4 : (1 : ℕ) ≠ 0 := by omega
  have h5 : (1 : ℕ) ≠ n - 1 := by omega
  simp only [a, h1, h2, h3, h4, h5, ↓reduceIte] at h
  omega

/-- In $\mathbf{D}_n$ ($n \ge 3$), every element except $n - 1$ is fixed by double negation, so
$|D(\mathbf{D}_n)| = n$. -/
theorem card_dndSet_evansD (n : ℕ) [Fact (3 ≤ n)] : (dndSet (EvansD n)).card = n := by
  have hn : 3 ≤ n := Fact.out
  let a : EvansD n := ⟨⟨n - 1, by omega⟩⟩
  have hset : dndSet (EvansD n) = Finset.univ.erase a := by
    ext x
    rw [mem_dndSet, Finset.mem_erase]
    simp only [Finset.mem_univ, and_true, ne_eq, EvansD.ext_iff, Fin.ext_iff]
    dsimp only [a]
    have hx := x.toFin.2
    by_cases hxn : x.toFin.1 = n
    · have h1 : (bckNeg x).toFin.1 = 0 := by
        rw [EvansD.val_bckNeg, ite_eq_left_iff.mpr (fun h ↦ absurd hxn h)]
      rw [EvansD.val_bckNeg, h1, ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
    · by_cases hx0 : x.toFin.1 = 0
      · have h1 : (bckNeg x).toFin.1 = n := by
          rw [EvansD.val_bckNeg, ite_eq_right_iff.mpr (fun h ↦ by omega),
            ite_eq_left_iff.mpr (fun h ↦ absurd hx0 h)]
        rw [EvansD.val_bckNeg, h1, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
      · by_cases hxn1 : x.toFin.1 = n - 1
        · have h1 : (bckNeg x).toFin.1 = 1 := by
            rw [EvansD.val_bckNeg, ite_eq_right_iff.mpr (fun h ↦ by omega),
              ite_eq_right_iff.mpr (fun h ↦ by omega),
              ite_eq_left_iff.mpr (fun h ↦ absurd hxn1 h)]
          rw [EvansD.val_bckNeg, h1, ite_eq_right_iff.mpr (fun h ↦ by omega),
            ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
          exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · have h1 : (bckNeg x).toFin.1 = n - x.toFin.1 - 1 := by
            rw [EvansD.val_bckNeg, ite_eq_right_iff.mpr (fun h ↦ by omega),
              ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
          rw [EvansD.val_bckNeg, h1, ite_eq_right_iff.mpr (fun h ↦ by omega),
            ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
          exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, EvansD.card_evansD]
  omega

/-- For $n \ge 3$, $\mathbf{D}_n$ has double negation degree $n / (n + 1)$. -/
theorem dnd_evansD (n : ℕ) [Fact (3 ≤ n)] :
    dnd (EvansD n) = (n : ℚ) / ((n : ℚ) + 1) := by
  rw [dnd_def, card_dndSet_evansD n, EvansD.card_evansD]
  push_cast
  rfl

/-! ### Maximum Double Negation Degree, No Finite Gap, and Spectrum Conjecture -/

/-- For every $n \ge 3$, there exists a bounded non-commutative BCK-algebra $A$ of order $n$
realizing the upper bound $\mathrm{dnd}(A) = (n - 1) / n$. -/
theorem exists_bounded_nonComm_dnd_eq_max (n : ℕ) (hn : 3 ≤ n) :
    ∃ (A : Type) (_ : BoundedSubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      Fintype.card A = n ∧ ¬ IsCommutative A ∧ dnd A = ((n : ℚ) - 1) / (n : ℚ) := by
  by_cases hn3 : n = 3
  · subst hn3
    refine ⟨ThreeP, inferInstance, inferInstance, inferInstance, ThreeP.card_threeP,
      ThreeP.not_isCommutative, ?_⟩
    rw [dnd_threeP]
    norm_num
  · have hn4 : 4 ≤ n := by omega
    have : Fact (3 ≤ n - 1) := ⟨by omega⟩
    refine ⟨EvansD (n - 1), inferInstance, inferInstance, inferInstance, ?_,
      evansD_not_isCommutative (n - 1), ?_⟩
    · rw [EvansD.card_evansD]
      omega
    · rw [dnd_evansD (n - 1)]
      have h1 : 1 ≤ n := by omega
      rw [Nat.cast_sub h1, Nat.cast_one]
      ring

/-- Double negation has no finite satisfiability gap among finite bounded BCK-algebras: for every
$\varepsilon > 0$, there is a finite bounded BCK-algebra $A$ with
$1 - \varepsilon < \mathrm{dnd}(A) < 1$. -/
theorem dnd_hasNoFiniteSatGap :
    ∀ ε : ℚ, 0 < ε →
      ∃ (A : Type) (_ : BoundedSubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
        dnd A < 1 ∧ 1 - ε < dnd A := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  let k := max 3 m
  have hk3 : 3 ≤ k := le_max_left 3 m
  have hkm : m ≤ k := le_max_right 3 m
  have : Fact (3 ≤ k) := ⟨hk3⟩
  refine ⟨EvansD k, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · rw [dnd_evansD k]
    have hpos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    rw [div_lt_one hpos]
    linarith
  · rw [dnd_evansD k]
    have hpos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    have hmkQ : (m : ℚ) ≤ (k : ℚ) := by exact_mod_cast hkm
    have hinv : 1 / ε < (k : ℚ) + 1 := by linarith
    have hmul : 1 < ε * ((k : ℚ) + 1) := by
      have h1 := (div_lt_iff₀ hε).mp hinv
      linarith
    rw [lt_div_iff₀ hpos]
    linarith

/-- The family $\mathbf{D}_{k + 3}$ ($k \in \mathbb{N}$) witnesses `HasNoFiniteSatGap` for the
double negation degree. -/
theorem hasNoFiniteSatGap_dnd :
    HasNoFiniteSatGap
      (fun k : ℕ ↦
        have : Fact (3 ≤ k + 3) := ⟨by omega⟩
        dnd (EvansD (k + 3))) := by
  simp only [hasNoFiniteSatGap_iff, hasFiniteSatGap_iff]
  rintro ε ⟨hε, hgap⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have : Fact (3 ≤ m + 3) := ⟨by omega⟩
  have hdeg := hgap m
  rw [dnd_evansD (m + 3)] at hdeg
  have hpos : (0 : ℚ) < ((m + 3 : ℕ) : ℚ) + 1 := by positivity
  have hlt1 : ((m + 3 : ℕ) : ℚ) / (((m + 3 : ℕ) : ℚ) + 1) < 1 := by
    rw [div_lt_one hpos]
    linarith
  rcases hdeg with heq1 | hle
  · linarith
  · have hinv : 1 / ε < ((m + 3 : ℕ) : ℚ) + 1 := by
      push_cast
      linarith
    have hmul : 1 < ε * (((m + 3 : ℕ) : ℚ) + 1) := by
      have h1 := (div_lt_iff₀ hε).mp hinv
      linarith
    have hgt : 1 - ε < ((m + 3 : ℕ) : ℚ) / (((m + 3 : ℕ) : ℚ) + 1) := by
      rw [lt_div_iff₀ hpos]
      linarith
    linarith

/-- The open spectrum conjecture for double negation degree: for every $n \ge 3$ and every
$k \in \{2, \dots, n\}$, there exists a finite bounded BCK-algebra $A$ of order $n$ with
$\mathrm{dnd}(A) = k / n$. -/
def DoubleNegationSpectrumConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 2 ≤ k → k ≤ n →
    ∃ (A : Type) (_ : BoundedSubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      Fintype.card A = n ∧ dnd A = (k : ℚ) / (n : ℚ)

@[simp]
theorem doubleNegationSpectrumConjecture_iff :
    DoubleNegationSpectrumConjecture ↔
      ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 2 ≤ k → k ≤ n →
        ∃ (A : Type) (_ : BoundedSubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
          Fintype.card A = n ∧ dnd A = (k : ℚ) / (n : ℚ) := by
  rfl

/-- Conditional consequence of `DoubleNegationSpectrumConjecture`: every rational number
$q \in \mathbb{Q} \cap (0, 1]$ is the double negation degree of some finite bounded BCK-algebra. -/
theorem exists_dnd_eq_rat_of_spectrumConjecture (hconj : DoubleNegationSpectrumConjecture)
    (q : ℚ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ (A : Type) (_ : BoundedSubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      dnd A = q := by
  have hden_pos : 0 < q.den := q.pos
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq0
  have hnum_le_den : q.num ≤ (q.den : ℤ) := by
    have hqeq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    have hdenQ : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hden_pos
    have h1 : (q.num : ℚ) ≤ (q.den : ℚ) := by
      have := (div_le_one hdenQ).mp (hqeq.symm ▸ hq1)
      exact this
    exact_mod_cast h1
  have hnat_pos : 1 ≤ q.num.natAbs := by omega
  have hnat_le : q.num.natAbs ≤ q.den := by omega
  let n : ℕ := 3 * q.den
  let k : ℕ := 3 * q.num.natAbs
  have hn3 : 3 ≤ n := by omega
  have hk2 : 2 ≤ k := by omega
  have hkn : k ≤ n := by omega
  obtain ⟨A, hBCK, hFin, hDec, _, hdnd⟩ := hconj n hn3 k hk2 hkn
  refine ⟨A, hBCK, hFin, hDec, ?_⟩
  rw [hdnd]
  have hnum_eq : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    have h1 : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
    rw [← Int.cast_natCast (R := ℚ), h1]
  have hcast_k : (k : ℚ) = 3 * (q.num : ℚ) := by
    change ((3 * q.num.natAbs : ℕ) : ℚ) = 3 * (q.num : ℚ)
    rw [Nat.cast_mul, Nat.cast_ofNat, hnum_eq]
  have hcast_n : (n : ℚ) = 3 * (q.den : ℚ) := by
    change ((3 * q.den : ℕ) : ℚ) = 3 * (q.den : ℚ)
    rw [Nat.cast_mul, Nat.cast_ofNat]
  rw [hcast_k, hcast_n, mul_div_mul_left _ _ (by norm_num : (3 : ℚ) ≠ 0), Rat.num_div_den]

end Papers.arxiv_2209_13704
