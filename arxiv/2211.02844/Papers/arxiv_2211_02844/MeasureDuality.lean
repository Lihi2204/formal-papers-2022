module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunter M. Schütz, "A reverse duality for
   the ASEP with open boundaries", arXiv:2211.02844 (v1), https://arxiv.org/abs/2211.02844, DOI:
   https://doi.org/10.1088/1751-8121/acda6a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.ReverseDuality

/-!
# Countable Reverse Markov Duality and Uniformized Semigroups

Formalization of the countable state-space core of **Section 2.2** (`\ref{Def:revduality}`,
`\ref{Theo:measure1}`, and semigroup `\ref{Theo:measure2}`) of
`main.tex` (Schütz 2022/2023) under standard Lean axioms on general
`[Countable]` state spaces without `[Fintype]` narrowing. Uniformized `\ref{Theo:measure2}`,
Section 2.2 remarks, finite-state bridges, Section 2.3 quantum Hamiltonians, and infinite `ℕ`
witnesses are developed in `Papers.arxiv-2211.02844.HamiltonianDuality`.

## Main declarations

* General `[Countable]` reverse duality and semigroup measure evolution:
  `Papers.arxiv_2211_02844.IsCountableTransitionFamily`,
  `Papers.arxiv_2211_02844.IsCountableTransitionSemigroup`,
  `Papers.arxiv_2211_02844.IsCountableProbDist`,
  `Papers.arxiv_2211_02844.countableEvolveMeasure`,
  `Papers.arxiv_2211_02844.IsCountableReverseDual`,
  `Papers.arxiv_2211_02844.IsCountableReversibleMeasure`,
  `Papers.arxiv_2211_02844.isCountableReverseDual_transpose_iff`,
  `Papers.arxiv_2211_02844.isCountableProbDist_countableEvolveMeasure`,
  `Papers.arxiv_2211_02844.intertwine_of_isCountableReversibleMeasure_of_isCountableReverseDual`,
  `Papers.arxiv_2211_02844.theo_measure1_countable_semigroup`,
  `Papers.arxiv_2211_02844.theo_measure2_countable_semigroup`.
* Bounded-rate uniformized generators on `[Countable]` state spaces:
  `Papers.arxiv_2211_02844.IsBoundedMarkovGenerator`,
  `Papers.arxiv_2211_02844.countableUnifStep`, `Papers.arxiv_2211_02844.countableKernelPow`,
  `Papers.arxiv_2211_02844.countableUnifSemigroup`,
  `Papers.arxiv_2211_02844.countableKernelPow_add`,
  `Papers.arxiv_2211_02844.countableKernelPow_succ_left`,
  `Papers.arxiv_2211_02844.isCountableTransitionSemigroup_countableUnifSemigroup`,
  `Papers.arxiv_2211_02844.countableUnifSemigroup_eq_of_le`,
  `Papers.arxiv_2211_02844.countableUnifSemigroup_clock_invariance`,
  `Papers.arxiv_2211_02844.theo_measure1_countable_unif`.

## Source correspondence

* `main.tex` (Section 2.2):
  * `\label{Def:revduality}`, `\eref{revdualitydef}` (ll. 486–496):
    `Papers.arxiv_2211_02844.IsCountableReverseDual`,
    `Papers.arxiv_2211_02844.isCountableReverseDual_transpose_iff`.
  * `\label{Theo:measure1}`, `\eref{measure1}` (ll. 529–548):
    `Papers.arxiv_2211_02844.theo_measure1_countable_semigroup`,
    `Papers.arxiv_2211_02844.theo_measure1_countable_unif`.
  * `\label{Theo:measure2}`, `\eref{measure2}`, `\eref{intdualitydef}` (ll. 575–601):
  `Papers.arxiv_2211_02844.intertwine_of_isCountableReversibleMeasure_of_isCountableReverseDual`,
    `Papers.arxiv_2211_02844.theo_measure2_countable_semigroup`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_02844

open scoped ENNReal

section PrivateHelpers

private lemma summable_single_right {α : Type*} [DecidableEq α] (a : α) (c : ℝ) :
    Summable fun x : α ↦ if x = a then c else 0 :=
  (hasSum_ite_eq a c).summable

private lemma summable_single_left {α : Type*} [DecidableEq α] (a : α) (c : ℝ) :
    Summable fun x : α ↦ if a = x then c else 0 :=
  (summable_single_right a c).congr fun x ↦ by simp [eq_comm]

private lemma tsum_single_right {α : Type*} [DecidableEq α] (a : α) (c : ℝ) :
    (∑' x : α, if x = a then c else 0) = c :=
  tsum_ite_eq a fun _ ↦ c

private lemma tsum_single_left {α : Type*} [DecidableEq α] (a : α) (c : ℝ) :
    (∑' x : α, if a = x then c else 0) = c := by
  simp

private lemma summable_mul_of_le_one_right {α : Type*} {f g : α → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf : Summable f) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    Summable fun x ↦ f x * g x :=
  Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hf0 x) (hg0 x))
    (fun x ↦ mul_le_of_le_one_right (hf0 x) (hg1 x)) hf

private lemma summable_mul_of_le_one_left {α : Type*} {f g : α → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hg0 : ∀ x, 0 ≤ g x) (hg : Summable g) :
    Summable fun x ↦ f x * g x :=
  Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hf0 x) (hg0 x))
    (fun x ↦ mul_le_of_le_one_left (hg0 x) (hf1 x)) hg

private lemma real_eq_of_ofReal_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ENNReal.ofReal a = ENNReal.ofReal b) : a = b := by
  have hto := congrArg ENNReal.toReal h
  simpa [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] using hto

private lemma summable_of_ennreal_tsum_ne_top {α : Type*} {f : α → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hne : (∑' x, ENNReal.ofReal (f x)) ≠ ⊤) : Summable f :=
  (ENNReal.summable_toReal hne).congr fun x ↦ ENNReal.toReal_ofReal (hf0 x)

private lemma real_exp_eq_tsum (x : ℝ) : Real.exp x = ∑' n : ℕ, x ^ n / n.factorial := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine tsum_congr fun n ↦ ?_
  simp [div_eq_inv_mul]

private def sigmaFinEquiv : (k : ℕ) × Fin (k + 1) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun q := ⟨q.1 + q.2, ⟨q.1, Nat.lt_succ_of_le (Nat.le_add_right q.1 q.2)⟩⟩
  left_inv := fun ⟨k, ⟨i, hi⟩⟩ ↦ by
    have hk : i + (k - i) = k := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi)
    exact Sigma.ext hk (Fin.heq_ext_iff (congrArg (· + 1) hk) |>.mpr rfl)
  right_inv := fun ⟨m, n⟩ ↦ by
    ext <;> dsimp
    exact Nat.add_sub_cancel_left m n

private lemma ennreal_tsum_nat_pair (F : ℕ → ℕ → ENNReal) :
    (∑' m : ℕ, ∑' n : ℕ, F m n) = ∑' k : ℕ, ∑ i ∈ Finset.range (k + 1), F i (k - i) := by
  rw [← tsum_prod' (f := fun p : ℕ × ℕ ↦ F p.1 p.2), ← sigmaFinEquiv.tsum_eq, tsum_sigma']
  refine tsum_congr fun k ↦ ?_
  dsimp [sigmaFinEquiv]
  rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun i ↦ F i (k - i))]

private lemma sum_range_pow_div_factorial_add (a b : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (a ^ i / i.factorial) * (b ^ (k - i) / (k - i).factorial) =
      (a + b) ^ k / k.factorial := by
  rw [add_pow a b k, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfac : ((k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ)) =
      (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hi0 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hki0 : ((k - i).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hch0 : (k.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne'
  calc
    (a ^ i / i.factorial) * (b ^ (k - i) / (k - i).factorial)
        = (a ^ i * b ^ (k - i)) / ((i.factorial : ℝ) * ((k - i).factorial : ℝ)) := by ring
    _ = ((a ^ i * b ^ (k - i) * k.choose i) * ((i.factorial : ℝ) * ((k - i).factorial : ℝ))) /
          ((k.choose i * (i.factorial : ℝ) * ((k - i).factorial : ℝ)) *
            ((i.factorial : ℝ) * ((k - i).factorial : ℝ))) := by field_simp [hi0, hki0, hch0]
    _ = a ^ i * b ^ (k - i) * ↑(k.choose i) / ↑k.factorial := by
          rw [hfac]; field_simp [hi0, hki0, hk0]

end PrivateHelpers

section CountableCore

variable {S X Y : Type*}

/-- A real-valued time-indexed kernel family `P : ℝ → S → S → ℝ` on a countable state space `S`
is a transition probability family if for every `t ≥ 0`, entries are nonnegative and every row
sums to `1`. -/
def IsCountableTransitionFamily (P : ℝ → S → S → ℝ) : Prop :=
  ∀ t ≥ 0, (∀ x y, 0 ≤ P t x y) ∧ ∀ x, Summable (P t x) ∧ ∑' y, P t x y = 1

/-- Unfolding equivalence for `Papers.arxiv_2211_02844.IsCountableTransitionFamily`. -/
@[simp, grind =]
lemma isCountableTransitionFamily_iff (P : ℝ → S → S → ℝ) :
    IsCountableTransitionFamily P ↔
      ∀ t ≥ 0, (∀ x y, 0 ≤ P t x y) ∧ ∀ x, Summable (P t x) ∧ ∑' y, P t x y = 1 :=
  Iff.rfl

/-- A transition family `P : ℝ → S → S → ℝ` is a Markov transition semigroup if `P 0` is the
Kronecker delta kernel and the Chapman–Kolmogorov equation holds for all `s, t ≥ 0`. -/
def IsCountableTransitionSemigroup [DecidableEq S] (P : ℝ → S → S → ℝ) : Prop :=
  IsCountableTransitionFamily P ∧
    (∀ x y, P 0 x y = if x = y then 1 else 0) ∧
    ∀ s ≥ 0, ∀ t ≥ 0, ∀ x z, P (s + t) x z = ∑' y, P s x y * P t y z

/-- Unfolding equivalence for `Papers.arxiv_2211_02844.IsCountableTransitionSemigroup`. -/
@[simp, grind =]
lemma isCountableTransitionSemigroup_iff [DecidableEq S] (P : ℝ → S → S → ℝ) :
    IsCountableTransitionSemigroup P ↔
      IsCountableTransitionFamily P ∧
        (∀ x y, P 0 x y = if x = y then 1 else 0) ∧
        ∀ s ≥ 0, ∀ t ≥ 0, ∀ x z, P (s + t) x z = ∑' y, P s x y * P t y z :=
  Iff.rfl

/-- A real-valued function `μ : S → ℝ` on a countable state space `S` is a probability
distribution if it is everywhere nonnegative, summable, and has total mass `1`. -/
def IsCountableProbDist (μ : S → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ Summable μ ∧ ∑' x, μ x = 1

/-- Unfolding equivalence for `Papers.arxiv_2211_02844.IsCountableProbDist`. -/
@[simp, grind =]
lemma isCountableProbDist_iff (μ : S → ℝ) :
    IsCountableProbDist μ ↔ (∀ x, 0 ≤ μ x) ∧ Summable μ ∧ ∑' x, μ x = 1 :=
  Iff.rfl

/-- Time-`t` pushforward of a measure `μ : S → ℝ` along a transition family `P`. -/
noncomputable def countableEvolveMeasure (P : ℝ → S → S → ℝ) (t : ℝ) (μ : S → ℝ)
    (y : S) : ℝ :=
  ∑' x, μ x * P t x y

/-- Definitional expansion of `Papers.arxiv_2211_02844.countableEvolveMeasure`. -/
lemma countableEvolveMeasure_def (P : ℝ → S → S → ℝ) (t : ℝ) (μ : S → ℝ) :
    countableEvolveMeasure P t μ = fun y ↦ ∑' x, μ x * P t x y := rfl

/-- Pointwise evaluation of `Papers.arxiv_2211_02844.countableEvolveMeasure`. -/
lemma countableEvolveMeasure_apply (P : ℝ → S → S → ℝ) (t : ℝ) (μ : S → ℝ) (y : S) :
    countableEvolveMeasure P t μ y = ∑' x, μ x * P t x y := rfl

/-- Reverse operator duality on countable state spaces (`\eref{revdualitydef}`): `Q` is reverse
dual to `W` with respect to `R` if `(R * W) x y' = (Qᵀ * R) x y'` as convergent series for all
`x : X` and `y' : Y`. -/
def IsCountableReverseDual
    (Q : X → X → ℝ) (W : Y → Y → ℝ) (R : X → Y → ℝ) : Prop :=
  (∀ x y', Summable fun y ↦ R x y * W y y') ∧
    (∀ x y', Summable fun x' ↦ Q x' x * R x' y') ∧
    ∀ x y', ∑' y, R x y * W y y' = ∑' x', Q x' x * R x' y'

/-- Unfolding equivalence for `Papers.arxiv_2211_02844.IsCountableReverseDual`. -/
@[simp, grind =]
lemma isCountableReverseDual_iff
    (Q : X → X → ℝ) (W : Y → Y → ℝ) (R : X → Y → ℝ) :
    IsCountableReverseDual Q W R ↔
      (∀ x y', Summable fun y ↦ R x y * W y y') ∧
        (∀ x y', Summable fun x' ↦ Q x' x * R x' y') ∧
        ∀ x y', ∑' y, R x y * W y y' = ∑' x', Q x' x * R x' y' :=
  Iff.rfl

/-- Reversibility (detailed balance) of a measure `π : X → ℝ` for a kernel or generator `Q`. -/
def IsCountableReversibleMeasure (Q : X → X → ℝ) (π : X → ℝ) : Prop :=
  ∀ x x', π x * Q x x' = π x' * Q x' x

/-- Unfolding equivalence for `Papers.arxiv_2211_02844.IsCountableReversibleMeasure`. -/
@[simp, grind =]
lemma isCountableReversibleMeasure_iff (Q : X → X → ℝ) (π : X → ℝ) :
    IsCountableReversibleMeasure Q π ↔ ∀ x x', π x * Q x x' = π x' * Q x' x :=
  Iff.rfl

/-- Nonnegativity of entries of a countable transition family at `t ≥ 0`. -/
lemma IsCountableTransitionFamily.nonneg {P : ℝ → S → S → ℝ}
    (hP : IsCountableTransitionFamily P) {t : ℝ} (ht : 0 ≤ t) (x y : S) : 0 ≤ P t x y :=
  (hP t ht).1 x y

/-- Row summability of a countable transition family at `t ≥ 0`. -/
lemma IsCountableTransitionFamily.summable {P : ℝ → S → S → ℝ}
    (hP : IsCountableTransitionFamily P) {t : ℝ} (ht : 0 ≤ t) (x : S) : Summable (P t x) :=
  ((hP t ht).2 x).1

/-- Unit row sum of a countable transition family at `t ≥ 0`. -/
lemma IsCountableTransitionFamily.tsum_eq_one {P : ℝ → S → S → ℝ}
    (hP : IsCountableTransitionFamily P) {t : ℝ} (ht : 0 ≤ t) (x : S) : ∑' y, P t x y = 1 :=
  ((hP t ht).2 x).2

/-- Underlying transition family of a countable Markov transition semigroup. -/
lemma IsCountableTransitionSemigroup.toFamily [DecidableEq S] {P : ℝ → S → S → ℝ}
    (hP : IsCountableTransitionSemigroup P) : IsCountableTransitionFamily P := hP.1

/-- Initial identity kernel condition `P 0 x y = δ_{x, y}` for a countable transition semigroup. -/
lemma IsCountableTransitionSemigroup.zero_apply [DecidableEq S]
    {P : ℝ → S → S → ℝ} (hP : IsCountableTransitionSemigroup P) (x y : S) :
    P 0 x y = if x = y then 1 else 0 := hP.2.1 x y

/-- Chapman–Kolmogorov composition law for a countable transition semigroup. -/
lemma IsCountableTransitionSemigroup.chapmanKolmogorov [DecidableEq S]
    {P : ℝ → S → S → ℝ} (hP : IsCountableTransitionSemigroup P) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (x z : S) :
    P (s + t) x z = ∑' y, P s x y * P t y z := hP.2.2 s hs t ht x z

/-- Entrywise upper bound `P t x y ≤ 1` for a countable transition family at `t ≥ 0`. -/
lemma IsCountableTransitionFamily.le_one {P : ℝ → S → S → ℝ}
    (hP : IsCountableTransitionFamily P) {t : ℝ} (ht : 0 ≤ t) (x y : S) : P t x y ≤ 1 := by
  have hle := (hP.summable ht x).le_tsum y fun z _ ↦ hP.nonneg ht x z
  rwa [hP.tsum_eq_one ht x] at hle

/-- Pointwise upper bound `μ x ≤ 1` for a countable probability distribution. -/
lemma IsCountableProbDist.le_one {μ : S → ℝ} (hμ : IsCountableProbDist μ) (x : S) :
    μ x ≤ 1 := by
  have hle := hμ.2.1.le_tsum x fun z _ ↦ hμ.1 z
  rwa [hμ.2.2] at hle

/-- Reverse duality is symmetric upon transposing the duality kernel. -/
theorem isCountableReverseDual_transpose_iff
    (Q : X → X → ℝ) (W : Y → Y → ℝ) (R : X → Y → ℝ) :
    IsCountableReverseDual W Q (fun y x ↦ R x y) ↔ IsCountableReverseDual Q W R := by
  simp only [isCountableReverseDual_iff]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;>
    exact ⟨fun a b ↦ by simpa [mul_comm] using h2 b a,
      fun a b ↦ by simpa [mul_comm] using h1 b a,
      fun a b ↦ by simpa [mul_comm] using (h3 b a).symm⟩

/-- Pushing forward a countable probability distribution along a countable transition family yields
a countable probability distribution. -/
theorem isCountableProbDist_countableEvolveMeasure {P : ℝ → S → S → ℝ}
    (hP : IsCountableTransitionFamily P) {t : ℝ} (ht : 0 ≤ t) {μ : S → ℝ}
    (hμ : IsCountableProbDist μ) : IsCountableProbDist (countableEvolveMeasure P t μ) := by
  have hnonneg (y : S) : 0 ≤ countableEvolveMeasure P t μ y :=
    tsum_nonneg fun x ↦ mul_nonneg (hμ.1 x) (hP.nonneg ht x y)
  have hcol (y : S) : Summable fun x ↦ μ x * P t x y :=
    summable_mul_of_le_one_right hμ.1 hμ.2.1 (hP.nonneg ht · y) (hP.le_one ht · y)
  have henn : (∑' y, ENNReal.ofReal (countableEvolveMeasure P t μ y)) = 1 := by
    simp_rw [countableEvolveMeasure_apply,
      fun y ↦ ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (hμ.1 x) (hP.nonneg ht x y))
        (hcol y)]
    rw [tsum_comm]
    have h2 (x : S) : (∑' y, ENNReal.ofReal (μ x * P t x y)) = ENNReal.ofReal (μ x) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg (hμ.1 x) (hP.nonneg ht x y))
          ((hP.summable ht x).mul_left (μ x)), tsum_mul_left, hP.tsum_eq_one ht x, mul_one]
    simp_rw [h2, ← ENNReal.ofReal_tsum_of_nonneg hμ.1 hμ.2.1, hμ.2.2, ENNReal.ofReal_one]
  have hsum : Summable (countableEvolveMeasure P t μ) :=
    summable_of_ennreal_tsum_ne_top hnonneg (by rw [henn]; exact ENNReal.one_ne_top)
  refine ⟨hnonneg, hsum, ?_⟩
  exact real_eq_of_ofReal_eq (tsum_nonneg hnonneg) zero_le_one
    (by rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hsum, henn, ENNReal.ofReal_one])

/-- Countable semigroup measure evolution under reverse duality (`\eref{measure1}`): evolving
`R x` under `P_W` yields the convergent series `∑' x', P_Q t x' x * R x' y'` and stays a
probability distribution. -/
theorem theo_measure1_countable_semigroup
    {P_Q : ℝ → X → X → ℝ} {P_W : ℝ → Y → Y → ℝ} {R : X → Y → ℝ}
    (hPQ : IsCountableTransitionFamily P_Q) (hPW : IsCountableTransitionFamily P_W)
    (hR_prob : ∀ x, IsCountableProbDist (R x))
    {t : ℝ} (ht : 0 ≤ t) (hdual : IsCountableReverseDual (P_Q t) (P_W t) R) (x : X) :
    (∀ y', countableEvolveMeasure P_W t (R x) y' = ∑' x', P_Q t x' x * R x' y') ∧
      (∀ y', Summable fun x' ↦ P_Q t x' x * R x' y') ∧
      (∀ x' y', 0 ≤ P_Q t x' x * R x' y') ∧
      IsCountableProbDist (countableEvolveMeasure P_W t (R x)) :=
  ⟨fun y' ↦ hdual.2.2 x y',
    fun y' ↦ hdual.2.1 x y',
    fun x' y' ↦ mul_nonneg (hPQ.nonneg ht x' x) ((hR_prob x').1 y'),
    isCountableProbDist_countableEvolveMeasure hPW ht (hR_prob x)⟩

/-- Intertwining from reversibility and reverse duality on countable state spaces
(`\eref{intdualitydef}`), with guaranteed series summability on both sides. -/
theorem intertwine_of_isCountableReversibleMeasure_of_isCountableReverseDual
    {Q : X → X → ℝ} {W : Y → Y → ℝ} {π : X → ℝ} {μ : X → Y → ℝ}
    (hrev : IsCountableReversibleMeasure Q π) (hπ : ∀ x, π x ≠ 0)
    (hdual : IsCountableReverseDual Q W (fun x y ↦ π x * μ x y)) (x : X) (y' : Y) :
    (Summable fun y ↦ μ x y * W y y') ∧
      (Summable fun x' ↦ Q x x' * μ x' y') ∧
      ∑' y, μ x y * W y y' = ∑' x', Q x x' * μ x' y' := by
  have hsL : Summable fun y ↦ μ x y * W y y' := by
    have h1 := (hdual.1 x y').mul_left (π x)⁻¹
    refine h1.congr fun y ↦ ?_
    calc (π x)⁻¹ * ((π x * μ x y) * W y y')
        = ((π x)⁻¹ * π x) * (μ x y * W y y') := by ring
      _ = μ x y * W y y' := by rw [inv_mul_cancel₀ (hπ x), one_mul]
  have hc (x' : X) : Q x' x * (π x' * μ x' y') = π x * (Q x x' * μ x' y') := by
    calc Q x' x * (π x' * μ x' y') = (π x' * Q x' x) * μ x' y' := by ring
      _ = (π x * Q x x') * μ x' y' := by rw [hrev x' x]
      _ = π x * (Q x x' * μ x' y') := by ring
  have hsR : Summable fun x' ↦ Q x x' * μ x' y' := by
    have h2 := (hdual.2.1 x y').mul_left (π x)⁻¹
    refine h2.congr fun x' ↦ ?_
    rw [hc x', ← mul_assoc, inv_mul_cancel₀ (hπ x), one_mul]
  refine ⟨hsL, hsR, ?_⟩
  have hd := hdual.2.2 x y'
  have hL : ∑' y, (π x * μ x y) * W y y' = π x * ∑' y, μ x y * W y y' := by
    simp_rw [mul_assoc]; exact tsum_mul_left
  have hR : ∑' x', Q x' x * (π x' * μ x' y') = π x * ∑' x', Q x x' * μ x' y' := by
    simp_rw [hc]; exact tsum_mul_left
  rw [hL, hR] at hd
  exact mul_left_cancel₀ (hπ x) hd

/-- Reversible countable semigroup measure evolution (`\eref{measure2}`): if `P_Q` is reversible
w.r.t. nowhere-vanishing `π` and `(x, y) ↦ π x * μ x y` is reverse dual for `(P_Q t, P_W t)`,
evolving `μ x` under `P_W` yields the convergent convex combination
`∑' x', P_Q t x x' * μ x' y'`. -/
theorem theo_measure2_countable_semigroup
    {P_Q : ℝ → X → X → ℝ} {P_W : ℝ → Y → Y → ℝ} {π : X → ℝ} {μ : X → Y → ℝ}
    (hPQ : IsCountableTransitionFamily P_Q) (hPW : IsCountableTransitionFamily P_W)
    {t : ℝ} (ht : 0 ≤ t) (hrev : IsCountableReversibleMeasure (P_Q t) π)
    (hπ : ∀ x, π x ≠ 0) (hμ : ∀ x, IsCountableProbDist (μ x))
    (hdual : IsCountableReverseDual (P_Q t) (P_W t) (fun x y ↦ π x * μ x y)) (x : X) :
    (∀ y', countableEvolveMeasure P_W t (μ x) y' = ∑' x', P_Q t x x' * μ x' y') ∧
      (∀ y', Summable fun x' ↦ P_Q t x x' * μ x' y') ∧
      IsCountableProbDist (countableEvolveMeasure P_W t (μ x)) :=
  ⟨fun y' ↦ (intertwine_of_isCountableReversibleMeasure_of_isCountableReverseDual
      hrev hπ hdual x y').2.2,
    fun y' ↦ summable_mul_of_le_one_right (hPQ.nonneg ht x) (hPQ.summable ht x)
      (fun x' ↦ (hμ x').1 y') (fun x' ↦ (hμ x').le_one y'),
    isCountableProbDist_countableEvolveMeasure hPW ht (hμ x)⟩

end CountableCore

section UniformizedGenerators

variable {S X Y : Type*}

/-- A bounded-rate Markov intensity matrix `W : S → S → ℝ` on a countable state space `S` with
uniformization rate bound `Λ > 0`: off-diagonal rates are nonnegative, rows are absolutely
summable with sum `0`, and exit rates `-W x x` are bounded above by `Λ`. -/
def IsBoundedMarkovGenerator (W : S → S → ℝ) (Λ : ℝ) : Prop :=
  0 < Λ ∧ (∀ x y, x ≠ y → 0 ≤ W x y) ∧ (∀ x, Summable fun y ↦ |W x y|) ∧
    (∀ x, ∑' y, W x y = 0) ∧ (∀ x, -W x x ≤ Λ)

/-- Unfolding equivalence for `Papers.arxiv_2211_02844.IsBoundedMarkovGenerator`. -/
@[simp, grind =]
lemma isBoundedMarkovGenerator_iff (W : S → S → ℝ) (Λ : ℝ) :
    IsBoundedMarkovGenerator W Λ ↔
      0 < Λ ∧ (∀ x y, x ≠ y → 0 ≤ W x y) ∧ (∀ x, Summable fun y ↦ |W x y|) ∧
        (∀ x, ∑' y, W x y = 0) ∧ (∀ x, -W x x ≤ Λ) :=
  Iff.rfl

/-- Positivity of the uniformization rate bound `Λ` of a bounded Markov generator. -/
lemma IsBoundedMarkovGenerator.pos {W : S → S → ℝ} {Λ : ℝ}
    (hW : IsBoundedMarkovGenerator W Λ) : 0 < Λ := hW.1

/-- Nonnegativity of off-diagonal entries of a bounded Markov generator. -/
lemma IsBoundedMarkovGenerator.offDiag_nonneg {W : S → S → ℝ} {Λ : ℝ}
    (hW : IsBoundedMarkovGenerator W Λ) {x y : S} (hxy : x ≠ y) : 0 ≤ W x y := hW.2.1 x y hxy

/-- Absolute row summability of a bounded Markov generator. -/
lemma IsBoundedMarkovGenerator.summable_abs {W : S → S → ℝ} {Λ : ℝ}
    (hW : IsBoundedMarkovGenerator W Λ) (x : S) : Summable fun y ↦ |W x y| := hW.2.2.1 x

/-- Row summability of a bounded Markov generator. -/
lemma IsBoundedMarkovGenerator.summable {W : S → S → ℝ} {Λ : ℝ}
    (hW : IsBoundedMarkovGenerator W Λ) (x : S) : Summable (W x) :=
  (hW.summable_abs x).of_abs

/-- Zero row sum of a bounded Markov generator. -/
lemma IsBoundedMarkovGenerator.tsum_eq_zero {W : S → S → ℝ} {Λ : ℝ}
    (hW : IsBoundedMarkovGenerator W Λ) (x : S) : ∑' y, W x y = 0 := hW.2.2.2.1 x

/-- Exit-rate bound `-W x x ≤ Λ` for a bounded Markov generator. -/
lemma IsBoundedMarkovGenerator.neg_diag_le {W : S → S → ℝ} {Λ : ℝ}
    (hW : IsBoundedMarkovGenerator W Λ) (x : S) : -W x x ≤ Λ := hW.2.2.2.2 x

/-- Monotonicity of `Papers.arxiv_2211_02844.IsBoundedMarkovGenerator` in the rate bound `Λ`. -/
lemma IsBoundedMarkovGenerator.mono {W : S → S → ℝ} {Λ₁ Λ₂ : ℝ}
    (hW : IsBoundedMarkovGenerator W Λ₁) (hΛ : Λ₁ ≤ Λ₂) : IsBoundedMarkovGenerator W Λ₂ :=
  ⟨lt_of_lt_of_le hW.pos hΛ, hW.2.1, hW.2.2.1, hW.2.2.2.1, fun x ↦ (hW.neg_diag_le x).trans hΛ⟩

/-- Nonpositivity of diagonal entries and global entrywise rate bound `|W x y| ≤ Λ` for a
bounded-rate Markov generator. -/
lemma IsBoundedMarkovGenerator.abs_entry_le {W : S → S → ℝ} {Λ : ℝ}
    (hW : IsBoundedMarkovGenerator W Λ) (x y : S) : |W x y| ≤ Λ := by
  classical
  let f : S → ℝ := fun z ↦ if z = x then 0 else W x z
  have hf_eq (z : S) : f z = W x z - (if z = x then W x x else 0) := by
    split_ifs with h <;> simp [f, h]
  have hf_sum : Summable f :=
    ((hW.summable x).sub (summable_single_right x (W x x))).congr fun z ↦ (hf_eq z).symm
  have hf_nonneg (z : S) : 0 ≤ f z := by
    dsimp [f]
    split_ifs with h
    · exact le_rfl
    · exact hW.offDiag_nonneg (Ne.symm h)
  have hf_tsum : ∑' z, f z = -W x x := by
    have hsub : (∑' z, (W x z - if z = x then W x x else 0)) =
        (∑' z, W x z) - ∑' z, (if z = x then W x x else 0) :=
      (hW.summable x).tsum_sub (summable_single_right x (W x x))
    simpa [hf_eq, hW.tsum_eq_zero x, tsum_single_right] using hsub
  have h0 : 0 ≤ ∑' z, f z := tsum_nonneg hf_nonneg
  have hdiag : W x x ≤ 0 := by linarith [h0, hf_tsum]
  by_cases hxy : y = x
  · subst hxy; rw [abs_of_nonpos hdiag]; exact hW.neg_diag_le y
  · have hpos : 0 ≤ W x y := hW.offDiag_nonneg (Ne.symm hxy)
    rw [abs_of_nonneg hpos]
    have hle := hf_sum.le_tsum y fun z _ ↦ hf_nonneg z
    have hfy : f y = W x y := by simp [f, hxy]
    rw [hfy, hf_tsum] at hle
    exact hle.trans (hW.neg_diag_le x)

/-- Uniformized one-step Markov transition kernel `K(x, y) = δ_{x, y} + Λ⁻¹ W(x, y)`. -/
noncomputable def countableUnifStep [DecidableEq S] (W : S → S → ℝ) (Λ : ℝ) (x y : S) : ℝ :=
  (if x = y then 1 else 0) + Λ⁻¹ * W x y

/-- Definitional expansion of `Papers.arxiv_2211_02844.countableUnifStep`. -/
lemma countableUnifStep_def [DecidableEq S] (W : S → S → ℝ) (Λ : ℝ) :
    countableUnifStep W Λ = fun x y ↦ (if x = y then 1 else 0) + Λ⁻¹ * W x y := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.countableUnifStep`. -/
@[simp, grind =]
lemma countableUnifStep_apply [DecidableEq S] (W : S → S → ℝ) (Λ : ℝ) (x y : S) :
    countableUnifStep W Λ x y = (if x = y then 1 else 0) + Λ⁻¹ * W x y := rfl

/-- `n`-fold Chapman–Kolmogorov composition power of a Markov kernel `K : S → S → ℝ`. -/
noncomputable def countableKernelPow [DecidableEq S] (K : S → S → ℝ) : ℕ → S → S → ℝ
  | 0, x, y => if x = y then 1 else 0
  | n + 1, x, y => ∑' z, countableKernelPow K n x z * K z y

/-- Base case (`n = 0`) of `Papers.arxiv_2211_02844.countableKernelPow`. -/
@[simp, grind =]
lemma countableKernelPow_zero [DecidableEq S] (K : S → S → ℝ) (x y : S) :
    countableKernelPow K 0 x y = if x = y then 1 else 0 := rfl

/-- Inductive step (`n + 1`) of `Papers.arxiv_2211_02844.countableKernelPow`. -/
@[simp, grind =]
lemma countableKernelPow_succ [DecidableEq S] (K : S → S → ℝ) (n : ℕ) (x y : S) :
    countableKernelPow K (n + 1) x y = ∑' z, countableKernelPow K n x z * K z y := rfl

/-- Continuous-time uniformized Markov transition semigroup
`P_t(x, y) = exp(-Λ t) ∑' n, ((Λ t)^n / n!) K^n(x, y)`. -/
noncomputable def countableUnifSemigroup [DecidableEq S] (W : S → S → ℝ) (Λ t : ℝ)
    (x y : S) : ℝ :=
  Real.exp (-Λ * t) * ∑' n : ℕ, ((Λ * t) ^ n / n.factorial) *
    countableKernelPow (countableUnifStep W Λ) n x y

/-- Definitional expansion of `Papers.arxiv_2211_02844.countableUnifSemigroup`. -/
lemma countableUnifSemigroup_def [DecidableEq S] (W : S → S → ℝ) (Λ t : ℝ) :
    countableUnifSemigroup W Λ t = fun x y ↦ Real.exp (-Λ * t) *
      ∑' n : ℕ, ((Λ * t) ^ n / n.factorial) *
        countableKernelPow (countableUnifStep W Λ) n x y := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.countableUnifSemigroup`. -/
lemma countableUnifSemigroup_apply [DecidableEq S] (W : S → S → ℝ) (Λ t : ℝ) (x y : S) :
    countableUnifSemigroup W Λ t x y = Real.exp (-Λ * t) *
      ∑' n : ℕ, ((Λ * t) ^ n / n.factorial) *
        countableKernelPow (countableUnifStep W Λ) n x y := rfl

/-- Entrywise nonnegativity of the uniformized one-step kernel `countableUnifStep W Λ`. -/
lemma countableUnifStep_nonneg [DecidableEq S] {W : S → S → ℝ} {Λ : ℝ}
    (hW : IsBoundedMarkovGenerator W Λ) (x y : S) : 0 ≤ countableUnifStep W Λ x y := by
  unfold countableUnifStep
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have h1 := mul_le_mul_of_nonneg_left (neg_le.mp (hW.neg_diag_le x)) (inv_nonneg.mpr hW.pos.le)
    rw [mul_neg, inv_mul_cancel₀ hW.pos.ne'] at h1
    linarith
  · simp only [hxy, ↓reduceIte, zero_add]
    exact mul_nonneg (inv_nonneg.mpr hW.pos.le) (hW.offDiag_nonneg hxy)

/-- Row summability of the uniformized one-step kernel `countableUnifStep W Λ`. -/
lemma countableUnifStep_summable [DecidableEq S] {W : S → S → ℝ} {Λ : ℝ}
    (hW : IsBoundedMarkovGenerator W Λ) (x : S) : Summable (countableUnifStep W Λ x) :=
  (summable_single_left x 1).add ((hW.summable x).mul_left Λ⁻¹)

/-- Unit row sum of the uniformized one-step kernel `countableUnifStep W Λ`. -/
lemma countableUnifStep_tsum_eq_one [DecidableEq S] {W : S → S → ℝ} {Λ : ℝ}
    (hW : IsBoundedMarkovGenerator W Λ) (x : S) : ∑' y, countableUnifStep W Λ x y = 1 := by
  change (∑' y, ((if x = y then (1 : ℝ) else 0) + Λ⁻¹ * W x y)) = 1
  rw [(summable_single_left x 1).tsum_add ((hW.summable x).mul_left Λ⁻¹),
    tsum_single_left, tsum_mul_left, hW.tsum_eq_zero x, mul_zero, add_zero]

/-- Entrywise nonnegativity of `n`-fold kernel powers `countableKernelPow K n`. -/
lemma countableKernelPow_nonneg [DecidableEq S] {K : S → S → ℝ}
    (hK_nonneg : ∀ x y, 0 ≤ K x y) : ∀ n x y, 0 ≤ countableKernelPow K n x y
  | 0, x, y => by dsimp [countableKernelPow]; split_ifs <;> norm_num
  | n + 1, x, y =>
    tsum_nonneg fun z ↦ mul_nonneg (countableKernelPow_nonneg hK_nonneg n x z) (hK_nonneg z y)

/-- Row summability and unit row sums for `n`-fold kernel powers `countableKernelPow K n`. -/
lemma countableKernelPow_row [DecidableEq S] {K : S → S → ℝ}
    (hK_nonneg : ∀ x y, 0 ≤ K x y) (hK_row : ∀ x, Summable (K x) ∧ ∑' y, K x y = 1) :
    ∀ n x, Summable (countableKernelPow K n x) ∧ ∑' y, countableKernelPow K n x y = 1
  | 0, x => ⟨summable_single_left x 1, by simp [countableKernelPow]⟩
  | n + 1, x => by
    have ih := countableKernelPow_row hK_nonneg hK_row n
    have hK_le (z y : S) : K z y ≤ 1 := by
      have hle := (hK_row z).1.le_tsum y fun w _ ↦ hK_nonneg z w
      rwa [(hK_row z).2] at hle
    have hcol (y : S) : Summable fun z ↦ countableKernelPow K n x z * K z y :=
      summable_mul_of_le_one_right (countableKernelPow_nonneg hK_nonneg n x) (ih x).1
        (hK_nonneg · y) (hK_le · y)
    have henn : (∑' y, ENNReal.ofReal (countableKernelPow K (n + 1) x y)) = 1 := by
      simp_rw [countableKernelPow, fun y ↦ ENNReal.ofReal_tsum_of_nonneg
        (fun z ↦ mul_nonneg (countableKernelPow_nonneg hK_nonneg n x z) (hK_nonneg z y)) (hcol y)]
      rw [tsum_comm]
      have h2 (z : S) : (∑' y, ENNReal.ofReal (countableKernelPow K n x z * K z y)) =
          ENNReal.ofReal (countableKernelPow K n x z) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun y ↦ mul_nonneg (countableKernelPow_nonneg hK_nonneg n x z) (hK_nonneg z y))
          ((hK_row z).1.mul_left _), tsum_mul_left, (hK_row z).2, mul_one]
      simp_rw [h2, ← ENNReal.ofReal_tsum_of_nonneg (countableKernelPow_nonneg hK_nonneg n x)
        (ih x).1, (ih x).2, ENNReal.ofReal_one]
    have hsum := summable_of_ennreal_tsum_ne_top (countableKernelPow_nonneg hK_nonneg (n + 1) x)
      (by rw [henn]; exact ENNReal.one_ne_top)
    refine ⟨hsum, real_eq_of_ofReal_eq (tsum_nonneg (countableKernelPow_nonneg hK_nonneg (n + 1) x))
      zero_le_one (by rw [ENNReal.ofReal_tsum_of_nonneg
        (countableKernelPow_nonneg hK_nonneg (n + 1) x) hsum, henn, ENNReal.ofReal_one])⟩

/-- Entrywise upper bound `countableKernelPow K n x y ≤ 1` for stochastic kernels. -/
lemma countableKernelPow_le_one [DecidableEq S] {K : S → S → ℝ}
    (hK_nonneg : ∀ x y, 0 ≤ K x y) (hK_row : ∀ x, Summable (K x) ∧ ∑' y, K x y = 1)
    (n : ℕ) (x y : S) : countableKernelPow K n x y ≤ 1 := by
  have hrow := countableKernelPow_row hK_nonneg hK_row n x
  have hle := hrow.1.le_tsum y fun z _ ↦ countableKernelPow_nonneg hK_nonneg n x z
  rwa [hrow.2] at hle

/-- Discrete-time Chapman–Kolmogorov identity for `countableKernelPow`. -/
theorem countableKernelPow_add [DecidableEq S] {K : S → S → ℝ}
    (hK_nonneg : ∀ x y, 0 ≤ K x y) (hK_row : ∀ x, Summable (K x) ∧ ∑' y, K x y = 1)
    (m n : ℕ) (x w : S) :
    countableKernelPow K (m + n) x w =
      ∑' y, countableKernelPow K m x y * countableKernelPow K n y w := by
  induction n generalizing x w with
  | zero =>
    simp only [Nat.add_zero, countableKernelPow]
    symm
    have hs (y : S) :
        countableKernelPow K m x y * (if y = w then (1 : ℝ) else 0) =
          if y = w then countableKernelPow K m x w else 0 := by
      split_ifs with h <;> simp [h]
    simp_rw [hs, tsum_single_right]
  | succ n ih =>
    rw [← Nat.add_assoc, countableKernelPow]
    have hK_le (z v : S) : K z v ≤ 1 := by
      have hle := (hK_row z).1.le_tsum v fun u _ ↦ hK_nonneg z u
      rwa [(hK_row z).2] at hle
    have hsum1 : Summable fun z ↦ countableKernelPow K (m + n) x z * K z w :=
      summable_mul_of_le_one_right (countableKernelPow_nonneg hK_nonneg (m + n) x)
        (countableKernelPow_row hK_nonneg hK_row (m + n) x).1 (hK_nonneg · w) (hK_le · w)
    have hsum2 (z : S) : Summable fun y ↦ countableKernelPow K m x y * countableKernelPow K n y z :=
      summable_mul_of_le_one_right (countableKernelPow_nonneg hK_nonneg m x)
        (countableKernelPow_row hK_nonneg hK_row m x).1
        (countableKernelPow_nonneg hK_nonneg n · z)
        (countableKernelPow_le_one hK_nonneg hK_row n · z)
    have hsum_in (y : S) : Summable fun z ↦ countableKernelPow K n y z * K z w :=
      summable_mul_of_le_one_right (countableKernelPow_nonneg hK_nonneg n y)
        (countableKernelPow_row hK_nonneg hK_row n y).1 (hK_nonneg · w) (hK_le · w)
    have hsum_out :
        Summable fun y ↦ countableKernelPow K m x y * countableKernelPow K (n + 1) y w :=
      summable_mul_of_le_one_right (countableKernelPow_nonneg hK_nonneg m x)
        (countableKernelPow_row hK_nonneg hK_row m x).1
        (countableKernelPow_nonneg hK_nonneg (n + 1) · w)
        (countableKernelPow_le_one hK_nonneg hK_row (n + 1) · w)
    refine real_eq_of_ofReal_eq (tsum_nonneg fun z ↦ mul_nonneg
      (countableKernelPow_nonneg hK_nonneg (m + n) x z) (hK_nonneg z w))
      (tsum_nonneg fun y ↦ mul_nonneg (countableKernelPow_nonneg hK_nonneg m x y)
        (countableKernelPow_nonneg hK_nonneg (n + 1) y w)) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun z ↦ mul_nonneg
        (countableKernelPow_nonneg hK_nonneg (m + n) x z) (hK_nonneg z w)) hsum1,
      ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg
        (countableKernelPow_nonneg hK_nonneg m x y)
        (countableKernelPow_nonneg hK_nonneg (n + 1) y w)) hsum_out]
    have hs1 (z : S) : ENNReal.ofReal (countableKernelPow K (m + n) x z * K z w) =
        ∑' y, ENNReal.ofReal ((countableKernelPow K m x y * countableKernelPow K n y z) *
          K z w) := by
      rw [ih x z, ← tsum_mul_right]
      exact ENNReal.ofReal_tsum_of_nonneg
        (fun y ↦ mul_nonneg (mul_nonneg (countableKernelPow_nonneg hK_nonneg m x y)
          (countableKernelPow_nonneg hK_nonneg n y z)) (hK_nonneg z w))
        ((hsum2 z).mul_right (K z w))
    simp_rw [hs1]
    rw [tsum_comm]
    refine tsum_congr fun y ↦ ?_
    have hs2 (z : S) :
        ENNReal.ofReal ((countableKernelPow K m x y * countableKernelPow K n y z) * K z w) =
          ENNReal.ofReal (countableKernelPow K m x y * (countableKernelPow K n y z * K z w)) := by
      congr 1; ring
    simp_rw [hs2]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun z ↦ mul_nonneg (countableKernelPow_nonneg hK_nonneg m x y)
        (mul_nonneg (countableKernelPow_nonneg hK_nonneg n y z) (hK_nonneg z w)))
      ((hsum_in y).mul_left _), tsum_mul_left]
    rfl

/-- Left-step expansion `K^{n+1}(x, w) = ∑' y, K(x, y) K^n(y, w)` for `countableKernelPow`. -/
lemma countableKernelPow_succ_left [DecidableEq S] {K : S → S → ℝ}
    (hK_nonneg : ∀ x y, 0 ≤ K x y) (hK_row : ∀ x, Summable (K x) ∧ ∑' y, K x y = 1)
    (n : ℕ) (x w : S) :
    countableKernelPow K (n + 1) x w = ∑' y, K x y * countableKernelPow K n y w := by
  have h1 : countableKernelPow K 1 x = K x := by
    ext y; simp only [countableKernelPow]
    have hs (z : S) : (if x = z then (1 : ℝ) else 0) * K z y =
        if z = x then K x y else 0 := by split_ifs with h1 h2 <;> simp_all
    simp_rw [hs, tsum_single_right]
  have hadd := countableKernelPow_add hK_nonneg hK_row 1 n x w
  rw [Nat.add_comm 1 n] at hadd
  simpa [h1] using hadd

/-- The uniformized semigroup `countableUnifSemigroup W Λ` of a bounded-rate Markov generator
is a genuine countable Markov transition semigroup (`IsCountableTransitionSemigroup`). -/
theorem isCountableTransitionSemigroup_countableUnifSemigroup [DecidableEq S]
    {W : S → S → ℝ} {Λ : ℝ} (hW : IsBoundedMarkovGenerator W Λ) :
    IsCountableTransitionSemigroup (countableUnifSemigroup W Λ) := by
  let K := countableUnifStep W Λ
  have hK_nonneg : ∀ x y, 0 ≤ K x y := countableUnifStep_nonneg hW
  have hK_row : ∀ x, Summable (K x) ∧ ∑' y, K x y = 1 :=
    fun x ↦ ⟨countableUnifStep_summable hW x, countableUnifStep_tsum_eq_one hW x⟩
  have hcoeff_nonneg (c : ℝ) (hc : 0 ≤ c) (n : ℕ) : 0 ≤ c ^ n / n.factorial :=
    div_nonneg (pow_nonneg hc n) (Nat.cast_nonneg _)
  have hsum_series (c : ℝ) (hc : 0 ≤ c) (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1) :
      Summable fun n : ℕ ↦ (c ^ n / n.factorial) * f n :=
    summable_mul_of_le_one_right (hcoeff_nonneg c hc) (Real.summable_pow_div_factorial c) hf0 hf1
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hlt : 0 ≤ Λ * t := mul_nonneg hW.pos.le ht
    have htn (n : ℕ) (x y : S) : 0 ≤ ((Λ * t) ^ n / n.factorial) * countableKernelPow K n x y :=
      mul_nonneg (hcoeff_nonneg _ hlt n) (countableKernelPow_nonneg hK_nonneg n x y)
    refine ⟨fun x y ↦ mul_nonneg (Real.exp_pos _).le (tsum_nonneg (htn · x y)), fun x ↦ ?_⟩
    have hsn (y : S) := hsum_series (Λ * t) hlt (fun n ↦ countableKernelPow K n x y)
      (countableKernelPow_nonneg hK_nonneg · x y) (countableKernelPow_le_one hK_nonneg hK_row · x y)
    have henn : (∑' y, ENNReal.ofReal (∑' n : ℕ, ((Λ * t) ^ n / n.factorial) *
        countableKernelPow K n x y)) = ENNReal.ofReal (Real.exp (Λ * t)) := by
      simp_rw [fun y ↦ ENNReal.ofReal_tsum_of_nonneg (htn · x y) (hsn y)]
      rw [tsum_comm]
      have hinner (n : ℕ) :
          (∑' y, ENNReal.ofReal (((Λ * t) ^ n / n.factorial) * countableKernelPow K n x y)) =
            ENNReal.ofReal ((Λ * t) ^ n / n.factorial) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (htn n x)
          ((countableKernelPow_row hK_nonneg hK_row n x).1.mul_left _), tsum_mul_left,
          (countableKernelPow_row hK_nonneg hK_row n x).2, mul_one]
      simp_rw [hinner, ← ENNReal.ofReal_tsum_of_nonneg (hcoeff_nonneg _ hlt)
        (Real.summable_pow_div_factorial _), ← real_exp_eq_tsum]
    have hsum_y := summable_of_ennreal_tsum_ne_top (fun y ↦ tsum_nonneg (htn · x y))
      (by rw [henn]; exact ENNReal.ofReal_ne_top)
    refine ⟨hsum_y.mul_left _, ?_⟩
    have htsum_y := real_eq_of_ofReal_eq (tsum_nonneg fun y ↦ tsum_nonneg (htn · x y))
      (Real.exp_pos _).le (by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun y ↦ tsum_nonneg (htn · x y)) hsum_y]; exact henn)
    simp_rw [countableUnifSemigroup_apply]
    rw [tsum_mul_left, htsum_y, ← Real.exp_add, show -Λ * t + Λ * t = 0 by ring, Real.exp_zero]
  · intro x y
    dsimp [countableUnifSemigroup]
    simp only [mul_zero, Real.exp_zero, one_mul]
    have hz (n : ℕ) : ((0 : ℝ) ^ n / n.factorial) * countableKernelPow (countableUnifStep W Λ)
        n x y = if n = 0 then countableKernelPow (countableUnifStep W Λ) 0 x y else 0 := by
      cases n <;> simp
    simp_rw [hz]
    rw [tsum_single_right]
    rfl
  · intro s hs t ht x z
    dsimp [countableUnifSemigroup]
    have hls : 0 ≤ Λ * s := mul_nonneg hW.pos.le hs
    have hlt : 0 ≤ Λ * t := mul_nonneg hW.pos.le ht
    have hlst : 0 ≤ Λ * (s + t) := mul_nonneg hW.pos.le (add_nonneg hs ht)
    have hsn (m : ℕ) (y : S) : 0 ≤ ((Λ * s) ^ m / m.factorial) * countableKernelPow K m x y :=
      mul_nonneg (hcoeff_nonneg _ hls m) (countableKernelPow_nonneg hK_nonneg m x y)
    have htn (n : ℕ) (y : S) : 0 ≤ ((Λ * t) ^ n / n.factorial) * countableKernelPow K n y z :=
      mul_nonneg (hcoeff_nonneg _ hlt n) (countableKernelPow_nonneg hK_nonneg n y z)
    have hstn (k : ℕ) : 0 ≤ ((Λ * (s + t)) ^ k / k.factorial) * countableKernelPow K k x z :=
      mul_nonneg (hcoeff_nonneg _ hlst k) (countableKernelPow_nonneg hK_nonneg k x z)
    have hsum_s (y : S) := hsum_series (Λ * s) hls (countableKernelPow K · x y)
      (countableKernelPow_nonneg hK_nonneg · x y) (countableKernelPow_le_one hK_nonneg hK_row · x y)
    have hsum_t (y : S) := hsum_series (Λ * t) hlt (countableKernelPow K · y z)
      (countableKernelPow_nonneg hK_nonneg · y z) (countableKernelPow_le_one hK_nonneg hK_row · y z)
    have hsum_st := hsum_series (Λ * (s + t)) hlst (countableKernelPow K · x z)
      (countableKernelPow_nonneg hK_nonneg · x z) (countableKernelPow_le_one hK_nonneg hK_row · x z)
    have hpn (y : S) : 0 ≤ (∑' m : ℕ, ((Λ * s) ^ m / m.factorial) * countableKernelPow K m x y) *
        (∑' n : ℕ, ((Λ * t) ^ n / n.factorial) * countableKernelPow K n y z) :=
      mul_nonneg (tsum_nonneg (hsn · y)) (tsum_nonneg (htn · y))
    have hsum_y_outer : Summable fun y ↦
        (∑' m : ℕ, ((Λ * s) ^ m / m.factorial) * countableKernelPow K m x y) *
          (∑' n : ℕ, ((Λ * t) ^ n / n.factorial) * countableKernelPow K n y z) := by
      have hes_step (y : S) : ENNReal.ofReal (∑' m : ℕ, ((Λ * s) ^ m / m.factorial) *
          countableKernelPow K m x y) = ∑' m : ℕ, ENNReal.ofReal (((Λ * s) ^ m / m.factorial) *
            countableKernelPow K m x y) :=
        ENNReal.ofReal_tsum_of_nonneg (hsn · y) (hsum_s y)
      have hes := summable_of_ennreal_tsum_ne_top (fun y ↦ tsum_nonneg (hsn · y)) (by
        rw [tsum_congr hes_step, tsum_comm]
        have hi (m : ℕ) : (∑' y, ENNReal.ofReal (((Λ * s) ^ m / m.factorial) *
            countableKernelPow K m x y)) = ENNReal.ofReal ((Λ * s) ^ m / m.factorial) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (hsn m)
            ((countableKernelPow_row hK_nonneg hK_row m x).1.mul_left _), tsum_mul_left,
            (countableKernelPow_row hK_nonneg hK_row m x).2, mul_one]
        simp_rw [hi, ← ENNReal.ofReal_tsum_of_nonneg (hcoeff_nonneg _ hls)
          (Real.summable_pow_div_factorial _)]
        exact ENNReal.ofReal_ne_top)
      refine Summable.of_nonneg_of_le hpn (fun y ↦ mul_le_mul_of_nonneg_left ?_
        (tsum_nonneg (hsn · y))) (hes.mul_right (Real.exp (Λ * t)))
      rw [real_exp_eq_tsum]
      exact (hsum_t y).tsum_le_tsum (fun n ↦ mul_le_of_le_one_right (hcoeff_nonneg _ hlt n)
        (countableKernelPow_le_one hK_nonneg hK_row n y z)) (Real.summable_pow_div_factorial _)
    have heq := real_eq_of_ofReal_eq (tsum_nonneg hstn) (tsum_nonneg hpn) (by
      rw [ENNReal.ofReal_tsum_of_nonneg hstn hsum_st,
        ENNReal.ofReal_tsum_of_nonneg hpn hsum_y_outer]
      have hf (y : S) :
          ENNReal.ofReal ((∑' m : ℕ, ((Λ * s) ^ m / m.factorial) * countableKernelPow K m x y) *
              (∑' n : ℕ, ((Λ * t) ^ n / n.factorial) * countableKernelPow K n y z)) =
            ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (((Λ * s) ^ m / m.factorial) *
              ((Λ * t) ^ n / n.factorial) * (countableKernelPow K m x y *
                countableKernelPow K n y z)) := by
        rw [ENNReal.ofReal_mul (tsum_nonneg (hsn · y)),
          ENNReal.ofReal_tsum_of_nonneg (hsn · y) (hsum_s y),
          ENNReal.ofReal_tsum_of_nonneg (htn · y) (hsum_t y), ← ENNReal.tsum_mul_right]
        refine tsum_congr fun m ↦ ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        rw [← ENNReal.ofReal_mul (hsn m y)]
        congr 1; ring
      simp_rw [hf]
      rw [tsum_comm]
      have hsw (m : ℕ) :
          (∑' y, ∑' n : ℕ, ENNReal.ofReal (((Λ * s) ^ m / m.factorial) *
              ((Λ * t) ^ n / n.factorial) * (countableKernelPow K m x y *
                countableKernelPow K n y z))) =
            ∑' n : ℕ, ∑' y, ENNReal.ofReal (((Λ * s) ^ m / m.factorial) *
              ((Λ * t) ^ n / n.factorial) * (countableKernelPow K m x y *
                countableKernelPow K n y z)) := tsum_comm
      simp_rw [hsw]
      have hiy (m n : ℕ) :
          (∑' y, ENNReal.ofReal (((Λ * s) ^ m / m.factorial) * ((Λ * t) ^ n / n.factorial) *
              (countableKernelPow K m x y * countableKernelPow K n y z))) =
            ENNReal.ofReal (((Λ * s) ^ m / m.factorial) * ((Λ * t) ^ n / n.factorial) *
              countableKernelPow K (m + n) x z) := by
        have hsm := (summable_mul_of_le_one_right (countableKernelPow_nonneg hK_nonneg m x)
          (countableKernelPow_row hK_nonneg hK_row m x).1
          (countableKernelPow_nonneg hK_nonneg n · z)
          (countableKernelPow_le_one hK_nonneg hK_row n · z)).mul_left
            (((Λ * s) ^ m / m.factorial) * ((Λ * t) ^ n / n.factorial))
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg (mul_nonneg (hcoeff_nonneg _ hls m)
            (hcoeff_nonneg _ hlt n)) (mul_nonneg (countableKernelPow_nonneg hK_nonneg m x y)
              (countableKernelPow_nonneg hK_nonneg n y z))) hsm,
          tsum_mul_left, ← countableKernelPow_add hK_nonneg hK_row m n x z]
      simp_rw [hiy]
      rw [ennreal_tsum_nat_pair]
      symm
      refine tsum_congr fun k ↦ ?_
      have hk (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
          ENNReal.ofReal (((Λ * s) ^ i / i.factorial) * ((Λ * t) ^ (k - i) / (k - i).factorial) *
              countableKernelPow K (i + (k - i)) x z) =
            ENNReal.ofReal (((Λ * s) ^ i / i.factorial) * ((Λ * t) ^ (k - i) / (k - i).factorial) *
              countableKernelPow K k x z) := by
        rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      rw [Finset.sum_congr rfl hk, ← ENNReal.ofReal_sum_of_nonneg]
      · congr 1
        rw [← Finset.sum_mul, sum_range_pow_div_factorial_add]
        ring_nf
      · intro i _
        exact mul_nonneg (mul_nonneg (hcoeff_nonneg _ hls i) (hcoeff_nonneg _ hlt (k - i)))
          (countableKernelPow_nonneg hK_nonneg k x z))
    have hexp : Real.exp (-Λ * (s + t)) = Real.exp (-Λ * s) * Real.exp (-Λ * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp, heq]
    have hfac (y : S) :
        (Real.exp (-Λ * s) * ∑' m : ℕ, ((Λ * s) ^ m / m.factorial) *
            countableKernelPow (countableUnifStep W Λ) m x y) *
          (Real.exp (-Λ * t) * ∑' n : ℕ, ((Λ * t) ^ n / n.factorial) *
            countableKernelPow (countableUnifStep W Λ) n y z) =
        (Real.exp (-Λ * s) * Real.exp (-Λ * t)) *
          ((∑' m : ℕ, ((Λ * s) ^ m / m.factorial) * countableKernelPow K m x y) *
            (∑' n : ℕ, ((Λ * t) ^ n / n.factorial) * countableKernelPow K n y z)) := by
      dsimp only [K]; ring
    simp_rw [hfac]
    exact tsum_mul_left.symm

private lemma countableUnifStep_eq_convex_comb [DecidableEq S] (W : S → S → ℝ) {Λ₁ Λ₂ : ℝ}
    (h1 : 0 < Λ₁) (h2 : 0 < Λ₂) (x y : S) :
    countableUnifStep W Λ₂ x y =
      (1 - Λ₁ / Λ₂) * (if x = y then 1 else 0) + (Λ₁ / Λ₂) * countableUnifStep W Λ₁ x y := by
  simp only [countableUnifStep]
  split_ifs with hxy
  · field_simp [h1.ne', h2.ne']; ring
  · field_simp [h1.ne', h2.ne']; ring

private lemma countableKernelPow_convex_comb [DecidableEq S] {W : S → S → ℝ}
    {Λ₁ Λ₂ : ℝ} (hW₁ : IsBoundedMarkovGenerator W Λ₁) (hW₂ : IsBoundedMarkovGenerator W Λ₂)
    (n : ℕ) (x y : S) :
    countableKernelPow (countableUnifStep W Λ₂) n x y =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (1 - Λ₁ / Λ₂) ^ (n - i) * (Λ₁ / Λ₂) ^ i *
          countableKernelPow (countableUnifStep W Λ₁) i x y := by
  let K₁ := countableUnifStep W Λ₁
  let K₂ := countableUnifStep W Λ₂
  let p := Λ₁ / Λ₂
  let q := 1 - p
  have hK₁_nonneg := countableUnifStep_nonneg hW₁
  have hK₁_row : ∀ a, Summable (K₁ a) ∧ ∑' b, K₁ a b = 1 :=
    fun a ↦ ⟨countableUnifStep_summable hW₁ a, countableUnifStep_tsum_eq_one hW₁ a⟩
  have hK₂_nonneg := countableUnifStep_nonneg hW₂
  have hK₂_row : ∀ a, Summable (K₂ a) ∧ ∑' b, K₂ a b = 1 :=
    fun a ↦ ⟨countableUnifStep_summable hW₂ a, countableUnifStep_tsum_eq_one hW₂ a⟩
  have hK₁_le (z w : S) : K₁ z w ≤ 1 := by
    have hle := (hK₁_row z).1.le_tsum w fun u _ ↦ hK₁_nonneg z u
    rwa [(hK₁_row z).2] at hle
  induction n generalizing x y with
  | zero => simp [countableKernelPow]
  | succ n ih =>
    rw [countableKernelPow_succ]
    have hs (z : S) : countableKernelPow K₂ n x z * K₂ z y =
        (if z = y then q * countableKernelPow K₂ n x y else 0) +
          p * (countableKernelPow K₂ n x z * K₁ z y) := by
      have hc := countableUnifStep_eq_convex_comb W hW₁.pos hW₂.pos z y
      dsimp only [K₁, K₂, p, q] at hc ⊢
      rw [hc]
      split_ifs with hzy
      · subst hzy; ring
      · ring
    dsimp only [K₂] at hs ⊢
    simp_rw [hs]
    have hsum2 : Summable fun z : S ↦ p * (countableKernelPow K₂ n x z * K₁ z y) :=
      (summable_mul_of_le_one_right (countableKernelPow_nonneg hK₂_nonneg n x)
        (countableKernelPow_row hK₂_nonneg hK₂_row n x).1 (hK₁_nonneg · y) (hK₁_le · y)).mul_left p
    rw [(summable_single_right y _).tsum_add hsum2, tsum_single_right, tsum_mul_left]
    have hih (z : S) : countableKernelPow K₂ n x z * K₁ z y = ∑ i ∈ Finset.range (n + 1),
        ((n.choose i : ℝ) * q ^ (n - i) * p ^ i) * (countableKernelPow K₁ i x z * K₁ z y) := by
      rw [ih x z, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hih]
    rw [Summable.tsum_finsetSum fun i _ ↦ (summable_mul_of_le_one_right
      (countableKernelPow_nonneg hK₁_nonneg i x)
      (countableKernelPow_row hK₁_nonneg hK₁_row i x).1 (hK₁_nonneg · y)
      (hK₁_le · y)).mul_left _]
    have hswap : (∑ i ∈ Finset.range (n + 1), ∑' z : S,
        ((n.choose i : ℝ) * q ^ (n - i) * p ^ i) * (countableKernelPow K₁ i x z * K₁ z y)) =
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * q ^ (n - i) * p ^ i *
          countableKernelPow K₁ (i + 1) x y :=
      Finset.sum_congr rfl fun i _ ↦ by rw [tsum_mul_left, countableKernelPow_succ]
    rw [hswap, ih x y, Finset.mul_sum, Finset.mul_sum]
    have hL1 : (∑ i ∈ Finset.range (n + 1), q * ((n.choose i : ℝ) * q ^ (n - i) * p ^ i *
        countableKernelPow K₁ i x y)) = q ^ (n + 1) * countableKernelPow K₁ 0 x y +
        ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) * q ^ (n - i) * p ^ (i + 1) *
          countableKernelPow K₁ (i + 1) x y := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one]
      rw [add_comm]; congr 1
      · ring
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlt_i : i < n := Finset.mem_range.mp hi
        have hexp : n - (i + 1) + 1 = n - i := by omega
        rw [show q * ((n.choose (i + 1) : ℝ) * q ^ (n - (i + 1)) * p ^ (i + 1) *
            countableKernelPow K₁ (i + 1) x y) =
            (n.choose (i + 1) : ℝ) * q ^ (n - (i + 1) + 1) * p ^ (i + 1) *
              countableKernelPow K₁ (i + 1) x y by rw [pow_succ]; ring, hexp]
    have hL2 : (∑ i ∈ Finset.range (n + 1), p * ((n.choose i : ℝ) * q ^ (n - i) * p ^ i *
        countableKernelPow K₁ (i + 1) x y)) = (∑ i ∈ Finset.range n, (n.choose i : ℝ) *
        q ^ (n - i) * p ^ (i + 1) * countableKernelPow K₁ (i + 1) x y) +
        p ^ (n + 1) * countableKernelPow K₁ (n + 1) x y := by
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ p i]; ring
      · rw [pow_succ p n]; ring
    have hR : (∑ i ∈ Finset.range (n + 1 + 1), ((n + 1).choose i : ℝ) * q ^ (n + 1 - i) * p ^ i *
        countableKernelPow K₁ i x y) = q ^ (n + 1) * countableKernelPow K₁ 0 x y +
        (∑ i ∈ Finset.range n, ((n + 1).choose (i + 1) : ℝ) * q ^ (n - i) * p ^ (i + 1) *
          countableKernelPow K₁ (i + 1) x y) +
        p ^ (n + 1) * countableKernelPow K₁ (n + 1) x y := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one,
        Nat.choose_self, Nat.sub_self, Nat.add_sub_add_right]
      ring
    rw [hL1, hL2, hR]
    have hmid : (∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) * q ^ (n - i) * p ^ (i + 1) *
        countableKernelPow K₁ (i + 1) x y) + (∑ i ∈ Finset.range n, (n.choose i : ℝ) * q ^ (n - i) *
        p ^ (i + 1) * countableKernelPow K₁ (i + 1) x y) = ∑ i ∈ Finset.range n,
        ((n + 1).choose (i + 1) : ℝ) * q ^ (n - i) * p ^ (i + 1) *
          countableKernelPow K₁ (i + 1) x y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hch : ((n + 1).choose (i + 1) : ℝ) = (n.choose i : ℝ) + (n.choose (i + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ n i
      rw [hch]; ring
    linarith [hmid]

/-- Clock-rate invariance for uniformized semigroups when `Λ₁ ≤ Λ₂` (`t ≥ 0`), proved via
nonnegative binomial expansion and Tonelli's theorem in `ENNReal`. -/
theorem countableUnifSemigroup_eq_of_le [DecidableEq S]
    {W : S → S → ℝ} {Λ₁ Λ₂ : ℝ} (hW₁ : IsBoundedMarkovGenerator W Λ₁)
    (hW₂ : IsBoundedMarkovGenerator W Λ₂) (hΛ : Λ₁ ≤ Λ₂) {t : ℝ} (ht : 0 ≤ t) :
    countableUnifSemigroup W Λ₂ t = countableUnifSemigroup W Λ₁ t := by
  ext x y
  dsimp [countableUnifSemigroup]
  let K₁ := countableUnifStep W Λ₁
  let p := Λ₁ / Λ₂
  let q := 1 - p
  have hp : 0 ≤ p := div_nonneg hW₁.pos.le hW₂.pos.le
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one hW₂.pos).mpr hΛ)
  have hK₁_nonneg := countableUnifStep_nonneg hW₁
  have hK₁_row : ∀ a, Summable (K₁ a) ∧ ∑' b, K₁ a b = 1 :=
    fun a ↦ ⟨countableUnifStep_summable hW₁ a, countableUnifStep_tsum_eq_one hW₁ a⟩
  have hK₂_nonneg := countableUnifStep_nonneg hW₂
  have hK₂_row : ∀ a, Summable (countableUnifStep W Λ₂ a) ∧ ∑' b, countableUnifStep W Λ₂ a b = 1 :=
    fun a ↦ ⟨countableUnifStep_summable hW₂ a, countableUnifStep_tsum_eq_one hW₂ a⟩
  have hl1t : 0 ≤ Λ₁ * t := mul_nonneg hW₁.pos.le ht
  have hl2t : 0 ≤ Λ₂ * t := mul_nonneg hW₂.pos.le ht
  have hdt : 0 ≤ (Λ₂ - Λ₁) * t := mul_nonneg (sub_nonneg.mpr hΛ) ht
  have hterm1 (i : ℕ) : 0 ≤ ((Λ₁ * t) ^ i / i.factorial) * countableKernelPow K₁ i x y :=
    mul_nonneg (div_nonneg (pow_nonneg hl1t i) (Nat.cast_nonneg _))
      (countableKernelPow_nonneg hK₁_nonneg i x y)
  have hterm2 (n : ℕ) :
      0 ≤ ((Λ₂ * t) ^ n / n.factorial) * countableKernelPow (countableUnifStep W Λ₂) n x y :=
    mul_nonneg (div_nonneg (pow_nonneg hl2t n) (Nat.cast_nonneg _))
      (countableKernelPow_nonneg hK₂_nonneg n x y)
  have hsum1 : Summable fun i : ℕ ↦ ((Λ₁ * t) ^ i / i.factorial) * countableKernelPow K₁ i x y :=
    summable_mul_of_le_one_right (fun i ↦ div_nonneg (pow_nonneg hl1t i) (Nat.cast_nonneg _))
      (Real.summable_pow_div_factorial _) (countableKernelPow_nonneg hK₁_nonneg · x y)
      (countableKernelPow_le_one hK₁_nonneg hK₁_row · x y)
  have hsum2 : Summable fun n : ℕ ↦ ((Λ₂ * t) ^ n / n.factorial) *
      countableKernelPow (countableUnifStep W Λ₂) n x y :=
    summable_mul_of_le_one_right (fun n ↦ div_nonneg (pow_nonneg hl2t n) (Nat.cast_nonneg _))
      (Real.summable_pow_div_factorial _) (countableKernelPow_nonneg hK₂_nonneg · x y)
      (countableKernelPow_le_one hK₂_nonneg hK₂_row · x y)
  have hto := real_eq_of_ofReal_eq (tsum_nonneg hterm2)
    (mul_nonneg (Real.exp_pos _).le (tsum_nonneg hterm1)) (by
      rw [ENNReal.ofReal_tsum_of_nonneg hterm2 hsum2]
      have hbin (n : ℕ) : ENNReal.ofReal (((Λ₂ * t) ^ n / n.factorial) *
          countableKernelPow (countableUnifStep W Λ₂) n x y) =
          ∑ i ∈ Finset.range (n + 1), ENNReal.ofReal ((((Λ₂ - Λ₁) * t) ^ (n - i) /
            (n - i).factorial) * (((Λ₁ * t) ^ i / i.factorial) * countableKernelPow K₁ i x y)) := by
        rw [countableKernelPow_convex_comb hW₁ hW₂ n x y, Finset.mul_sum,
          ENNReal.ofReal_sum_of_nonneg]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hfac : ((n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ)) =
              (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
          have hi0 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
          have hni0 : ((n - i).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
          have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          have hch0 : (n.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hin).ne'
          have hp_mul : Λ₂ * t * p = Λ₁ * t := by dsimp [p]; field_simp [hW₂.pos.ne']
          have hq_mul : Λ₂ * t * q = (Λ₂ - Λ₁) * t := by dsimp [q, p]; field_simp [hW₂.pos.ne']
          have hdiv : (n.choose i : ℝ) / n.factorial =
              1 / ((i.factorial : ℝ) * (n - i).factorial) := by
            rw [← hfac]; field_simp [hi0, hni0, hn0, hch0]
          congr 1
          calc ((Λ₂ * t) ^ n / n.factorial) *
                ((n.choose i : ℝ) * q ^ (n - i) * p ^ i * countableKernelPow K₁ i x y)
              = (((Λ₂ * t) ^ (n - i) * q ^ (n - i)) * ((Λ₂ * t) ^ i * p ^ i) *
                  ((n.choose i : ℝ) / n.factorial)) * countableKernelPow K₁ i x y := by
                  rw [show (Λ₂ * t) ^ n = (Λ₂ * t) ^ (n - i) * (Λ₂ * t) ^ i by
                    rw [← pow_add, Nat.sub_add_cancel hin]]; ring
            _ = (((Λ₂ * t * q) ^ (n - i)) * ((Λ₂ * t * p) ^ i) *
                  (1 / ((i.factorial : ℝ) * ((n - i).factorial : ℝ)))) *
                  countableKernelPow K₁ i x y := by
                  rw [← mul_pow, ← mul_pow, hdiv]
            _ = (((Λ₂ - Λ₁) * t) ^ (n - i) / (n - i).factorial) *
                  (((Λ₁ * t) ^ i / i.factorial) * countableKernelPow K₁ i x y) := by
                  rw [hq_mul, hp_mul]; ring
        · intro i _
          exact mul_nonneg (div_nonneg (pow_nonneg hl2t n) (Nat.cast_nonneg _))
            (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _))
              (pow_nonneg hp _)) (countableKernelPow_nonneg hK₁_nonneg i x y))
      simp_rw [hbin]
      let G : ℕ → ℕ → ENNReal := fun n i ↦ ENNReal.ofReal
        ((((Λ₂ - Λ₁) * t) ^ (n - i) / (n - i).factorial) *
          (((Λ₁ * t) ^ i / i.factorial) * countableKernelPow K₁ i x y))
      have hre1 : (∑' n : ℕ, ∑ i ∈ Finset.range (n + 1), G n i) =
          ∑' k : ℕ, ∑ i ∈ Finset.range (k + 1), G (i + (k - i)) i := by
        refine tsum_congr fun k ↦ Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      change (∑' n : ℕ, ∑ i ∈ Finset.range (n + 1), G n i) = _
      rw [hre1, ← ennreal_tsum_nat_pair (fun i m ↦ G (i + m) i)]
      have hfac (i m : ℕ) : G (i + m) i =
          ENNReal.ofReal (((Λ₂ - Λ₁) * t) ^ m / m.factorial) *
            ENNReal.ofReal (((Λ₁ * t) ^ i / i.factorial) * countableKernelPow K₁ i x y) := by
        dsimp [G]
        rw [Nat.add_sub_cancel_left, ENNReal.ofReal_mul (div_nonneg (pow_nonneg hdt m)
          (Nat.cast_nonneg _))]
      simp_rw [hfac, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ div_nonneg (pow_nonneg hdt m)
            (Nat.cast_nonneg _)) (Real.summable_pow_div_factorial _), ← real_exp_eq_tsum,
        ← ENNReal.ofReal_tsum_of_nonneg hterm1 hsum1, ← ENNReal.ofReal_mul (Real.exp_pos _).le])
  rw [hto, ← mul_assoc, ← Real.exp_add, show -Λ₂ * t + (Λ₂ - Λ₁) * t = -Λ₁ * t by ring]

/-- Full clock-rate invariance for uniformized semigroups of a bounded-rate Markov generator. -/
theorem countableUnifSemigroup_clock_invariance [DecidableEq S]
    {W : S → S → ℝ} {Λ₁ Λ₂ : ℝ} (hW₁ : IsBoundedMarkovGenerator W Λ₁)
    (hW₂ : IsBoundedMarkovGenerator W Λ₂) {t : ℝ} (ht : 0 ≤ t) :
    countableUnifSemigroup W Λ₁ t = countableUnifSemigroup W Λ₂ t := by
  rcases le_total Λ₁ Λ₂ with h12 | h21
  · exact (countableUnifSemigroup_eq_of_le hW₁ hW₂ h12 ht).symm
  · exact countableUnifSemigroup_eq_of_le hW₂ hW₁ h21 ht

private lemma isCountableReverseDual_countableUnifStep
    [DecidableEq X] [DecidableEq Y] {Q : X → X → ℝ} {W : Y → Y → ℝ} {R : X → Y → ℝ} {Λ : ℝ}
    (hdual : IsCountableReverseDual Q W R) :
    IsCountableReverseDual (countableUnifStep Q Λ) (countableUnifStep W Λ) R := by
  have hsW (x : X) (y' : Y) (y : Y) : R x y * countableUnifStep W Λ y y' =
      (if y = y' then R x y' else 0) + Λ⁻¹ * (R x y * W y y') := by
    simp only [countableUnifStep_apply]; split_ifs with h <;> [subst h; skip] <;> ring
  have hsQ (x : X) (y' : Y) (x' : X) : countableUnifStep Q Λ x' x * R x' y' =
      (if x' = x then R x y' else 0) + Λ⁻¹ * (Q x' x * R x' y') := by
    simp only [countableUnifStep_apply]; split_ifs with h <;> [subst h; skip] <;> ring
  refine ⟨fun x y' ↦ ?_, fun x y' ↦ ?_, fun x y' ↦ ?_⟩
  · simp_rw [hsW x y']
    exact (summable_single_right y' (R x y')).add ((hdual.1 x y').mul_left Λ⁻¹)
  · simp_rw [hsQ x y']
    exact (summable_single_right x (R x y')).add ((hdual.2.1 x y').mul_left Λ⁻¹)
  · have hL : (∑' y, R x y * countableUnifStep W Λ y y') =
        R x y' + Λ⁻¹ * ∑' y, R x y * W y y' := by
      simp_rw [hsW x y']
      rw [(summable_single_right y' (R x y')).tsum_add ((hdual.1 x y').mul_left Λ⁻¹),
        tsum_single_right, tsum_mul_left]
    have hR : (∑' x', countableUnifStep Q Λ x' x * R x' y') =
        R x y' + Λ⁻¹ * ∑' x', Q x' x * R x' y' := by
      simp_rw [hsQ x y']
      rw [(summable_single_right x (R x y')).tsum_add ((hdual.2.1 x y').mul_left Λ⁻¹),
        tsum_single_right, tsum_mul_left]
    rw [hL, hR, hdual.2.2 x y']

private lemma isCountableReverseDual_countableKernelPow
    [DecidableEq X] [DecidableEq Y] {K_Q : X → X → ℝ} {K_W : Y → Y → ℝ} {R : X → Y → ℝ}
    (hKQ_nonneg : ∀ x x', 0 ≤ K_Q x x')
    (hKQ_row : ∀ x, Summable (K_Q x) ∧ ∑' x', K_Q x x' = 1)
    (hKQ_col : ∀ x, Summable fun x' ↦ K_Q x' x)
    (hKW_nonneg : ∀ y y', 0 ≤ K_W y y')
    (hKW_row : ∀ y, Summable (K_W y) ∧ ∑' y', K_W y y' = 1)
    (hR_prob : ∀ x, IsCountableProbDist (R x))
    (hdual : IsCountableReverseDual K_Q K_W R) :
    ∀ n : ℕ, IsCountableReverseDual (countableKernelPow K_Q n) (countableKernelPow K_W n) R
  | 0 => by
    have hsW (x : X) (y' : Y) (y : Y) : R x y * countableKernelPow K_W 0 y y' =
        if y = y' then R x y' else 0 := by
      simp only [countableKernelPow_zero]; split_ifs with h <;> simp_all
    have hsQ (x : X) (y' : Y) (x' : X) : countableKernelPow K_Q 0 x' x * R x' y' =
        if x' = x then R x y' else 0 := by
      simp only [countableKernelPow_zero]; split_ifs with h <;> simp_all
    refine ⟨fun x y' ↦ ?_, fun x y' ↦ ?_, fun x y' ↦ ?_⟩
    · simp_rw [hsW x y']; exact summable_single_right y' (R x y')
    · simp_rw [hsQ x y']; exact summable_single_right x (R x y')
    · simp_rw [hsW x y', hsQ x y', tsum_single_right]
  | n + 1 => by
    have ih := isCountableReverseDual_countableKernelPow hKQ_nonneg hKQ_row hKQ_col hKW_nonneg
      hKW_row hR_prob hdual n
    have hKWn_le (y y' : Y) := countableKernelPow_le_one hKW_nonneg hKW_row n y y'
    have hKQn_le (x'' x' : X) := countableKernelPow_le_one hKQ_nonneg hKQ_row n x'' x'
    have hR_sumW (x : X) (y' : Y) : Summable fun y ↦ R x y * countableKernelPow K_W n y y' :=
      ih.1 x y'
    have h_step_in (x x'' : X) (y' : Y) :
        ENNReal.ofReal (countableKernelPow K_Q (n + 1) x'' x * R x'' y') =
          ∑' x', ENNReal.ofReal ((countableKernelPow K_Q n x'' x' * R x'' y') * K_Q x' x) := by
      have hsi : Summable fun x' ↦ (countableKernelPow K_Q n x'' x' * R x'' y') * K_Q x' x :=
        summable_mul_of_le_one_left
          (fun x' ↦ mul_nonneg (countableKernelPow_nonneg hKQ_nonneg n x'' x') ((hR_prob x'').1 y'))
          (fun x' ↦ (mul_le_of_le_one_right (countableKernelPow_nonneg hKQ_nonneg n x'' x')
            ((hR_prob x'').le_one y')).trans (hKQn_le x'' x'))
          (hKQ_nonneg · x) (hKQ_col x)
      rw [countableKernelPow_succ, ← tsum_mul_right]
      have hc (x' : X) : (countableKernelPow K_Q n x'' x' * K_Q x' x) * R x'' y' =
          (countableKernelPow K_Q n x'' x' * R x'' y') * K_Q x' x := by ring
      simp_rw [hc]
      exact ENNReal.ofReal_tsum_of_nonneg (fun x' ↦ mul_nonneg (mul_nonneg
        (countableKernelPow_nonneg hKQ_nonneg n x'' x') ((hR_prob x'').1 y')) (hKQ_nonneg x' x)) hsi
    have h_enn_eq (x : X) (y' : Y) :
        (∑' x'', ENNReal.ofReal (countableKernelPow K_Q (n + 1) x'' x * R x'' y')) =
          ∑' z, ENNReal.ofReal (R x z * countableKernelPow K_W (n + 1) z y') := by
      simp_rw [h_step_in x _ y']
      rw [tsum_comm]
      have h1 (x' : X) :
          (∑' x'', ENNReal.ofReal ((countableKernelPow K_Q n x'' x' * R x'' y') * K_Q x' x)) =
            ENNReal.ofReal (K_Q x' x) *
              ∑' y, ENNReal.ofReal (R x' y * countableKernelPow K_W n y y') := by
        have hm (x'' : X) : ENNReal.ofReal ((countableKernelPow K_Q n x'' x' * R x'' y') *
            K_Q x' x) = ENNReal.ofReal (K_Q x' x) *
              ENNReal.ofReal (countableKernelPow K_Q n x'' x' * R x'' y') := by
          rw [mul_comm, ENNReal.ofReal_mul (hKQ_nonneg x' x)]
        simp_rw [hm, ENNReal.tsum_mul_left]
        congr 1
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun x'' ↦ mul_nonneg
            (countableKernelPow_nonneg hKQ_nonneg n x'' x') ((hR_prob x'').1 y')) (ih.2.1 x' y'),
          ← ih.2.2 x' y', ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg ((hR_prob x').1 y)
            (countableKernelPow_nonneg hKW_nonneg n y y')) (hR_sumW x' y')]
      simp_rw [h1]
      have h2 (x' : X) : ENNReal.ofReal (K_Q x' x) *
          (∑' y, ENNReal.ofReal (R x' y * countableKernelPow K_W n y y')) =
          ∑' y, ENNReal.ofReal (K_Q x' x * R x' y) *
            ENNReal.ofReal (countableKernelPow K_W n y y') := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun y ↦ ?_
        rw [← ENNReal.ofReal_mul (hKQ_nonneg x' x),
          ← ENNReal.ofReal_mul (mul_nonneg (hKQ_nonneg x' x) ((hR_prob x').1 y)), mul_assoc]
      simp_rw [h2]; rw [tsum_comm]
      have h3 (y : Y) : (∑' x', ENNReal.ofReal (K_Q x' x * R x' y) *
          ENNReal.ofReal (countableKernelPow K_W n y y')) =
          (∑' z, ENNReal.ofReal (R x z * K_W z y)) *
            ENNReal.ofReal (countableKernelPow K_W n y y') := by
        rw [ENNReal.tsum_mul_right]
        congr 1
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun x' ↦ mul_nonneg (hKQ_nonneg x' x)
            ((hR_prob x').1 y)) (hdual.2.1 x y), ← hdual.2.2 x y,
          ENNReal.ofReal_tsum_of_nonneg (fun z ↦ mul_nonneg ((hR_prob x).1 z)
            (hKW_nonneg z y)) (hdual.1 x y)]
      simp_rw [h3]
      have h4 (y : Y) : (∑' z, ENNReal.ofReal (R x z * K_W z y)) *
          ENNReal.ofReal (countableKernelPow K_W n y y') =
          ∑' z, ENNReal.ofReal (R x z) *
            ENNReal.ofReal (K_W z y * countableKernelPow K_W n y y') := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun z ↦ ?_
        rw [ENNReal.ofReal_mul ((hR_prob x).1 z), ENNReal.ofReal_mul (hKW_nonneg z y), mul_assoc]
      simp_rw [h4]; rw [tsum_comm]
      refine tsum_congr fun z ↦ ?_
      have hKW_s := summable_mul_of_le_one_right (hKW_nonneg z) (hKW_row z).1
        (countableKernelPow_nonneg hKW_nonneg n · y') (hKWn_le · y')
      rw [ENNReal.tsum_mul_left, countableKernelPow_succ_left hKW_nonneg hKW_row n z y',
        ← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg (hKW_nonneg z y)
          (countableKernelPow_nonneg hKW_nonneg n y y')) hKW_s,
        ← ENNReal.ofReal_mul ((hR_prob x).1 z)]
    have hsum_L (x : X) (y' : Y) :
        Summable fun z ↦ R x z * countableKernelPow K_W (n + 1) z y' :=
      summable_mul_of_le_one_right (hR_prob x).1 (hR_prob x).2.1
        (countableKernelPow_nonneg hKW_nonneg (n + 1) · y')
        (countableKernelPow_le_one hKW_nonneg hKW_row (n + 1) · y')
    have hsum_R (x : X) (y' : Y) :
        Summable fun x'' ↦ countableKernelPow K_Q (n + 1) x'' x * R x'' y' :=
      summable_of_ennreal_tsum_ne_top (fun x'' ↦ mul_nonneg
        (countableKernelPow_nonneg hKQ_nonneg (n + 1) x'' x) ((hR_prob x'').1 y')) (by
          rw [h_enn_eq x y', ← ENNReal.ofReal_tsum_of_nonneg (fun z ↦ mul_nonneg ((hR_prob x).1 z)
            (countableKernelPow_nonneg hKW_nonneg (n + 1) z y')) (hsum_L x y')]
          exact ENNReal.ofReal_ne_top)
    refine ⟨hsum_L, hsum_R, fun x y' ↦ real_eq_of_ofReal_eq
      (tsum_nonneg fun z ↦ mul_nonneg ((hR_prob x).1 z)
        (countableKernelPow_nonneg hKW_nonneg (n + 1) z y'))
      (tsum_nonneg fun x'' ↦ mul_nonneg
        (countableKernelPow_nonneg hKQ_nonneg (n + 1) x'' x) ((hR_prob x'').1 y')) (by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun z ↦ mul_nonneg ((hR_prob x).1 z)
            (countableKernelPow_nonneg hKW_nonneg (n + 1) z y')) (hsum_L x y'),
          ENNReal.ofReal_tsum_of_nonneg (fun x'' ↦ mul_nonneg
            (countableKernelPow_nonneg hKQ_nonneg (n + 1) x'' x) ((hR_prob x'').1 y'))
            (hsum_R x y'), h_enn_eq x y'])⟩

/-- Lifting termwise discrete-time kernel identities to uniformized continuous-time semigroups
via nonnegative `ENNReal` Tonelli exchange. -/
theorem tsum_countableUnifSemigroup_eq [DecidableEq Y]
    {Q : X → X → ℝ} {W : Y → Y → ℝ} {Λ t : ℝ}
    (hQ : IsBoundedMarkovGenerator Q Λ) (hW : IsBoundedMarkovGenerator W Λ) (ht : 0 ≤ t)
    {a : Y → ℝ} (ha : IsCountableProbDist a) {b : X → ℝ} (hb0 : ∀ x', 0 ≤ b x')
    {k : ℕ → X → ℝ} (hk0 : ∀ n x', 0 ≤ k n x') (hk1 : ∀ n x', k n x' ≤ 1)
    {p : X → ℝ} (hp0 : ∀ x', 0 ≤ p x')
    (hp_def : ∀ x', p x' = Real.exp (-Λ * t) *
      ∑' n : ℕ, ((Λ * t) ^ n / n.factorial) * k n x')
    (y' : Y)
    (hpow : ∀ n : ℕ, Summable (fun x' ↦ k n x' * b x') ∧
      (∑' y, a y * countableKernelPow (countableUnifStep W Λ) n y y') = ∑' x', k n x' * b x') :
    (∑' y, a y * countableUnifSemigroup W Λ t y y') = (∑' x', p x' * b x') ∧
      Summable fun x' ↦ p x' * b x' := by
  have hlt : 0 ≤ Λ * t := mul_nonneg hQ.pos.le ht
  have hPW_fam := (isCountableTransitionSemigroup_countableUnifSemigroup hW).toFamily
  have hKW_nonneg := countableUnifStep_nonneg hW
  have hKW_row : ∀ y, Summable (countableUnifStep W Λ y) ∧ ∑' z, countableUnifStep W Λ y z = 1 :=
    fun y ↦ ⟨countableUnifStep_summable hW y, countableUnifStep_tsum_eq_one hW y⟩
  have hsum_L := summable_mul_of_le_one_right ha.1 ha.2.1 (hPW_fam.nonneg ht · y')
    (hPW_fam.le_one ht · y')
  have henn : ENNReal.ofReal (∑' y, a y * countableUnifSemigroup W Λ t y y') =
      ∑' x', ENNReal.ofReal (p x' * b x') := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg (ha.1 y) (hPW_fam.nonneg ht y y')) hsum_L]
    have hW_term (y : Y) : ENNReal.ofReal (a y * countableUnifSemigroup W Λ t y y') =
        ENNReal.ofReal (Real.exp (-Λ * t)) * ∑' n : ℕ, ENNReal.ofReal (((Λ * t) ^ n / n.factorial) *
          (a y * countableKernelPow (countableUnifStep W Λ) n y y')) := by
      have hsn := summable_mul_of_le_one_right
        (fun n : ℕ ↦ div_nonneg (pow_nonneg hlt n) (Nat.cast_nonneg _))
        (Real.summable_pow_div_factorial _)
        (countableKernelPow_nonneg hKW_nonneg · y y')
        (countableKernelPow_le_one hKW_nonneg hKW_row · y y')
      rw [countableUnifSemigroup_apply, ← mul_assoc, mul_comm (a y) (Real.exp (-Λ * t)),
        mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le, ← tsum_mul_left,
        ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (ha.1 y) (mul_nonneg
          (div_nonneg (pow_nonneg hlt n) (Nat.cast_nonneg _))
          (countableKernelPow_nonneg hKW_nonneg n y y'))) (hsn.mul_left _)]
      congr 1; exact tsum_congr fun n ↦ by congr 1; ring
    simp_rw [hW_term, ENNReal.tsum_mul_left]; rw [tsum_comm]
    have hsw (n : ℕ) : (∑' y, ENNReal.ofReal (((Λ * t) ^ n / n.factorial) *
        (a y * countableKernelPow (countableUnifStep W Λ) n y y'))) =
        ∑' x', ENNReal.ofReal (((Λ * t) ^ n / n.factorial) * (k n x' * b x')) := by
      have hsy := summable_mul_of_le_one_right ha.1 ha.2.1
        (countableKernelPow_nonneg hKW_nonneg n · y')
        (countableKernelPow_le_one hKW_nonneg hKW_row n · y')
      simp_rw [ENNReal.ofReal_mul (div_nonneg (pow_nonneg hlt n) (Nat.cast_nonneg _)),
        ENNReal.tsum_mul_left]
      congr 1
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg (ha.1 y)
          (countableKernelPow_nonneg hKW_nonneg n y y')) hsy,
        ← ENNReal.ofReal_tsum_of_nonneg (fun x' ↦ mul_nonneg (hk0 n x') (hb0 x'))
          (hpow n).1, (hpow n).2]
    simp_rw [hsw]; rw [tsum_comm, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x' ↦ ?_
    have hsn := summable_mul_of_le_one_right
      (fun n : ℕ ↦ div_nonneg (pow_nonneg hlt n) (Nat.cast_nonneg _))
      (Real.summable_pow_div_factorial _) (hk0 · x') (hk1 · x')
    rw [ENNReal.ofReal_mul (hp0 x'), hp_def x', ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (div_nonneg (pow_nonneg hlt n)
        (Nat.cast_nonneg _)) (hk0 n x')) hsn, mul_assoc]
    congr 1
    have hsplit (n : ℕ) : ENNReal.ofReal ((Λ * t) ^ n / n.factorial * (k n x' * b x')) =
        ENNReal.ofReal ((Λ * t) ^ n / n.factorial * k n x') * ENNReal.ofReal (b x') := by
      rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (div_nonneg (pow_nonneg hlt n)
        (Nat.cast_nonneg _)) (hk0 n x'))]
    simp_rw [hsplit]
    exact ENNReal.tsum_mul_right
  have hsum_R := summable_of_ennreal_tsum_ne_top (fun x' ↦ mul_nonneg (hp0 x') (hb0 x'))
    (by rw [← henn]; exact ENNReal.ofReal_ne_top)
  exact ⟨real_eq_of_ofReal_eq (tsum_nonneg fun y ↦ mul_nonneg (ha.1 y) (hPW_fam.nonneg ht y y'))
    (tsum_nonneg fun x' ↦ mul_nonneg (hp0 x') (hb0 x')) (by
      rw [henn, ← ENNReal.ofReal_tsum_of_nonneg (fun x' ↦ mul_nonneg (hp0 x') (hb0 x')) hsum_R]),
    hsum_R⟩

private lemma summable_abs_col_of_isCountableReverseDual
    {Q : X → X → ℝ} {W : Y → Y → ℝ} {R : X → Y → ℝ} {Λ_Q Λ_W : ℝ}
    (hQ : IsBoundedMarkovGenerator Q Λ_Q) (hW : IsBoundedMarkovGenerator W Λ_W)
    (hR_prob : ∀ x, IsCountableProbDist (R x)) (hdual : IsCountableReverseDual Q W R) :
    ∀ x, Summable fun x' ↦ |Q x' x| := by
  classical
  let Λ := max Λ_Q Λ_W
  have hQ' := hQ.mono (le_max_left Λ_Q Λ_W)
  have hW' := hW.mono (le_max_right Λ_Q Λ_W)
  let K_Q := countableUnifStep Q Λ
  let K_W := countableUnifStep W Λ
  have hKQ_nonneg := countableUnifStep_nonneg hQ'
  have hKW_nonneg := countableUnifStep_nonneg hW'
  have hK_dual : IsCountableReverseDual K_Q K_W R :=
    isCountableReverseDual_countableUnifStep hdual
  intro x
  have hKW_col_one (y : Y) : (∑' y', ENNReal.ofReal (K_W y y')) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (hKW_nonneg y) (countableUnifStep_summable hW' y),
      countableUnifStep_tsum_eq_one hW' y, ENNReal.ofReal_one]
  have hR_one (x' : X) : (∑' y', ENNReal.ofReal (R x' y')) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (hR_prob x').1 (hR_prob x').2.1,
      (hR_prob x').2.2, ENNReal.ofReal_one]
  have henn : (∑' x', ENNReal.ofReal (K_Q x' x)) = 1 := by
    have hL (x' : X) : ENNReal.ofReal (K_Q x' x) =
        ∑' y', ENNReal.ofReal (K_Q x' x * R x' y') := by
      have hm (y' : Y) : ENNReal.ofReal (K_Q x' x * R x' y') =
          ENNReal.ofReal (K_Q x' x) * ENNReal.ofReal (R x' y') :=
        ENNReal.ofReal_mul (hKQ_nonneg x' x)
      simp_rw [hm, ENNReal.tsum_mul_left, hR_one x', mul_one]
    have hR (y : Y) : ENNReal.ofReal (R x y) =
        ∑' y', ENNReal.ofReal (R x y * K_W y y') := by
      have hm (y' : Y) : ENNReal.ofReal (R x y * K_W y y') =
          ENNReal.ofReal (R x y) * ENNReal.ofReal (K_W y y') :=
        ENNReal.ofReal_mul ((hR_prob x).1 y)
      simp_rw [hm, ENNReal.tsum_mul_left, hKW_col_one y, mul_one]
    calc (∑' x', ENNReal.ofReal (K_Q x' x))
        = ∑' x', ∑' y', ENNReal.ofReal (K_Q x' x * R x' y') := tsum_congr hL
      _ = ∑' y', ∑' x', ENNReal.ofReal (K_Q x' x * R x' y') := tsum_comm
      _ = ∑' y', ENNReal.ofReal (∑' x', K_Q x' x * R x' y') := by
          refine tsum_congr fun y' ↦ ?_
          exact (ENNReal.ofReal_tsum_of_nonneg
            (fun x' ↦ mul_nonneg (hKQ_nonneg x' x) ((hR_prob x').1 y'))
            (hK_dual.2.1 x y')).symm
      _ = ∑' y', ENNReal.ofReal (∑' y, R x y * K_W y y') := by
          refine tsum_congr fun y' ↦ ?_
          rw [hK_dual.2.2 x y']
      _ = ∑' y', ∑' y, ENNReal.ofReal (R x y * K_W y y') := by
          refine tsum_congr fun y' ↦ ?_
          exact ENNReal.ofReal_tsum_of_nonneg
            (fun y ↦ mul_nonneg ((hR_prob x).1 y) (hKW_nonneg y y'))
            (hK_dual.1 x y')
      _ = ∑' y, ∑' y', ENNReal.ofReal (R x y * K_W y y') := tsum_comm
      _ = ∑' y, ENNReal.ofReal (R x y) := tsum_congr fun y ↦ (hR y).symm
      _ = 1 := hR_one x
  have hKQ_col : Summable fun x' ↦ K_Q x' x :=
    summable_of_ennreal_tsum_ne_top (fun x' ↦ hKQ_nonneg x' x)
      (by rw [henn]; exact ENNReal.one_ne_top)
  refine ((hKQ_col.mul_left Λ).add (summable_single_right x (|Q x x| - Λ * K_Q x x))).congr
    fun x' ↦ ?_
  by_cases hxx : x' = x
  · subst hxx; simp only [↓reduceIte]; ring
  · simp only [hxx, ↓reduceIte, add_zero]
    have hK_off : K_Q x' x = Λ⁻¹ * Q x' x := by
      simp [K_Q, countableUnifStep_apply, hxx]
    rw [hK_off, mul_inv_cancel_left₀ hQ'.pos.ne', abs_of_nonneg (hQ.offDiag_nonneg hxx)]

/-- Bounded-rate uniformized measure evolution under reverse duality (`\eref{measure1}`): when
`Q` and `W` are bounded-rate Markov generators, each `R x` is a countable probability
distribution, and `R W = Qᵀ R`, evolving `R x` under the uniformized semigroup of `W` produces the
convergent `P_Q`-mixture of initial measures `R x'`. -/
theorem theo_measure1_countable_unif [DecidableEq X] [DecidableEq Y]
    {Q : X → X → ℝ} {W : Y → Y → ℝ} {R : X → Y → ℝ} {Λ_Q Λ_W : ℝ}
    (hQ : IsBoundedMarkovGenerator Q Λ_Q) (hW : IsBoundedMarkovGenerator W Λ_W)
    (hR_prob : ∀ x, IsCountableProbDist (R x))
    (hdual : IsCountableReverseDual Q W R) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    (∀ y', countableEvolveMeasure (countableUnifSemigroup W Λ_W) t (R x) y' =
      ∑' x', countableUnifSemigroup Q Λ_Q t x' x * R x' y') ∧
    (∀ y', Summable fun x' ↦ countableUnifSemigroup Q Λ_Q t x' x * R x' y') ∧
    IsCountableProbDist (countableEvolveMeasure (countableUnifSemigroup W Λ_W) t (R x)) := by
  have hQcol := summable_abs_col_of_isCountableReverseDual hQ hW hR_prob hdual
  let Λ := max Λ_Q Λ_W
  have hQ' := hQ.mono (le_max_left Λ_Q Λ_W)
  have hW' := hW.mono (le_max_right Λ_Q Λ_W)
  have hPQ_eq := countableUnifSemigroup_clock_invariance hQ hQ' ht
  have hPW_eq := countableUnifSemigroup_clock_invariance hW hW' ht
  have hPW_fam := (isCountableTransitionSemigroup_countableUnifSemigroup hW).toFamily
  have hPQ'_fam := (isCountableTransitionSemigroup_countableUnifSemigroup hQ').toFamily
  let K_Q := countableUnifStep Q Λ
  let K_W := countableUnifStep W Λ
  have hKQ_nonneg := countableUnifStep_nonneg hQ'
  have hKQ_row : ∀ a, Summable (K_Q a) ∧ ∑' b, K_Q a b = 1 :=
    fun a ↦ ⟨countableUnifStep_summable hQ' a, countableUnifStep_tsum_eq_one hQ' a⟩
  have hKQ_col (a : X) : Summable fun a' ↦ K_Q a' a :=
    (summable_single_right a 1).add ((hQcol a).of_abs.mul_left Λ⁻¹)
  have hKW_nonneg := countableUnifStep_nonneg hW'
  have hKW_row : ∀ a, Summable (K_W a) ∧ ∑' b, K_W a b = 1 :=
    fun a ↦ ⟨countableUnifStep_summable hW' a, countableUnifStep_tsum_eq_one hW' a⟩
  have hK_pow := isCountableReverseDual_countableKernelPow hKQ_nonneg hKQ_row hKQ_col hKW_nonneg
    hKW_row hR_prob (isCountableReverseDual_countableUnifStep hdual)
  have hcomm (y' : Y) := tsum_countableUnifSemigroup_eq hQ' hW' ht (hR_prob x)
    (fun x' ↦ (hR_prob x').1 y')
    (fun n x' ↦ countableKernelPow_nonneg hKQ_nonneg n x' x)
    (fun n x' ↦ countableKernelPow_le_one hKQ_nonneg hKQ_row n x' x)
    (fun x' ↦ hPQ'_fam.nonneg ht x' x) (fun x' ↦ countableUnifSemigroup_apply Q Λ t x' x) y'
    (fun n ↦ ⟨(hK_pow n).2.1 x y', (hK_pow n).2.2 x y'⟩)
  exact ⟨fun y' ↦ by simpa [countableEvolveMeasure_apply, hPW_eq, hPQ_eq] using (hcomm y').1,
    fun y' ↦ by simpa [hPQ_eq] using (hcomm y').2,
    isCountableProbDist_countableEvolveMeasure hPW_fam ht (hR_prob x)⟩

end UniformizedGenerators

end Papers.arxiv_2211_02844
