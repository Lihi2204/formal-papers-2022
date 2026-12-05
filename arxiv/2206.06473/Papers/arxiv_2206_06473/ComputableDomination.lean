module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Neth, "A Dilemma for Solomonoff
   Prediction", arXiv:2206.06473, https://arxiv.org/abs/2206.06473, DOI:
   https://doi.org/10.1017/psa.2022.72. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06473.MergingAndPolarization
public import Papers.arxiv_2206_06473.SolomonoffPrior


/-!
# Computable Pre-Measure Domination and Convergence of Solomonoff Priors

This module formalizes computable pre-measure domination and Blackwell–Dubin convergence of
normalized Solomonoff priors from Section 3 of Sven Neth, *"A Dilemma for Solomonoff Prediction"*
(`arXiv:2206.06473v1`):

- **Effective rational sub-partition machine**: constructs a monotone machine `intervalMachine`
  from any computable rational approximation `g : List Bool → ℕ → ℚ` by subdividing `[0, 1]` into
  strictly positive rational intervals `(approxLeft g x, approxLeft g x + approxWeight g x)` and
  emitting `x` whenever a dyadic interval `(dyadicLeft ρ, dyadicLeft ρ + 2^{-|ρ|})` lies strictly
  inside.
- **Computable pre-measure domination**: proves `solomonoffSemimeasure_dominates_computable`
  ($\exists c > 0, \forall x, c p(x) \le \lambda_U(x)$),
  `normalizedSolomonoffPrior_dominates_computable`
  ($\exists c > 0, \forall x, c p(x) \le \Lambda_U(x)$), and absolute continuity
  `absolutelyContinuous_normalizedSolomonoffMeasure_of_computable` ($P \ll \Lambda_U$ for every
  computable probability measure $P$).
- **Blackwell–Dubin convergence of Solomonoff priors**: proves almost-sure merging of
  $\Lambda_U(\cdot \mid E_n)$ with any open-minded computable data-generating process $P$
  (`blackwell_dubin_merging_computable_normalizedSolomonoffMeasure`), $P$-almost-sure merging of
  $\Lambda_U(\cdot \mid E_n)$ and $\Lambda_{U'}(\cdot \mid E_n)$ on every open-minded computable
  process (`blackwell_dubin_merging_normalizedSolomonoffMeasure_ae_computable`), $\Lambda_U$-a.s.
  merging under $\Lambda_U \ll \Lambda_{U'}$ / cylinder domination, and deterministic merging along
  every computable sequence $\omega$
  (`tendsto_totalVariationDist_normalizedSolomonoffMeasure_of_computable`).

## Main declarations

- Domination of computable pre-measures and absolute continuity $P \ll \Lambda_U$:
  `Papers.arxiv_2206_06473.solomonoffSemimeasure_dominates_computable`,
  `Papers.arxiv_2206_06473.normalizedSolomonoffPrior_dominates_computable`,
  `Papers.arxiv_2206_06473.absolutelyContinuous_normalizedSolomonoffMeasure_of_computable`,
  and
`Papers.arxiv_2206_06473.absolutelyContinuous_normalizedSolomonoffMeasure_of_computable_measure`.
- `Papers.arxiv_2206_06473.isOpenMindedMeasure_normalizedSolomonoffMeasure`,
  `Papers.arxiv_2206_06473.blackwell_dubin_merging_computable_normalizedSolomonoffMeasure`,
  `Papers.arxiv_2206_06473.blackwell_dubin_merging_normalizedSolomonoffMeasure_ae_computable`,
  `Papers.arxiv_2206_06473.blackwell_dubin_merging_normalizedSolomonoffMeasure`,
  `Papers.arxiv_2206_06473.blackwell_dubin_merging_normalizedSolomonoffMeasure_mutual`,
  `Papers.arxiv_2206_06473.blackwell_dubin_merging_normalizedSolomonoffMeasure_of_domination`,
  `Papers.arxiv_2206_06473.tendsto_totalVariationDist_normalizedSolomonoffMeasure_of_computable`:
  Blackwell–Dubin convergence of normalized Solomonoff priors.
- `Papers.arxiv_2206_06473.IsPositiveSemimeasure`,
  `Papers.arxiv_2206_06473.normalizeSemimeasure`,
  `Papers.arxiv_2206_06473.isPreMeasure_normalizeSemimeasure`,
  `Papers.arxiv_2206_06473.not_domination_and_not_ac_normalizeSemimeasure`:
  semimeasure normalization operator and counterexample showing semimeasure domination does not
  imply normalized cylinder domination or absolute continuity.

## Source correspondence

- `solomonoff-dilemma-final.tex` (`arXiv:2206.06473v1`):
  - Section 3, Theorem 1 & Solomonoff merging (`solomonoff-dilemma-final.tex:195-210`):
    `blackwell_dubin_merging_normalizedSolomonoffMeasure`,
    `blackwell_dubin_merging_normalizedSolomonoffMeasure_of_domination`,
    `blackwell_dubin_merging_normalizedSolomonoffMeasure_ae_computable`,
    `not_domination_and_not_ac_normalizeSemimeasure`.
  - Section 3, universal pattern detector (`solomonoff-dilemma-final.tex:212-213`):
    `solomonoffSemimeasure_dominates_computable`,
    `normalizedSolomonoffPrior_dominates_computable`,
    `absolutelyContinuous_normalizedSolomonoffMeasure_of_computable`,
    `blackwell_dubin_merging_computable_normalizedSolomonoffMeasure`.

## Formalization notes

- Section 3, asymptotic equivalence of normalized Solomonoff priors
  (`solomonoff-dilemma-final.tex:204-210` of `arXiv:2206.06473v1`): the text infers that any
  two normalized Solomonoff priors $\Lambda_U$ and $\Lambda_{U'}$ are mutually absolutely
  continuous ($\Lambda_U \ll \Lambda_{U'}$) directly from unnormalized semimeasure domination
  $\lambda_U(x) \ge c \lambda_{U'}(x)$. Recursive normalization via Equation (3)
  `\eqref{normsolprior}` does not preserve cylinder domination or absolute continuity in general
  (Wood, Sunehag, and Hutter 2013, Section 4, Theorem 4 & Corollary 1; Sterkenburg 2018, pp. 72
  & 200), as witnessed by `not_domination_and_not_ac_normalizeSemimeasure`. Consequently,
  `blackwell_dubin_merging_normalizedSolomonoffMeasure` carries the explicit hypothesis
  `normalizedSolomonoffMeasure hU ≪ normalizedSolomonoffMeasure hU'`, while unconditional
  merging holds $P$-almost surely on every open-minded computable process $P$
  (`blackwell_dubin_merging_normalizedSolomonoffMeasure_ae_computable`) and along every
  computable sequence (`tendsto_totalVariationDist_normalizedSolomonoffMeasure_of_computable`).
-/

public section

namespace Papers.arxiv_2206_06473

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Effective Rational Sub-Partition Machine -/

section IntervalSubPartition

private lemma computable_ratMax : Computable₂ (max : ℚ → ℚ → ℚ) := by
  classical
  exact Computable₂.mk <| (Computable.cond Computability.computablePred_rat_le.decide
    Computable.snd Computable.fst).of_eq fun p ↦ by
    rw [max_def]; by_cases h : p.1 ≤ p.2 <;> simp [h]

private lemma list_foldl_eq_nat_rec {α β : Type*} [Inhabited α] (f : β → α → β) (init : β)
    (l : List α) :
    l.foldl f init = Nat.rec (motive := fun _ ↦ β) init (fun i acc ↦ f acc (l.getD i default))
      l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, ih]
    dsimp only
    have hrec : ∀ k ≤ xs.length,
        Nat.rec (motive := fun _ ↦ β) init (fun i acc ↦ f acc ((xs ++ [a]).getD i default)) k =
          Nat.rec (motive := fun _ ↦ β) init (fun i acc ↦ f acc (xs.getD i default)) k := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ihk =>
        dsimp only; rw [ihk (Nat.le_of_succ_le hk)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (Nat.lt_of_succ_le hk)]
    rw [hrec xs.length le_rfl]; simp [List.getD_eq_getElem?_getD]

private lemma computable_list_foldl {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited α]
    {f : β → α → β} (hf : Computable₂ f) (init : β) :
    Computable (fun l : List α ↦ l.foldl f init) :=
  (Computable.nat_rec Primrec.list_length.to_comp (Computable.const init)
    (hf.comp (Computable.snd.comp Computable.snd)
      ((Primrec.list_getD default).to_comp.comp Computable.fst
        (Computable.fst.comp Computable.snd))).to₂).of_eq fun l ↦
    (list_foldl_eq_nat_rec f init l).symm

private def approxStep (g : List Bool → ℕ → ℚ)
    (st : List Bool × ℚ × ℚ) (b : Bool) : List Bool × ℚ × ℚ :=
  let eps : ℚ := (2 : ℚ)⁻¹ ^ (st.1.length + 4) * st.2.1
  let a0 : ℚ := max 0 (g (st.1 ++ [false]) eps.den)
  let a1 : ℚ := max 0 (g (st.1 ++ [true]) eps.den)
  let denom : ℚ := a0 + a1 + 2 * eps
  let q0 : ℚ := st.2.1 * ((a0 + eps) / denom)
  let q1 : ℚ := st.2.1 * ((a1 + eps) / denom)
  (st.1 ++ [b], bif b then q1 else q0, bif b then st.2.2 + q0 else st.2.2)

private lemma computable_approxStep {g : List Bool → ℕ → ℚ} (hg : Computable₂ g) :
    Computable₂ (approxStep g) := by
  have hpow0 : Computable (fun n : ℕ ↦ (2 : ℚ)⁻¹ ^ (n + 4)) :=
    Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
      ((Primrec.nat_add.comp Primrec.id (Primrec.const 4)).to_comp)
  generalize hg_eq : g = gFn at hg ⊢
  generalize hpow_eq : (fun n : ℕ ↦ (2 : ℚ)⁻¹ ^ (n + 4)) = powFn at hpow0 ⊢
  let P := (List Bool × ℚ × ℚ) × Bool
  have hpref : Computable (fun p : P ↦ p.1.1) := Computable.fst.comp Computable.fst
  have hqv : Computable (fun p : P ↦ p.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hfv : Computable (fun p : P ↦ p.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have heps : Computable (fun p : P ↦ powFn p.1.1.length * p.1.2.1) :=
    Computability.computable_rat_mul.comp (hpow0.comp (Primrec.list_length.to_comp.comp hpref)) hqv
  have hk : Computable (fun p : P ↦ (powFn p.1.1.length * p.1.2.1).den) :=
    Computability.computable_rat_den.comp heps
  have ha0 := computable_ratMax.comp (Computable.const 0)
    (hg.comp ((Primrec.list_append.comp Primrec.id (Primrec.const [false])).to_comp.comp hpref) hk)
  have ha1 := computable_ratMax.comp (Computable.const 0)
    (hg.comp ((Primrec.list_append.comp Primrec.id (Primrec.const [true])).to_comp.comp hpref) hk)
  have hdenom :=
    Computability.computable_rat_add.comp (Computability.computable_rat_add.comp ha0 ha1)
      (Computability.computable_rat_mul.comp (Computable.const 2) heps)
  have hq0 := Computability.computable_rat_mul.comp hqv
    (Computability.computable_rat_div.comp (Computability.computable_rat_add.comp ha0 heps) hdenom)
  have hq1 := Computability.computable_rat_mul.comp hqv
    (Computability.computable_rat_div.comp (Computability.computable_rat_add.comp ha1 heps) hdenom)
  have hnewPref : Computable (fun p : P ↦ p.1.1 ++ [p.2]) :=
    (Primrec.list_append.comp Primrec.fst
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to_comp.comp
      (hpref.pair Computable.snd)
  refine Computable₂.mk <| (hnewPref.pair
    ((Computable.cond Computable.snd hq1 hq0).pair
      (Computable.cond Computable.snd (Computability.computable_rat_add.comp hfv hq0) hfv))).of_eq
    fun ⟨⟨pref, qv, fv⟩, b⟩ ↦ ?_
  dsimp only [approxStep, id_eq]; rw [← hpow_eq, ← hg_eq]

private def approxState (g : List Bool → ℕ → ℚ) (x : List Bool) : List Bool × ℚ × ℚ :=
  x.foldl (approxStep g) ([], 1, 0)

private lemma approxState_fst (g : List Bool → ℕ → ℚ) (x : List Bool) :
    (approxState g x).1 = x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    dsimp only [approxState] at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; dsimp only [approxStep]; rw [ih]

private def approxWeight (g : List Bool → ℕ → ℚ) (x : List Bool) : ℚ := (approxState g x).2.1
private def approxLeft (g : List Bool → ℕ → ℚ) (x : List Bool) : ℚ := (approxState g x).2.2

private lemma computable_approxWeight {g : List Bool → ℕ → ℚ} (hg : Computable₂ g) :
    Computable (approxWeight g) :=
  (Computable.fst.comp Computable.snd).comp
    (computable_list_foldl (computable_approxStep hg) ([], 1, 0))

private lemma computable_approxLeft {g : List Bool → ℕ → ℚ} (hg : Computable₂ g) :
    Computable (approxLeft g) :=
  (Computable.snd.comp Computable.snd).comp
    (computable_list_foldl (computable_approxStep hg) ([], 1, 0))

private lemma approxWeight_append (g : List Bool → ℕ → ℚ) (x : List Bool) (b : Bool) :
    let eps : ℚ := (2 : ℚ)⁻¹ ^ (x.length + 4) * approxWeight g x
    let a0 : ℚ := max 0 (g (x ++ [false]) eps.den)
    let a1 : ℚ := max 0 (g (x ++ [true]) eps.den)
    approxWeight g (x ++ [b]) =
      approxWeight g x * (((bif b then a1 else a0) + eps) / (a0 + a1 + 2 * eps)) := by
  have hfst : (x.foldl (approxStep g) ([], 1, 0)).1 = x := approxState_fst g x
  dsimp only [approxWeight, approxState]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [approxStep]; rw [hfst]; cases b <;> rfl

private lemma approxLeft_append_false (g : List Bool → ℕ → ℚ) (x : List Bool) :
    approxLeft g (x ++ [false]) = approxLeft g x := by
  dsimp only [approxLeft, approxState]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl

private lemma approxLeft_append_true (g : List Bool → ℕ → ℚ) (x : List Bool) :
    approxLeft g (x ++ [true]) = approxLeft g x + approxWeight g (x ++ [false]) := by
  dsimp only [approxLeft, approxWeight, approxState]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_append, List.foldl_cons,
    List.foldl_nil]; rfl

private lemma approxWeight_pos (g : List Bool → ℕ → ℚ) (x : List Bool) : 0 < approxWeight g x := by
  induction x using List.reverseRecOn with
  | nil => exact zero_lt_one
  | append_singleton xs b ih =>
    rw [approxWeight_append g xs b]
    set eps : ℚ := (2 : ℚ)⁻¹ ^ (xs.length + 4) * approxWeight g xs
    have heps : 0 < eps := by positivity
    have ha0 : 0 ≤ max 0 (g (xs ++ [false]) eps.den) := le_max_left 0 _
    have ha1 : 0 ≤ max 0 (g (xs ++ [true]) eps.den) := le_max_left 0 _
    cases b <;> exact mul_pos ih (div_pos (by simp; linarith) (by linarith))

private lemma approxWeight_add_children (g : List Bool → ℕ → ℚ) (x : List Bool) :
    approxWeight g (x ++ [false]) + approxWeight g (x ++ [true]) = approxWeight g x := by
  rw [approxWeight_append g x false, approxWeight_append g x true]
  simp only [Bool.cond_true, Bool.cond_false]
  set eps : ℚ := (2 : ℚ)⁻¹ ^ (x.length + 4) * approxWeight g x
  have heps : 0 < eps := mul_pos (by positivity) (approxWeight_pos g x)
  have ha0 : 0 ≤ max 0 (g (x ++ [false]) eps.den) := le_max_left 0 _
  have ha1 : 0 ≤ max 0 (g (x ++ [true]) eps.den) := le_max_left 0 _
  have hden : max 0 (g (x ++ [false]) eps.den) + max 0 (g (x ++ [true]) eps.den) +
      2 * eps ≠ 0 := by linarith
  rw [← mul_add, ← add_div]
  have hnum : (max 0 (g (x ++ [false]) eps.den) + eps) +
      (max 0 (g (x ++ [true]) eps.den) + eps) =
      max 0 (g (x ++ [false]) eps.den) + max 0 (g (x ++ [true]) eps.den) + 2 * eps := by ring
  rw [hnum, div_self hden, mul_one]

private lemma approxInterval_bounds (g : List Bool → ℕ → ℚ) (x : List Bool) :
    0 ≤ approxLeft g x ∧ approxLeft g x + approxWeight g x ≤ 1 := by
  induction x using List.reverseRecOn with
  | nil => simp [approxLeft, approxWeight, approxState]
  | append_singleton xs b ih =>
    have hsum := approxWeight_add_children g xs
    have h0 := approxWeight_pos g (xs ++ [false])
    have h1 := approxWeight_pos g (xs ++ [true])
    cases b
    · rw [approxLeft_append_false]; exact ⟨ih.1, by linarith⟩
    · rw [approxLeft_append_true]; exact ⟨by linarith, by linarith⟩

private lemma approxInterval_subset_of_prefix (g : List Bool → ℕ → ℚ) {x y : List Bool}
    (hxy : x <+: y) :
    approxLeft g x ≤ approxLeft g y ∧
      approxLeft g y + approxWeight g y ≤ approxLeft g x + approxWeight g x := by
  rcases hxy with ⟨zs, rfl⟩
  induction zs using List.reverseRecOn with
  | nil => simp
  | append_singleton zs b ih =>
    rw [← List.append_assoc]
    have hsum := approxWeight_add_children g (x ++ zs)
    have h0 := approxWeight_pos g ((x ++ zs) ++ [false])
    have h1 := approxWeight_pos g ((x ++ zs) ++ [true])
    cases b
    · rw [approxLeft_append_false]; exact ⟨ih.1, by linarith⟩
    · rw [approxLeft_append_true]; exact ⟨by linarith, by linarith⟩

private lemma approxInterval_disjoint_of_incomparable (g : List Bool → ℕ → ℚ)
    {x₁ x₂ : List Bool} (h12 : ¬ x₁ <+: x₂) (h21 : ¬ x₂ <+: x₁) :
    approxLeft g x₁ + approxWeight g x₁ ≤ approxLeft g x₂ ∨
      approxLeft g x₂ + approxWeight g x₂ ≤ approxLeft g x₁ := by
  classical
  have hex : ∃ i : ℕ, x₁[i]? ≠ x₂[i]? := by
    by_contra h; push Not at h; exact h12 (List.ext_getElem? h ▸ List.prefix_refl x₁)
  let i := Nat.find hex
  have hi_ne : x₁[i]? ≠ x₂[i]? := Nat.find_spec hex
  have hi_lt : ∀ j < i, x₁[j]? = x₂[j]? := fun j hj ↦ not_ne_iff.mp (Nat.find_min hex hj)
  have hi₁ : i < x₁.length := by
    by_contra hle; refine h12 (List.prefix_iff_getElem?.mpr fun j hj ↦ ?_)
    rw [← hi_lt j (hj.trans_le (Nat.not_lt.mp hle)), List.getElem?_eq_getElem hj]
  have hi₂ : i < x₂.length := by
    by_contra hle; refine h21 (List.prefix_iff_getElem?.mpr fun j hj ↦ ?_)
    rw [hi_lt j (hj.trans_le (Nat.not_lt.mp hle)), List.getElem?_eq_getElem hj]
  have htake : x₁.take i = x₂.take i := List.ext_getElem? fun j ↦ by
    by_cases hj : j < i
    · simp [List.getElem?_take_of_lt hj, hi_lt j hj]
    · simp [Nat.not_lt.mp hj]
  have htake₁ : x₁.take i ++ [x₁[i]] <+: x₁ := by
    rw [List.take_append_getElem hi₁]; exact List.take_prefix (i + 1) x₁
  have htake₂ : x₂.take i ++ [x₂[i]] <+: x₂ := by
    rw [List.take_append_getElem hi₂]; exact List.take_prefix (i + 1) x₂
  have hbit : x₁[i] ≠ x₂[i] := fun heq ↦ hi_ne <| by
    rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂, heq]
  rw [← htake] at htake₂
  cases hb₁ : x₁[i] <;> cases hb₂ : x₂[i]
  · exact absurd (hb₁.trans hb₂.symm) hbit
  · rw [hb₁] at htake₁; rw [hb₂] at htake₂
    have s₁ := (approxInterval_subset_of_prefix g htake₁).2
    have s₂ := (approxInterval_subset_of_prefix g htake₂).1
    rw [approxLeft_append_false] at s₁; rw [approxLeft_append_true] at s₂
    exact Or.inl (s₁.trans s₂)
  · rw [hb₁] at htake₁; rw [hb₂] at htake₂
    have s₁ := (approxInterval_subset_of_prefix g htake₁).1
    have s₂ := (approxInterval_subset_of_prefix g htake₂).2
    rw [approxLeft_append_true] at s₁; rw [approxLeft_append_false] at s₂
    exact Or.inr (s₂.trans s₁)
  · exact absurd (hb₁.trans hb₂.symm) hbit

private noncomputable def domFactor : ℕ → ℝ
  | 0 => 1
  | n + 1 => domFactor n + (2 : ℝ)⁻¹ ^ (n + 2)

private lemma domFactor_eq (n : ℕ) : domFactor n = 3 / 2 - (2 : ℝ)⁻¹ ^ (n + 1) := by
  induction n with
  | zero => dsimp only [domFactor]; norm_num
  | succ n ih => dsimp only [domFactor]; rw [ih, pow_succ]; ring

private lemma domFactor_le (n : ℕ) : domFactor n ≤ 3 / 2 := by
  rw [domFactor_eq]; linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (n + 1) by positivity]

private lemma inv_rat_den_le_self {q : ℚ} (hq : 0 < q) : (1 : ℝ) / (q.den : ℝ) ≤ (q : ℝ) := by
  have hnum : (1 : ℝ) ≤ (q.num : ℝ) := by
    exact_mod_cast Int.add_one_le_iff.mpr (Rat.num_pos.mpr hq)
  rw [Rat.cast_def]
  exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg q.den)

private lemma preMeasure_le_domFactor_mul_approxWeight {p : List Bool → ℝ} (hp : IsPreMeasure p)
    {g : List Bool → ℕ → ℚ}
    (happ : ∀ (x : List Bool) (k : ℕ), 0 < k → |p x - (g x k : ℝ)| < 1 / (k : ℝ))
    (x : List Bool) :
    p x ≤ domFactor x.length * (approxWeight g x : ℝ) := by
  induction x using List.reverseRecOn with
  | nil => rw [hp.nil, List.length_nil]; change 1 ≤ 1 * ((1 : ℚ) : ℝ); norm_num
  | append_singleton xs b ih =>
    let eps : ℚ := (2 : ℚ)⁻¹ ^ (xs.length + 4) * approxWeight g xs
    have heps_pos : 0 < eps := mul_pos (by positivity) (approxWeight_pos g xs)
    have hinv_le : (1 : ℝ) / (eps.den : ℝ) ≤ (eps : ℝ) := inv_rat_den_le_self heps_pos
    have h0 := abs_lt.mp (happ (xs ++ [false]) eps.den eps.den_pos)
    have h1 := abs_lt.mp (happ (xs ++ [true]) eps.den eps.den_pos)
    let a0 : ℚ := max 0 (g (xs ++ [false]) eps.den)
    let a1 : ℚ := max 0 (g (xs ++ [true]) eps.den)
    let ab : ℚ := bif b then a1 else a0
    have heps_r : (0 : ℝ) < (eps : ℝ) := by exact_mod_cast heps_pos
    have ha0_lt : (a0 : ℝ) < p (xs ++ [false]) + (eps : ℝ) := by
      dsimp only [a0]; rw [Rat.cast_max, Rat.cast_zero]
      exact max_lt (by linarith [hp.nonneg (xs ++ [false])]) (by linarith)
    have ha1_lt : (a1 : ℝ) < p (xs ++ [true]) + (eps : ℝ) := by
      dsimp only [a1]; rw [Rat.cast_max, Rat.cast_zero]
      exact max_lt (by linarith [hp.nonneg (xs ++ [true])]) (by linarith)
    have hsum_lt : (a0 : ℝ) + (a1 : ℝ) + 2 * (eps : ℝ) < p xs + 4 * (eps : ℝ) := by
      rw [hp.add_children xs]; linarith
    have hrhs_le : p xs + 4 * (eps : ℝ) ≤
        domFactor (xs.length + 1) * (approxWeight g xs : ℝ) := by
      have h4eps : 4 * (eps : ℝ) = (2 : ℝ)⁻¹ ^ (xs.length + 2) * (approxWeight g xs : ℝ) := by
        dsimp only [eps]; push_cast
        have hpow : (2 : ℝ)⁻¹ ^ (xs.length + 4) =
            (2 : ℝ)⁻¹ ^ 2 * (2 : ℝ)⁻¹ ^ (xs.length + 2) := by
          rw [← pow_add]; ring_nf
        rw [hpow]; ring
      rw [h4eps]; dsimp only [domFactor]; linarith
    have hp_lt : p (xs ++ [b]) < (ab : ℝ) + (eps : ℝ) := by
      have hge0 : (g (xs ++ [false]) eps.den : ℝ) ≤ (a0 : ℝ) := by exact_mod_cast le_max_right 0 _
      have hge1 : (g (xs ++ [true]) eps.den : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast le_max_right 0 _
      cases b <;> dsimp only [ab] <;> simp only [Bool.cond_true, Bool.cond_false] <;> linarith
    have hab_nonneg : (0 : ℝ) ≤ (ab : ℝ) := by
      cases b <;> dsimp only [ab] <;> simp only [Bool.cond_true, Bool.cond_false] <;>
        exact_mod_cast le_max_left 0 _
    have hnum_pos : (0 : ℝ) < (ab : ℝ) + (eps : ℝ) := by linarith
    have hden_pos : (0 : ℝ) < (a0 : ℝ) + (a1 : ℝ) + 2 * (eps : ℝ) := by
      have : (0 : ℝ) ≤ (a0 : ℝ) := by exact_mod_cast le_max_left 0 _
      have : (0 : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast le_max_left 0 _
      linarith
    have hprod : p (xs ++ [b]) * ((a0 : ℝ) + (a1 : ℝ) + 2 * (eps : ℝ)) ≤
        ((ab : ℝ) + (eps : ℝ)) * (domFactor (xs.length + 1) * (approxWeight g xs : ℝ)) := by
      calc p (xs ++ [b]) * ((a0 : ℝ) + (a1 : ℝ) + 2 * (eps : ℝ))
          ≤ ((ab : ℝ) + (eps : ℝ)) * ((a0 : ℝ) + (a1 : ℝ) + 2 * (eps : ℝ)) :=
            mul_le_mul_of_nonneg_right hp_lt.le hden_pos.le
        _ ≤ ((ab : ℝ) + (eps : ℝ)) * (p xs + 4 * (eps : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_lt.le hnum_pos.le
        _ ≤ ((ab : ℝ) + (eps : ℝ)) * (domFactor (xs.length + 1) * (approxWeight g xs : ℝ)) :=
            mul_le_mul_of_nonneg_left hrhs_le hnum_pos.le
    have hrew : (approxWeight g (xs ++ [b]) : ℝ) =
        (approxWeight g xs : ℝ) * (((ab : ℝ) + (eps : ℝ)) /
          ((a0 : ℝ) + (a1 : ℝ) + 2 * (eps : ℝ))) := by
      rw [approxWeight_append g xs b]; dsimp only [ab, a0, a1, eps]; push_cast; rfl
    rw [List.length_append, List.length_singleton, hrew, ← mul_assoc, ← mul_div_assoc]
    exact (le_div_iff₀ hden_pos).mpr <| by
      calc p (xs ++ [b]) * ((a0 : ℝ) + (a1 : ℝ) + 2 * (eps : ℝ))
          ≤ ((ab : ℝ) + (eps : ℝ)) * (domFactor (xs.length + 1) * (approxWeight g xs : ℝ)) := hprod
        _ = domFactor (xs.length + 1) * (approxWeight g xs : ℝ) * ((ab : ℝ) + (eps : ℝ)) := by ring

private def dyadicStep (acc : ℚ × ℕ) (b : Bool) : ℚ × ℕ :=
  (acc.1 + bif b then (2 : ℚ)⁻¹ ^ (acc.2 + 1) else 0, acc.2 + 1)

private def dyadicLeft (ρ : List Bool) : ℚ := (ρ.foldl dyadicStep (0, 0)).1

private lemma dyadicStep_snd (ρ : List Bool) : (ρ.foldl dyadicStep (0, 0)).2 = ρ.length := by
  induction ρ using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton]
    dsimp only [dyadicStep]; rw [ih]

private lemma dyadicLeft_append_singleton (ρ : List Bool) (b : Bool) :
    dyadicLeft (ρ ++ [b]) = dyadicLeft ρ + bif b then (2 : ℚ)⁻¹ ^ (ρ.length + 1) else 0 := by
  dsimp only [dyadicLeft]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [dyadicStep]; rw [dyadicStep_snd]

private lemma computable_dyadicLeft : Computable dyadicLeft := by
  have hpow0 : Computable (fun n : ℕ ↦ (2 : ℚ)⁻¹ ^ (n + 1)) :=
    Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
      ((Primrec.nat_add.comp Primrec.id (Primrec.const 1)).to_comp)
  generalize hpow_eq : (fun n : ℕ ↦ (2 : ℚ)⁻¹ ^ (n + 1)) = powFn at hpow0 ⊢
  have hstep : Computable₂ (fun (acc : ℚ × ℕ) (b : Bool) ↦
      (acc.1 + bif b then powFn acc.2 else 0, acc.2 + 1)) :=
    Computable₂.mk <|
      (Computability.computable_rat_add.comp (Computable.fst.comp Computable.fst)
        (Computable.cond Computable.snd (hpow0.comp (Computable.snd.comp Computable.fst))
          (Computable.const (0 : ℚ)))).pair
        ((Primrec.nat_add.comp Primrec.snd (Primrec.const 1)).to_comp.comp Computable.fst)
  refine Computable.fst.comp <| (computable_list_foldl hstep (0, 0)).of_eq fun ρ ↦ ?_
  induction ρ using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
      List.foldl_nil, List.foldl_nil, ih]
    dsimp only [dyadicStep]; rw [← hpow_eq]

private lemma dyadicInterval_subset_of_prefix {ρ₁ ρ₂ : List Bool} (h : ρ₁ <+: ρ₂) :
    dyadicLeft ρ₁ ≤ dyadicLeft ρ₂ ∧
      dyadicLeft ρ₂ + (2 : ℚ)⁻¹ ^ ρ₂.length ≤ dyadicLeft ρ₁ + (2 : ℚ)⁻¹ ^ ρ₁.length := by
  rcases h with ⟨zs, rfl⟩
  induction zs using List.reverseRecOn with
  | nil => simp
  | append_singleton zs b ih =>
    rw [← List.append_assoc, dyadicLeft_append_singleton]
    have hlen : (ρ₁ ++ zs ++ [b]).length = (ρ₁ ++ zs).length + 1 := by
      rw [List.length_append, List.length_singleton]
    rw [hlen]
    have hpow : (2 : ℚ)⁻¹ ^ ((ρ₁ ++ zs).length + 1) + (2 : ℚ)⁻¹ ^ ((ρ₁ ++ zs).length + 1) =
        (2 : ℚ)⁻¹ ^ (ρ₁ ++ zs).length := by rw [pow_succ]; ring
    have hpos : (0 : ℚ) ≤ (2 : ℚ)⁻¹ ^ ((ρ₁ ++ zs).length + 1) := by positivity
    cases b <;> simp only [Bool.cond_true, Bool.cond_false, add_zero] <;>
      exact ⟨by linarith, by linarith⟩

private def natToWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | m + 1, k => natToWord m (k / 2) ++ [decide (k % 2 = 1)]

private lemma length_natToWord (m k : ℕ) : (natToWord m k).length = m := by
  induction m generalizing k with | zero => rfl | succ m ih => simp [natToWord, ih]

private lemma dyadicLeft_natToWord (m k : ℕ) (hk : k < 2 ^ m) :
    dyadicLeft (natToWord m k) = (k : ℚ) * (2 : ℚ)⁻¹ ^ m := by
  induction m generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp [natToWord, dyadicLeft]
  | succ m ih =>
    have hk2 : k / 2 < 2 ^ m := by rw [pow_succ] at hk; omega
    dsimp only [natToWord]
    rw [dyadicLeft_append_singleton, length_natToWord, ih (k / 2) hk2]
    rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
    · have hk_eq : k = 2 * (k / 2) := by omega
      simp only [hmod, zero_ne_one, decide_false, Bool.cond_false, add_zero]
      conv_rhs => rw [hk_eq]
      push_cast; rw [pow_succ]; ring
    · have hk_eq : k = 2 * (k / 2) + 1 := by omega
      simp only [hmod, decide_true, Bool.cond_true]
      conv_rhs => rw [hk_eq]
      push_cast; rw [pow_succ]; ring

private lemma natToWord_injOn (m : ℕ) : Set.InjOn (natToWord m) (Set.Iio (2 ^ m)) := by
  intro k₁ hk₁ k₂ hk₂ heq
  have h1 := dyadicLeft_natToWord m k₁ hk₁
  rw [heq, dyadicLeft_natToWord m k₂ hk₂] at h1
  have hpow : (2 : ℚ)⁻¹ ^ m ≠ 0 := by positivity
  exact Nat.cast_injective (mul_right_cancel₀ hpow h1).symm

private def insidePred (F q : List Bool → ℚ) (x ρ : List Bool) : Bool :=
  decide (F x < dyadicLeft ρ ∧ dyadicLeft ρ + (2 : ℚ)⁻¹ ^ ρ.length < F x + q x)

private lemma insidePred_eq_true_iff (F q : List Bool → ℚ) (x ρ : List Bool) :
    insidePred F q x ρ = true ↔
      F x < dyadicLeft ρ ∧ dyadicLeft ρ + (2 : ℚ)⁻¹ ^ ρ.length < F x + q x := by
  simp [insidePred]

private lemma insidePred_mono_left {g : List Bool → ℕ → ℚ} {x₁ x₂ ρ : List Bool}
    (hx : x₁ <+: x₂) (h2 : insidePred (approxLeft g) (approxWeight g) x₂ ρ = true) :
    insidePred (approxLeft g) (approxWeight g) x₁ ρ = true := by
  rw [insidePred_eq_true_iff] at h2 ⊢
  obtain ⟨hleft, hright⟩ := approxInterval_subset_of_prefix g hx
  exact ⟨lt_of_le_of_lt hleft h2.1, lt_of_lt_of_le h2.2 hright⟩

private lemma insidePred_mono_right {F q : List Bool → ℚ} {x ρ₁ ρ₂ : List Bool}
    (hρ : ρ₁ <+: ρ₂) (h1 : insidePred F q x ρ₁ = true) :
    insidePred F q x ρ₂ = true := by
  rw [insidePred_eq_true_iff] at h1 ⊢
  obtain ⟨hleft, hright⟩ := dyadicInterval_subset_of_prefix hρ
  exact ⟨lt_of_lt_of_le h1.1 hleft, lt_of_le_of_lt hright h1.2⟩

private lemma eq_of_insidePred_of_length_eq {g : List Bool → ℕ → ℚ} {x₁ x₂ ρ : List Bool}
    (hlen : x₁.length = x₂.length)
    (h1 : insidePred (approxLeft g) (approxWeight g) x₁ ρ = true)
    (h2 : insidePred (approxLeft g) (approxWeight g) x₂ ρ = true) : x₁ = x₂ := by
  by_contra hne
  have h12 : ¬ x₁ <+: x₂ := fun hp ↦ hne (hp.eq_of_length hlen)
  have h21 : ¬ x₂ <+: x₁ := fun hp ↦ hne (hp.eq_of_length hlen.symm).symm
  rw [insidePred_eq_true_iff] at h1 h2
  have hpow : (0 : ℚ) < (2 : ℚ)⁻¹ ^ ρ.length := by positivity
  rcases approxInterval_disjoint_of_incomparable g h12 h21 with hd | hd <;> linarith

private lemma prefix_of_insidePred_of_length_le {g : List Bool → ℕ → ℚ} {x₁ x₂ ρ : List Bool}
    (hlen : x₁.length ≤ x₂.length)
    (h1 : insidePred (approxLeft g) (approxWeight g) x₁ ρ = true)
    (h2 : insidePred (approxLeft g) (approxWeight g) x₂ ρ = true) : x₁ <+: x₂ := by
  have heq := eq_of_insidePred_of_length_eq (by simp [hlen]) h1
    (insidePred_mono_left (List.take_prefix x₁.length x₂) h2)
  rw [heq]; exact List.take_prefix x₁.length x₂

private def intervalStep (F q : List Bool → ℚ) (ρ x : List Bool) : List Bool :=
  bif insidePred F q (x ++ [false]) ρ then x ++ [false]
  else bif insidePred F q (x ++ [true]) ρ then x ++ [true] else x

private def intervalMachine (F q : List Bool → ℚ) (ρ : List Bool) : ℕ → Option (List Bool)
  | 0 => bif insidePred F q [] ρ then some [] else none
  | t + 1 => (intervalMachine F q ρ t).map (intervalStep F q ρ)

private lemma computable_insidePred {F q : List Bool → ℚ} (hF : Computable F) (hq : Computable q) :
    Computable₂ (insidePred F q) := by
  have hpow0 : Computable (fun n : ℕ ↦ (2 : ℚ)⁻¹ ^ n) :=
    Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) Computable.id
  have h1 := Computability.computablePred_rat_lt.decide.comp
    ((hF.comp Computable.fst).pair (computable_dyadicLeft.comp Computable.snd))
  have h2 := Computability.computablePred_rat_lt.decide.comp
    ((Computability.computable_rat_add.comp (computable_dyadicLeft.comp Computable.snd)
      (hpow0.comp (Primrec.list_length.to_comp.comp Computable.snd))).pair
      (Computability.computable_rat_add.comp (hF.comp Computable.fst) (hq.comp Computable.fst)))
  exact Computable₂.mk <| (Primrec.and.to_comp.comp h1 h2).of_eq fun p ↦ by simp [insidePred]

private lemma computable_intervalMachine {F q : List Bool → ℚ}
    (hF : Computable F) (hq : Computable q) :
    Computable₂ (intervalMachine F q) := by
  have hins := computable_insidePred hF hq
  have hx0 : Computable (fun b : ((List Bool × ℕ) × ℕ × Option (List Bool)) × List Bool ↦
      b.2 ++ [false]) :=
    (Primrec.list_append.comp Primrec.id (Primrec.const [false])).to_comp.comp Computable.snd
  have hx1 : Computable (fun b : ((List Bool × ℕ) × ℕ × Option (List Bool)) × List Bool ↦
      b.2 ++ [true]) :=
    (Primrec.list_append.comp Primrec.id (Primrec.const [true])).to_comp.comp Computable.snd
  have hsome : Computable₂ (fun (a : (List Bool × ℕ) × ℕ × Option (List Bool)) (x : List Bool) ↦
      intervalStep F q a.1.1 x) :=
    Computable₂.mk <| (Computable.cond
      (hins.comp hx0 (Computable.fst.comp (Computable.fst.comp Computable.fst))) hx0
      (Computable.cond
        (hins.comp hx1 (Computable.fst.comp (Computable.fst.comp Computable.fst))) hx1
        Computable.snd)).of_eq fun ⟨a, x⟩ ↦ rfl
  have hstep : Computable₂ (fun (a : List Bool × ℕ) (p : ℕ × Option (List Bool)) ↦
      p.2.map (intervalStep F q a.1)) :=
    Computable₂.mk <| Computable.option_map (Computable.snd.comp Computable.snd) hsome
  refine Computable₂.mk <| (Computable.nat_rec Computable.snd
    ((Computable.cond (hins.comp (Computable.const []) Computable.id)
      (Computable.const (some [])) (Computable.const none)).comp Computable.fst) hstep).of_eq
    fun ⟨ρ, t⟩ ↦ ?_
  dsimp only [id_eq]
  induction t with | zero => rfl | succ t ih => dsimp only [intervalMachine]; rw [ih]

private lemma intervalMachine_time_mono (F q : List Bool → ℚ) (ρ : List Bool) (t : ℕ) :
    OptPrefix (intervalMachine F q ρ t) (intervalMachine F q ρ (t + 1)) := by
  dsimp only [intervalMachine]
  rcases intervalMachine F q ρ t with _ | x
  · trivial
  · dsimp only [Option.map_some, optPrefix_some_some, intervalStep]
    cases insidePred F q (x ++ [false]) ρ <;> cases insidePred F q (x ++ [true]) ρ <;> simp

private lemma intervalMachine_inside (F q : List Bool → ℚ) (ρ : List Bool) (t : ℕ) (x : List Bool) :
    intervalMachine F q ρ t = some x → insidePred F q x ρ = true := by
  induction t generalizing x with
  | zero =>
    cases h : insidePred F q [] ρ
    · intro hx; simp only [intervalMachine, h, Bool.cond_false, reduceCtorEq] at hx
    · intro hx; simp only [intervalMachine, h, Bool.cond_true, Option.some.injEq] at hx
      subst hx; exact h
  | succ t ih =>
    dsimp only [intervalMachine]
    rcases hm : intervalMachine F q ρ t with _ | y
    · simp
    · simp only [Option.map_some, Option.some.injEq]; rintro rfl; dsimp only [intervalStep]
      cases h0 : insidePred F q (y ++ [false]) ρ
      · cases h1 : insidePred F q (y ++ [true]) ρ
        · exact ih y hm
        · exact h1
      · exact h0

private lemma intervalMachine_of_inside {g : List Bool → ℕ → ℚ} {x ρ : List Bool}
    (hx : insidePred (approxLeft g) (approxWeight g) x ρ = true) :
    intervalMachine (approxLeft g) (approxWeight g) ρ x.length = some x := by
  induction x using List.reverseRecOn with
  | nil => dsimp only [intervalMachine, List.length_nil]; rw [hx]; rfl
  | append_singleton xs b ih =>
    rw [List.length_append, List.length_singleton]
    dsimp only [intervalMachine]
    rw [ih (insidePred_mono_left (List.prefix_append xs [b]) hx), Option.map_some]
    dsimp only [intervalStep]
    cases b
    · rw [hx]; rfl
    · have hnot0 : insidePred (approxLeft g) (approxWeight g) (xs ++ [false]) ρ = false := by
        cases h0 : insidePred (approxLeft g) (approxWeight g) (xs ++ [false]) ρ
        · rfl
        · exact absurd (eq_of_insidePred_of_length_eq (by simp) h0 hx) (by simp)
      rw [hnot0, hx]; rfl

private lemma intervalMachine_prefix_mono {g : List Bool → ℕ → ℚ} {ρ₁ ρ₂ : List Bool} (t : ℕ)
    (hρ : ρ₁ <+: ρ₂) :
    OptPrefix (intervalMachine (approxLeft g) (approxWeight g) ρ₁ t)
      (intervalMachine (approxLeft g) (approxWeight g) ρ₂ t) := by
  induction t with
  | zero =>
    dsimp only [intervalMachine]
    cases h1 : insidePred (approxLeft g) (approxWeight g) [] ρ₁
    · trivial
    · rw [insidePred_mono_right hρ h1]; exact List.prefix_refl []
  | succ t ih =>
    dsimp only [intervalMachine]
    rcases hm1 : intervalMachine (approxLeft g) (approxWeight g) ρ₁ t with _ | x₁
    · trivial
    · rw [hm1] at ih
      rcases hm2 : intervalMachine (approxLeft g) (approxWeight g) ρ₂ t with _ | x₂
      · rw [hm2] at ih; exact False.elim ih
      · rw [hm2] at ih; simp only [Option.map_some, optPrefix_some_some]
        let y₂ := intervalStep (approxLeft g) (approxWeight g) ρ₂ x₂
        have hy₂_in : insidePred (approxLeft g) (approxWeight g) y₂ ρ₂ = true :=
          intervalMachine_inside _ _ ρ₂ (t + 1) y₂ (by dsimp [intervalMachine]; rw [hm2]; rfl)
        have hx₂y₂ : x₂ <+: y₂ := by
          dsimp only [y₂, intervalStep]
          cases insidePred (approxLeft g) (approxWeight g) (x₂ ++ [false]) ρ₂ <;>
            cases insidePred (approxLeft g) (approxWeight g) (x₂ ++ [true]) ρ₂ <;> simp
        have hstep_b : ∀ b : Bool,
            insidePred (approxLeft g) (approxWeight g) (x₁ ++ [b]) ρ₁ = true →
            x₁ ++ [b] <+: y₂ := by
          intro b hb; have hb₂ := insidePred_mono_right hρ hb
          rcases lt_or_eq_of_le ih.length_le with hlt | heq
          · have hlen : (x₁ ++ [b]).length ≤ y₂.length := by
              rw [List.length_append, List.length_singleton]
              exact (Nat.succ_le_of_lt hlt).trans hx₂y₂.length_le
            exact prefix_of_insidePred_of_length_le hlen hb₂ hy₂_in
          · have hx_eq : x₁ = x₂ := ih.eq_of_length heq; subst hx_eq
            have hy₂_eq : y₂ = x₁ ++ [b] := by
              dsimp only [y₂, intervalStep]; cases b
              · rw [hb₂]; rfl
              · have hnot0 : insidePred (approxLeft g) (approxWeight g) (x₁ ++ [false]) ρ₂ =
                    false := by
                  cases h0 : insidePred (approxLeft g) (approxWeight g) (x₁ ++ [false]) ρ₂
                  · rfl
                  · exact absurd (eq_of_insidePred_of_length_eq (by simp) h0 hb₂) (by simp)
                rw [hnot0, hb₂]; rfl
            rw [hy₂_eq]
        dsimp only [intervalStep]
        cases h10 : insidePred (approxLeft g) (approxWeight g) (x₁ ++ [false]) ρ₁
        · cases h11 : insidePred (approxLeft g) (approxWeight g) (x₁ ++ [true]) ρ₁
          · exact ih.trans hx₂y₂
          · exact hstep_b true h11
        · exact hstep_b false h10

private lemma isMonotoneMachine_intervalMachine {g : List Bool → ℕ → ℚ} (hg : Computable₂ g) :
    IsMonotoneMachine (intervalMachine (approxLeft g) (approxWeight g)) :=
  ⟨computable_intervalMachine (computable_approxLeft hg) (computable_approxWeight hg),
    intervalMachine_time_mono _ _, fun _ _ t h ↦ intervalMachine_prefix_mono t h⟩

private lemma approxWeight_le_solomonoffSemimeasure {g : List Bool → ℕ → ℚ} (x : List Bool) :
    (approxWeight g x : ℝ) ≤
      solomonoffSemimeasure (intervalMachine (approxLeft g) (approxWeight g)) x := by
  classical
  let M := intervalMachine (approxLeft g) (approxWeight g)
  have hbound : ∀ m : ℕ, (approxWeight g x : ℝ) - 3 * (2 : ℝ)⁻¹ ^ m ≤
      solomonoffSemimeasure M x := by
    intro m
    let Km : Finset ℕ := (Finset.range (2 ^ m)).filter fun k ↦
      approxLeft g x < (k : ℚ) * (2 : ℚ)⁻¹ ^ m ∧
        ((k + 1 : ℕ) : ℚ) * (2 : ℚ)⁻¹ ^ m < approxLeft g x + approxWeight g x
    let Fm : Finset (List Bool) :=
      (Computability.finite_mem_and_length_le (minimalPrograms M x) m).toFinset
    have hcover : Km ⊆ Fm.biUnion (fun u ↦ Km.filter (fun k ↦ u <+: natToWord m k)) := by
      intro k hk
      have hk_range : k < 2 ^ m := List.mem_range.mp (Finset.mem_filter.mp hk).1
      have hk_int := (Finset.mem_filter.mp hk).2
      have hins : insidePred (approxLeft g) (approxWeight g) x (natToWord m k) = true := by
        rw [insidePred_eq_true_iff, dyadicLeft_natToWord m k hk_range, length_natToWord]
        refine ⟨hk_int.1, ?_⟩
        have heq : (k : ℚ) * (2 : ℚ)⁻¹ ^ m + (2 : ℚ)⁻¹ ^ m = ((k + 1 : ℕ) : ℚ) * (2 : ℚ)⁻¹ ^ m := by
          push_cast; ring
        rw [heq]; exact hk_int.2
      obtain ⟨u, hu_min, hu_pref⟩ := exists_mem_minimalPrograms_isPrefix
        ⟨x.length, x, intervalMachine_of_inside hins, List.prefix_refl x⟩
      have hu_Fm : u ∈ Fm :=
        (Computability.finite_mem_and_length_le (minimalPrograms M x) m).mem_toFinset.mpr
          ⟨hu_min, (length_natToWord m k) ▸ hu_pref.length_le⟩
      exact Finset.mem_biUnion.mpr ⟨u, hu_Fm, Finset.mem_filter.mpr ⟨hk, hu_pref⟩⟩
    have hfiber : ∀ u ∈ Fm,
        (Km.filter (fun k ↦ u <+: natToWord m k)).card ≤ 2 ^ (m - u.length) := by
      intro u hu
      have hmaps : Set.MapsTo (fun k ↦ (natToWord m k).drop u.length)
          (Km.filter (fun k ↦ u <+: natToWord m k) : Set ℕ)
          (Computability.stringsOfLength (m - u.length) : Set (List Bool)) := by
        intro k _; simp [Computability.mem_stringsOfLength, length_natToWord]
      have hinj : Set.InjOn (fun k ↦ (natToWord m k).drop u.length)
          (Km.filter (fun k ↦ u <+: natToWord m k) : Set ℕ) := by
        intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hk₁ hk₂
        obtain ⟨r₁, hr₁⟩ := hk₁.2; obtain ⟨r₂, hr₂⟩ := hk₂.2
        have hd₁ : (natToWord m k₁).drop u.length = r₁ := by rw [← hr₁, List.drop_left]
        have hd₂ : (natToWord m k₂).drop u.length = r₂ := by rw [← hr₂, List.drop_left]
        have heq' : (natToWord m k₁).drop u.length = (natToWord m k₂).drop u.length := heq
        have hw_eq : natToWord m k₁ = natToWord m k₂ := by
          calc natToWord m k₁ = u ++ r₁ := hr₁.symm
            _ = u ++ (natToWord m k₁).drop u.length := by rw [hd₁]
            _ = u ++ (natToWord m k₂).drop u.length := by rw [heq']
            _ = u ++ r₂ := by rw [hd₂]
            _ = natToWord m k₂ := hr₂
        exact natToWord_injOn m (List.mem_range.mp (Finset.mem_filter.mp hk₁.1).1)
          (List.mem_range.mp (Finset.mem_filter.mp hk₂.1).1) hw_eq
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans
        (Computability.card_stringsOfLength (m - u.length)).le
    have hcard_le : Km.card ≤ ∑ u ∈ Fm, 2 ^ (m - u.length) :=
      (Finset.card_le_card hcover).trans ((Finset.card_biUnion_le).trans (Finset.sum_le_sum hfiber))
    let A : ℝ := (2 : ℝ) ^ m * (approxLeft g x : ℝ)
    let B : ℝ := (2 : ℝ) ^ m * ((approxLeft g x : ℝ) + (approxWeight g x : ℝ))
    have hA_nonneg : 0 ≤ A :=
      mul_nonneg (by positivity) (by exact_mod_cast (approxInterval_bounds g x).1)
    have hB_nonneg : 0 ≤ B := mul_nonneg (by positivity) (add_nonneg
      (by exact_mod_cast (approxInterval_bounds g x).1)
      (by exact_mod_cast (approxWeight_pos g x).le))
    have hB_le : B ≤ (2 : ℝ) ^ m := by
      have h1 : (approxLeft g x : ℝ) + (approxWeight g x : ℝ) ≤ 1 := by
        exact_mod_cast (approxInterval_bounds g x).2
      calc B ≤ (2 : ℝ) ^ m * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 : ℝ) ^ m := mul_one _
    have hIcc : Finset.Icc (⌊A⌋₊ + 1) (⌊B⌋₊ - 2) ⊆ Km := by
      intro k hk; rw [Finset.mem_Icc] at hk
      have hk1 : A < (k : ℝ) := (Nat.lt_floor_add_one A).trans_le (by exact_mod_cast hk.1)
      have hk2 : ((k + 1 : ℕ) : ℝ) < B :=
        (by exact_mod_cast (show k + 1 < ⌊B⌋₊ by omega) : ((k + 1 : ℕ) : ℝ) < (⌊B⌋₊ : ℝ)).trans_le
          (Nat.floor_le hB_nonneg)
      have hk_range : k < 2 ^ m := by
        have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ m :=
          (by push_cast; linarith : (k : ℝ) < ((k + 1 : ℕ) : ℝ)).trans (hk2.trans_le hB_le)
        exact_mod_cast hk_lt_pow
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hq1 : approxLeft g x < (k : ℚ) * (2 : ℚ)⁻¹ ^ m :=
        Rat.cast_lt (K := ℝ).mp <| by
          push_cast; rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ hpow_pos, mul_comm]; exact hk1
      have hq2 : ((k + 1 : ℕ) : ℚ) * (2 : ℚ)⁻¹ ^ m < approxLeft g x + approxWeight g x :=
        Rat.cast_lt (K := ℝ).mp <| by
          have hk2' : (k : ℝ) + 1 < B := by simpa using hk2
          push_cast; rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ hpow_pos]
          linarith [show ((k : ℝ) + 1) * (2 : ℝ) ^ m = (2 : ℝ) ^ m * ((k : ℝ) + 1) by ring]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_range, hq1, hq2⟩
    have hcard_ge : B - A - 3 ≤ (Km.card : ℝ) := by
      have hcast_le : ((⌊B⌋₊ - ⌊A⌋₊ - 2 : ℕ) : ℝ) ≤ (Km.card : ℝ) := by
        have hcard_Icc : (Finset.Icc (⌊A⌋₊ + 1) (⌊B⌋₊ - 2)).card = ⌊B⌋₊ - ⌊A⌋₊ - 2 := by
          rw [Nat.card_Icc]; omega
        rw [← hcard_Icc]; exact_mod_cast Finset.card_le_card hIcc
      have hfloor_diff : B - A - 3 ≤ ((⌊B⌋₊ - ⌊A⌋₊ - 2 : ℕ) : ℝ) := by
        by_cases h2 : ⌊A⌋₊ + 2 ≤ ⌊B⌋₊
        · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast
          linarith [Nat.lt_floor_add_one B, Nat.floor_le hA_nonneg]
        · have hlt : ⌊B⌋₊ ≤ ⌊A⌋₊ + 1 := by omega
          rw [show ⌊B⌋₊ - ⌊A⌋₊ - 2 = 0 by omega, Nat.cast_zero]
          have hBA : (⌊B⌋₊ : ℝ) ≤ (⌊A⌋₊ : ℝ) + 1 := by exact_mod_cast hlt
          linarith [Nat.lt_floor_add_one B, Nat.floor_le hA_nonneg]
      exact hfloor_diff.trans hcast_le
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hsum_Fm : (∑ u ∈ Fm, (2 : ℝ) ^ (m - u.length)) / (2 : ℝ) ^ m =
        ∑ u ∈ Fm, (2 : ℝ)⁻¹ ^ u.length := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu_len : u.length ≤ m :=
        ((Computability.finite_mem_and_length_le (minimalPrograms M x) m).mem_toFinset.mp hu).2
      rw [show (2 : ℝ) ^ m = (2 : ℝ) ^ (m - u.length) * (2 : ℝ) ^ u.length by
        rw [← pow_add, Nat.sub_add_cancel hu_len], div_mul_eq_div_div, div_self (by positivity),
        one_div, inv_pow]
    have hFm_tsum : ∑ u ∈ Fm, (2 : ℝ)⁻¹ ^ u.length ≤ solomonoffSemimeasure M x := by
      let emb : {u // u ∈ Fm} ↪ minimalPrograms M x :=
        ⟨fun u ↦ ⟨u.1,
          ((Computability.finite_mem_and_length_le (minimalPrograms M x) m).mem_toFinset.mp
            u.2).1⟩, fun a b h ↦ Subtype.ext (congrArg (fun z : minimalPrograms M x ↦ z.1) h)⟩
      let FmSub : Finset (minimalPrograms M x) := Fm.attach.map emb
      have hsum_eq : ∑ u ∈ Fm, (2 : ℝ)⁻¹ ^ u.length = ∑ u ∈ FmSub, (2 : ℝ)⁻¹ ^ u.1.length := by
        rw [Finset.sum_map]; exact (Finset.sum_attach Fm (fun u ↦ (2 : ℝ)⁻¹ ^ u.length)).symm
      rw [hsum_eq, solomonoffSemimeasure_def]
      exact (summable_solomonoffSemimeasure M x).sum_le_tsum FmSub (fun _ _ ↦ by positivity)
    have hdiv_lhs : (approxWeight g x : ℝ) - 3 * (2 : ℝ)⁻¹ ^ m = (B - A - 3) / (2 : ℝ) ^ m := by
      dsimp only [A, B]
      rw [mul_add, add_sub_cancel_left, sub_div, mul_div_cancel_left₀ _ hpow_pos.ne',
        div_eq_mul_inv, inv_pow]
    calc (approxWeight g x : ℝ) - 3 * (2 : ℝ)⁻¹ ^ m
        = (B - A - 3) / (2 : ℝ) ^ m := hdiv_lhs
      _ ≤ (Km.card : ℝ) / (2 : ℝ) ^ m := div_le_div_of_nonneg_right hcard_ge hpow_pos.le
      _ ≤ (∑ u ∈ Fm, (2 : ℝ) ^ (m - u.length)) / (2 : ℝ) ^ m :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hpow_pos.le
      _ = ∑ u ∈ Fm, (2 : ℝ)⁻¹ ^ u.length := hsum_Fm
      _ ≤ solomonoffSemimeasure M x := hFm_tsum
  have ht0 : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have ht : Tendsto (fun m : ℕ ↦ (approxWeight g x : ℝ) - 3 * (2 : ℝ)⁻¹ ^ m)
      atTop (nhds (approxWeight g x : ℝ)) := by
    simpa using (ht0.const_mul 3).const_sub (approxWeight g x : ℝ)
  exact le_of_tendsto ht (Eventually.of_forall hbound)

end IntervalSubPartition

/-! ### 2. Computable Pre-Measure Domination and Blackwell–Dubin Merging -/

section ComputableDominationAndMerging

/-- **Computable Pre-Measure Domination**: for any universal monotone machine `U` and any
computable pre-measure `p`, there exists `c > 0` such that `c * p x ≤ λ_U(x)` for all `x`. -/
theorem solomonoffSemimeasure_dominates_computable {U : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) {p : List Bool → ℝ}
    (hp : IsPreMeasure p) (hc : IsComputablePreMeasure p) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : List Bool, c * p x ≤ solomonoffSemimeasure U x := by
  obtain ⟨g, hg, happ⟩ := hc
  let M := intervalMachine (approxLeft g) (approxWeight g)
  obtain ⟨c₁, hc₁_pos, hdom⟩ :=
    solomonoffSemimeasure_domination hU (isMonotoneMachine_intervalMachine hg)
  refine ⟨c₁ * (2 / 3), by positivity, fun x ↦ ?_⟩
  have hp_le : p x ≤ (3 / 2) * (approxWeight g x : ℝ) :=
    (preMeasure_le_domFactor_mul_approxWeight hp happ x).trans
      (mul_le_mul_of_nonneg_right (domFactor_le x.length)
        (by exact_mod_cast (approxWeight_pos g x).le))
  have h23 : (2 / 3 : ℝ) * p x ≤ (approxWeight g x : ℝ) := by linarith
  calc c₁ * (2 / 3) * p x
      = c₁ * ((2 / 3) * p x) := by ring
    _ ≤ c₁ * (approxWeight g x : ℝ) := mul_le_mul_of_nonneg_left h23 hc₁_pos.le
    _ ≤ c₁ * solomonoffSemimeasure M x :=
        mul_le_mul_of_nonneg_left (approxWeight_le_solomonoffSemimeasure x) hc₁_pos.le
    _ ≤ solomonoffSemimeasure U x := hdom x

/-- **Normalized Prior Domination**: for any universal monotone machine `U` and any computable
pre-measure `p`, there exists `c > 0` such that `c * p x ≤ Λ_U(x)` for all `x`. -/
theorem normalizedSolomonoffPrior_dominates_computable {U : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) {p : List Bool → ℝ}
    (hp : IsPreMeasure p) (hc : IsComputablePreMeasure p) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : List Bool, c * p x ≤ normalizedSolomonoffPrior U x := by
  obtain ⟨c, hc_pos, hdom⟩ := solomonoffSemimeasure_dominates_computable hU hp hc
  exact ⟨c, hc_pos, fun x ↦
    (hdom x).trans (solomonoffSemimeasure_le_normalizedSolomonoffPrior hU x)⟩

/-- Every computable pre-measure's Carathéodory extension `hp.toMeasure` is absolutely continuous
with respect to `normalizedSolomonoffMeasure hU`. -/
theorem absolutelyContinuous_normalizedSolomonoffMeasure_of_computable
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U)
    {p : List Bool → ℝ} (hp : IsPreMeasure p) (hc : IsComputablePreMeasure p) :
    hp.toMeasure ≪ normalizedSolomonoffMeasure hU :=
  absolutelyContinuous_toMeasure_of_cylinder_domination hp
    (isPreMeasure_normalizedSolomonoffPrior hU)
    (normalizedSolomonoffPrior_dominates_computable hU hp hc)

/-- Every probability measure `P` on `ℕ → Bool` with computable cylinder probabilities is
absolutely continuous with respect to `normalizedSolomonoffMeasure hU`. -/
theorem absolutelyContinuous_normalizedSolomonoffMeasure_of_computable_measure
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U)
    (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P]
    (hc : IsComputablePreMeasure (fun x : List Bool ↦ P.real (ProbabilityTheory.wordCylinder x))) :
    P ≪ normalizedSolomonoffMeasure hU := by
  have hp := isPreMeasure_measureReal P
  have hP_eq : P = hp.toMeasure :=
    hp.eq_toMeasure_of_forall_measureReal_wordCylinder fun _ ↦ rfl
  rw [hP_eq]
  exact absolutelyContinuous_normalizedSolomonoffMeasure_of_computable hU hp hc

/-- `normalizedSolomonoffMeasure hU` is an open-minded probability measure on `ℕ → Bool`. -/
theorem isOpenMindedMeasure_normalizedSolomonoffMeasure
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U) :
    IsOpenMindedMeasure (normalizedSolomonoffMeasure hU) := by
  rw [normalizedSolomonoffMeasure_def, isOpenMindedMeasure_toMeasure_iff]
  exact isOpenMinded_normalizedSolomonoffPrior hU

/-- **Universal pattern detector (pre-measure form)** (Section 3): for any open-minded computable
pre-measure `p` with Carathéodory measure `P = hp.toMeasure` and any universal monotone machine
`U`, `P` and `normalizedSolomonoffMeasure hU` merge $P$-almost surely in total variational
distance. -/
theorem blackwell_dubin_merging_computable_normalizedSolomonoffMeasure
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U)
    {p : List Bool → ℝ} (hp : IsPreMeasure p) (ho : IsOpenMinded p)
    (hc : IsComputablePreMeasure p) :
    ∀ᵐ ω ∂hp.toMeasure, Filter.Tendsto
      (fun n ↦ totalVariationDist (condEvidenceMeasure hp.toMeasure n ω)
        (condEvidenceMeasure (normalizedSolomonoffMeasure hU) n ω))
      Filter.atTop (nhds 0) :=
  blackwell_dubin_merging ((isOpenMindedMeasure_toMeasure_iff hp).mpr ho)
    (isOpenMindedMeasure_normalizedSolomonoffMeasure hU)
    (absolutelyContinuous_normalizedSolomonoffMeasure_of_computable hU hp hc)

/-- **Universal pattern detector (measure form)** (Section 3): for any open-minded probability
measure `P` with computable cylinder probabilities and any universal monotone machine `U`,
`P` and `normalizedSolomonoffMeasure hU` merge $P$-almost surely in total variational distance. -/
theorem blackwell_dubin_merging_computable_measure_normalizedSolomonoffMeasure
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U)
    (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P] (hP : IsOpenMindedMeasure P)
    (hc : IsComputablePreMeasure (fun x : List Bool ↦ P.real (ProbabilityTheory.wordCylinder x))) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ totalVariationDist (condEvidenceMeasure P n ω)
        (condEvidenceMeasure (normalizedSolomonoffMeasure hU) n ω))
      Filter.atTop (nhds 0) :=
  blackwell_dubin_merging hP (isOpenMindedMeasure_normalizedSolomonoffMeasure hU)
    (absolutelyContinuous_normalizedSolomonoffMeasure_of_computable_measure hU P hc)

/-- **Merging of normalized Solomonoff priors on computable processes**: for any two universal
monotone machines `U` and `U'` and any open-minded computable pre-measure `p`, the posteriors of
`normalizedSolomonoffMeasure hU` and `normalizedSolomonoffMeasure hU'` merge $P$-almost surely
with respect to `P = hp.toMeasure`. -/
theorem blackwell_dubin_merging_normalizedSolomonoffMeasure_ae_computable
    {U U' : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) (hU' : IsUniversalMonotoneMachine U')
    {p : List Bool → ℝ} (hp : IsPreMeasure p) (ho : IsOpenMinded p)
    (hc : IsComputablePreMeasure p) :
    ∀ᵐ ω ∂hp.toMeasure, Filter.Tendsto
      (fun n ↦ totalVariationDist (condEvidenceMeasure (normalizedSolomonoffMeasure hU) n ω)
        (condEvidenceMeasure (normalizedSolomonoffMeasure hU') n ω))
      Filter.atTop (nhds 0) := by
  have hm1 := blackwell_dubin_merging_computable_normalizedSolomonoffMeasure hU hp ho hc
  have hm2 := blackwell_dubin_merging_computable_normalizedSolomonoffMeasure hU' hp ho hc
  filter_upwards [hm1, hm2] with ω hω1 hω2
  have hsum : Tendsto
      (fun n ↦ totalVariationDist (condEvidenceMeasure (normalizedSolomonoffMeasure hU) n ω)
          (condEvidenceMeasure hp.toMeasure n ω) +
        totalVariationDist (condEvidenceMeasure hp.toMeasure n ω)
          (condEvidenceMeasure (normalizedSolomonoffMeasure hU') n ω))
      atTop (nhds 0) := by
    simpa only [totalVariationDist_comm, add_zero] using hω1.add hω2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ totalVariationDist_nonneg _ _) (fun n ↦ ?_)
  exact totalVariationDist_triangle _ _ _

/-- **Blackwell–Dubin merging of normalized Solomonoff priors under absolute continuity**: when
`normalizedSolomonoffMeasure hU ≪ normalizedSolomonoffMeasure hU'`, their posteriors merge
`normalizedSolomonoffMeasure hU`-almost surely. -/
theorem blackwell_dubin_merging_normalizedSolomonoffMeasure
    {U U' : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) (hU' : IsUniversalMonotoneMachine U')
    (hac : normalizedSolomonoffMeasure hU ≪ normalizedSolomonoffMeasure hU') :
    ∀ᵐ ω ∂normalizedSolomonoffMeasure hU, Filter.Tendsto
      (fun n ↦ totalVariationDist (condEvidenceMeasure (normalizedSolomonoffMeasure hU) n ω)
        (condEvidenceMeasure (normalizedSolomonoffMeasure hU') n ω))
      Filter.atTop (nhds 0) :=
  blackwell_dubin_merging (isOpenMindedMeasure_normalizedSolomonoffMeasure hU)
    (isOpenMindedMeasure_normalizedSolomonoffMeasure hU') hac

/-- **Mutual merging of normalized Solomonoff priors**: when `normalizedSolomonoffMeasure hU` and
`normalizedSolomonoffMeasure hU'` are mutually absolutely continuous, their posteriors merge
almost surely under both measures. -/
theorem blackwell_dubin_merging_normalizedSolomonoffMeasure_mutual
    {U U' : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) (hU' : IsUniversalMonotoneMachine U')
    (hac₁ : normalizedSolomonoffMeasure hU ≪ normalizedSolomonoffMeasure hU')
    (hac₂ : normalizedSolomonoffMeasure hU' ≪ normalizedSolomonoffMeasure hU) :
    (∀ᵐ ω ∂normalizedSolomonoffMeasure hU, Filter.Tendsto
      (fun n ↦ totalVariationDist (condEvidenceMeasure (normalizedSolomonoffMeasure hU) n ω)
        (condEvidenceMeasure (normalizedSolomonoffMeasure hU') n ω))
      Filter.atTop (nhds 0)) ∧
    (∀ᵐ ω ∂normalizedSolomonoffMeasure hU', Filter.Tendsto
      (fun n ↦ totalVariationDist (condEvidenceMeasure (normalizedSolomonoffMeasure hU) n ω)
        (condEvidenceMeasure (normalizedSolomonoffMeasure hU') n ω))
      Filter.atTop (nhds 0)) :=
  blackwell_dubin_merging_mutual (isOpenMindedMeasure_normalizedSolomonoffMeasure hU)
    (isOpenMindedMeasure_normalizedSolomonoffMeasure hU') hac₁ hac₂

/-- **Merging of normalized Solomonoff priors under cylinder domination**: if
`c * Λ_U(x) ≤ Λ_{U'}(x)` for some `c > 0` and all `x`, then `Λ_U(· | E_n)` and `Λ_{U'}(· | E_n)`
merge `Λ_U`-almost surely. -/
theorem blackwell_dubin_merging_normalizedSolomonoffMeasure_of_domination
    {U U' : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) (hU' : IsUniversalMonotoneMachine U')
    (hdom : ∃ c : ℝ, 0 < c ∧ ∀ x : List Bool,
      c * normalizedSolomonoffPrior U x ≤ normalizedSolomonoffPrior U' x) :
    ∀ᵐ ω ∂normalizedSolomonoffMeasure hU, Filter.Tendsto
      (fun n ↦ totalVariationDist (condEvidenceMeasure (normalizedSolomonoffMeasure hU) n ω)
        (condEvidenceMeasure (normalizedSolomonoffMeasure hU') n ω))
      Filter.atTop (nhds 0) :=
  blackwell_dubin_merging_normalizedSolomonoffMeasure hU hU'
    (absolutelyContinuous_toMeasure_of_cylinder_domination
      (isPreMeasure_normalizedSolomonoffPrior hU)
      (isPreMeasure_normalizedSolomonoffPrior hU') hdom)

/-- **Deterministic merging along every computable sequence**: for any two universal monotone
machines `U` and `U'` and any computable sequence `ω : ℕ → Bool`, the posterior total variational
distance between `normalizedSolomonoffMeasure hU` and `normalizedSolomonoffMeasure hU'` converges
to `0` along `ω`. -/
theorem tendsto_totalVariationDist_normalizedSolomonoffMeasure_of_computable
    {U U' : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) (hU' : IsUniversalMonotoneMachine U')
    {ω : ℕ → Bool} (hω : Computable ω) :
    Filter.Tendsto
      (fun n ↦ totalVariationDist (condEvidenceMeasure (normalizedSolomonoffMeasure hU) n ω)
        (condEvidenceMeasure (normalizedSolomonoffMeasure hU') n ω))
      Filter.atTop (nhds 0) :=
  tendsto_totalVariationDist_condEvidenceMeasure_of_atom
    (normalizedSolomonoffMeasure_singleton_pos_of_computable hU hω)
    (normalizedSolomonoffMeasure_singleton_pos_of_computable hU' hω)

end ComputableDominationAndMerging

/-! ### 3. Semimeasure Domination vs. Recursive Normalization -/

section NormalizationCounterexample

/-- A strictly positive binary semimeasure $\mu : \mathcal{B}^* \to (0, 1]$ satisfying
$0 < \mu(x)$, $\mu(\varepsilon) \le 1$, and $\mu(x0) + \mu(x1) \le \mu(x)$ for all
$x \in \mathcal{B}^*$. -/
@[expose] def IsPositiveSemimeasure (μ : List Bool → ℝ) : Prop :=
  (∀ x : List Bool, 0 < μ x) ∧ μ [] ≤ 1 ∧
    ∀ x : List Bool, μ (x ++ [false]) + μ (x ++ [true]) ≤ μ x

/-- Definitional unfolding of `IsPositiveSemimeasure`. -/
theorem isPositiveSemimeasure_def (μ : List Bool → ℝ) :
    IsPositiveSemimeasure μ = ((∀ x : List Bool, 0 < μ x) ∧ μ [] ≤ 1 ∧
      ∀ x : List Bool, μ (x ++ [false]) + μ (x ++ [true]) ≤ μ x) := rfl

@[simp, grind =]
theorem isPositiveSemimeasure_iff {μ : List Bool → ℝ} :
    IsPositiveSemimeasure μ ↔ (∀ x : List Bool, 0 < μ x) ∧ μ [] ≤ 1 ∧
      ∀ x : List Bool, μ (x ++ [false]) + μ (x ++ [true]) ≤ μ x := Iff.rfl

/-- Every universal monotone machine induces a strictly positive semimeasure
`solomonoffSemimeasure U`. -/
theorem isPositiveSemimeasure_solomonoffSemimeasure
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U) :
    IsPositiveSemimeasure (solomonoffSemimeasure U) :=
  ⟨solomonoffSemimeasure_pos hU, solomonoffSemimeasure_le_one U [],
    solomonoffSemimeasure_add_children_le hU.1⟩

/-- One recursive normalization step computing `(x ++ [b], Λ_μ(x ++ [b]))` from
`(x, Λ_μ(x))`. -/
@[expose] noncomputable def normalizeSemimeasureStep
    (μ : List Bool → ℝ) (acc : List Bool × ℝ) (b : Bool) : List Bool × ℝ :=
  let nextTrue := acc.2 * (μ (acc.1 ++ [true]) / (μ (acc.1 ++ [false]) + μ (acc.1 ++ [true])))
  (acc.1 ++ [b], bif b then nextTrue else acc.2 - nextTrue)

/-- Definitional unfolding of `normalizeSemimeasureStep`. -/
theorem normalizeSemimeasureStep_def
    (μ : List Bool → ℝ) (acc : List Bool × ℝ) (b : Bool) :
    normalizeSemimeasureStep μ acc b =
      (acc.1 ++ [b], bif b then
        acc.2 * (μ (acc.1 ++ [true]) / (μ (acc.1 ++ [false]) + μ (acc.1 ++ [true])))
      else
        acc.2 - acc.2 * (μ (acc.1 ++ [true]) / (μ (acc.1 ++ [false]) + μ (acc.1 ++ [true])))) :=
  rfl

/-- Recursive normalization of a positive semimeasure `μ : List Bool → ℝ` to a pre-measure
on binary cylinders via Equation (3) `\eqref{normsolprior}`. -/
@[expose] noncomputable def normalizeSemimeasure (μ : List Bool → ℝ) (x : List Bool) : ℝ :=
  (x.foldl (normalizeSemimeasureStep μ) ([], 1)).2

/-- Definitional unfolding of `normalizeSemimeasure`. -/
theorem normalizeSemimeasure_def (μ : List Bool → ℝ) (x : List Bool) :
    normalizeSemimeasure μ x = (x.foldl (normalizeSemimeasureStep μ) ([], 1)).2 := rfl

private lemma normalizeSemimeasureStep_fst (μ : List Bool → ℝ) (x : List Bool) :
    (x.foldl (normalizeSemimeasureStep μ) ([], 1)).1 = x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [normalizeSemimeasureStep]; rw [ih]

@[simp, grind =]
theorem normalizeSemimeasure_nil (μ : List Bool → ℝ) :
    normalizeSemimeasure μ [] = 1 := rfl

@[simp, grind =]
theorem normalizeSemimeasure_append_true (μ : List Bool → ℝ) (x : List Bool) :
    normalizeSemimeasure μ (x ++ [true]) =
      normalizeSemimeasure μ x *
        (μ (x ++ [true]) / (μ (x ++ [false]) + μ (x ++ [true]))) := by
  rw [normalizeSemimeasure_def, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [normalizeSemimeasureStep]; rw [normalizeSemimeasureStep_fst]; rfl

@[simp, grind =]
theorem normalizeSemimeasure_append_false (μ : List Bool → ℝ) (x : List Bool) :
    normalizeSemimeasure μ (x ++ [false]) =
      normalizeSemimeasure μ x - normalizeSemimeasure μ (x ++ [true]) := by
  rw [normalizeSemimeasure_append_true, normalizeSemimeasure_def, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  dsimp only [normalizeSemimeasureStep]; rw [normalizeSemimeasureStep_fst]; rfl

theorem normalizeSemimeasure_append_false_eq {μ : List Bool → ℝ}
    (hμ : IsPositiveSemimeasure μ) (x : List Bool) :
    normalizeSemimeasure μ (x ++ [false]) =
      normalizeSemimeasure μ x *
        (μ (x ++ [false]) / (μ (x ++ [false]) + μ (x ++ [true]))) := by
  have hsum_pos : 0 < μ (x ++ [false]) + μ (x ++ [true]) :=
    add_pos (hμ.1 _) (hμ.1 _)
  rw [normalizeSemimeasure_append_false, normalizeSemimeasure_append_true]
  field_simp [hsum_pos.ne']; ring

/-- Recursive normalization maps every positive semimeasure to a pre-measure on binary
cylinders. -/
theorem isPreMeasure_normalizeSemimeasure {μ : List Bool → ℝ}
    (hμ : IsPositiveSemimeasure μ) :
    IsPreMeasure (normalizeSemimeasure μ) := by
  refine ⟨fun x ↦ ?_, normalizeSemimeasure_nil μ, fun x ↦ ?_⟩
  · induction x using List.reverseRecOn with
    | nil => rw [normalizeSemimeasure_nil]; exact zero_le_one
    | append_singleton xs b ih =>
      have hsum_pos : 0 < μ (xs ++ [false]) + μ (xs ++ [true]) :=
        add_pos (hμ.1 _) (hμ.1 _)
      cases b
      · rw [normalizeSemimeasure_append_false_eq hμ]
        exact mul_nonneg ih (div_nonneg (hμ.1 _).le hsum_pos.le)
      · rw [normalizeSemimeasure_append_true]
        exact mul_nonneg ih (div_nonneg (hμ.1 _).le hsum_pos.le)
  · rw [normalizeSemimeasure_append_false, sub_add_cancel]

private def cexStepRat (acc : ℚ × ℚ) : Bool → ℚ × ℚ
  | false => (acc.1 + 1, acc.2 * (1 / 2))
  | true => (acc.1 + 1, acc.2 * (1 / (2 * (acc.1 * acc.1 - 1))))

private def cexSemimeasure₁Rat (x : List Bool) : ℚ :=
  (x.foldl cexStepRat (2, 1)).2

private def cexSemimeasure₁ (x : List Bool) : ℝ :=
  (cexSemimeasure₁Rat x : ℝ)

private noncomputable def cexSemimeasure₂ (x : List Bool) : ℝ :=
  (1 / 2 : ℝ) ^ x.length

private lemma cexSemimeasure₁Rat_fst (x : List Bool) :
    (x.foldl cexStepRat (2, 1)).1 = (x.length : ℚ) + 2 := by
  induction x using List.reverseRecOn with
  | nil => norm_num
  | append_singleton xs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases b <;> dsimp only [cexStepRat] <;>
      rw [ih, List.length_append, List.length_singleton] <;>
      push_cast <;> ring

private lemma cexSemimeasure₁_nil : cexSemimeasure₁ [] = 1 := by
  dsimp only [cexSemimeasure₁, cexSemimeasure₁Rat]; norm_num

private lemma cexSemimeasure₁_append_false (x : List Bool) :
    cexSemimeasure₁ (x ++ [false]) = cexSemimeasure₁ x * (1 / 2) := by
  dsimp only [cexSemimeasure₁, cexSemimeasure₁Rat]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [cexStepRat]
  push_cast; rfl

private lemma cexSemimeasure₁_append_true (x : List Bool) :
    cexSemimeasure₁ (x ++ [true]) =
      cexSemimeasure₁ x * (1 / (2 * (((x.length : ℝ) + 2) ^ 2 - 1))) := by
  dsimp only [cexSemimeasure₁, cexSemimeasure₁Rat]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [cexStepRat]
  rw [cexSemimeasure₁Rat_fst]
  push_cast; ring

private lemma cexSemimeasure₁_pos (x : List Bool) : 0 < cexSemimeasure₁ x := by
  induction x using List.reverseRecOn with
  | nil => rw [cexSemimeasure₁_nil]; exact zero_lt_one
  | append_singleton xs b ih =>
    cases b
    · rw [cexSemimeasure₁_append_false]; positivity
    · rw [cexSemimeasure₁_append_true]
      have hden : (3 : ℝ) ≤ ((xs.length : ℝ) + 2) ^ 2 - 1 := by
        have hn : (0 : ℝ) ≤ (xs.length : ℝ) := Nat.cast_nonneg xs.length
        nlinarith
      positivity

private lemma isPositiveSemimeasure_cexSemimeasure₁ :
    IsPositiveSemimeasure cexSemimeasure₁ := by
  refine ⟨cexSemimeasure₁_pos, by rw [cexSemimeasure₁_nil], fun x ↦ ?_⟩
  rw [cexSemimeasure₁_append_false, cexSemimeasure₁_append_true, ← mul_add]
  have hden : (3 : ℝ) ≤ ((x.length : ℝ) + 2) ^ 2 - 1 := by
    have hn : (0 : ℝ) ≤ (x.length : ℝ) := Nat.cast_nonneg x.length
    nlinarith
  have hsum : (1 / 2 : ℝ) + 1 / (2 * (((x.length : ℝ) + 2) ^ 2 - 1)) ≤ 1 := by
    have hle : 1 / (2 * (((x.length : ℝ) + 2) ^ 2 - 1)) ≤ (1 / 6 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  exact mul_le_of_le_one_right (cexSemimeasure₁_pos x).le hsum

private lemma isPositiveSemimeasure_cexSemimeasure₂ :
    IsPositiveSemimeasure cexSemimeasure₂ := by
  refine ⟨fun x ↦ by dsimp only [cexSemimeasure₂]; positivity,
    by simp [cexSemimeasure₂], fun x ↦ ?_⟩
  dsimp only [cexSemimeasure₂]
  simp only [List.length_append, List.length_singleton, pow_succ]
  linarith

private lemma cexSemimeasure₁_le_cexSemimeasure₂ (x : List Bool) :
    cexSemimeasure₁ x ≤ cexSemimeasure₂ x := by
  induction x using List.reverseRecOn with
  | nil => rw [cexSemimeasure₁_nil]; simp [cexSemimeasure₂]
  | append_singleton xs b ih =>
    dsimp only [cexSemimeasure₂] at ih ⊢
    rw [List.length_append, List.length_singleton, pow_succ]
    cases b
    · rw [cexSemimeasure₁_append_false]
      exact mul_le_mul_of_nonneg_right ih (by norm_num)
    · rw [cexSemimeasure₁_append_true]
      have hden : (3 : ℝ) ≤ ((xs.length : ℝ) + 2) ^ 2 - 1 := by
        have hn : (0 : ℝ) ≤ (xs.length : ℝ) := Nat.cast_nonneg xs.length
        nlinarith
      have hfrac : 1 / (2 * (((xs.length : ℝ) + 2) ^ 2 - 1)) ≤ (1 / 2 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      calc cexSemimeasure₁ xs * (1 / (2 * (((xs.length : ℝ) + 2) ^ 2 - 1)))
          ≤ cexSemimeasure₁ xs * (1 / 2) :=
            mul_le_mul_of_nonneg_left hfrac (cexSemimeasure₁_pos xs).le
        _ ≤ (1 / 2 : ℝ) ^ xs.length * (1 / 2) :=
            mul_le_mul_of_nonneg_right ih (by norm_num)

private lemma computable_cexStepRat : Computable₂ cexStepRat := by
  have hsq : Computable (fun k : ℚ ↦ 1 / (2 * (k * k - 1))) :=
    Computability.computable_rat_div.comp (Computable.const 1)
      (Computability.computable_rat_mul.comp (Computable.const 2)
        (Computability.computable_rat_sub.comp
          (Computability.computable_rat_mul.comp Computable.id Computable.id)
          (Computable.const 1)))
  generalize hsq_eq : (fun k : ℚ ↦ 1 / (2 * (k * k - 1))) = f at hsq ⊢
  have hk : Computable (fun p : (ℚ × ℚ) × Bool ↦ p.1.1) :=
    Computable.fst.comp Computable.fst
  have hk1 : Computable (fun p : (ℚ × ℚ) × Bool ↦ p.1.1 + 1) :=
    Computability.computable_rat_add.comp hk (Computable.const 1)
  have hmul : Computable (fun p : (ℚ × ℚ) × Bool ↦
      p.1.2 * bif p.2 then f p.1.1 else (1 / 2)) :=
    Computability.computable_rat_mul.comp (Computable.snd.comp Computable.fst)
      (Computable.cond Computable.snd (hsq.comp hk) (Computable.const (1 / 2 : ℚ)))
  exact Computable₂.mk <| (hk1.pair hmul).of_eq fun ⟨acc, b⟩ ↦ by
    cases b <;> dsimp only [cexStepRat] <;> simp [← hsq_eq]

private lemma isComputableWordFn_cexSemimeasure₁ :
    IsComputableWordFn cexSemimeasure₁ := by
  refine ⟨fun x _ ↦ cexSemimeasure₁Rat x,
    (Computable.snd.comp (computable_list_foldl computable_cexStepRat (2, 1))).comp
      Computable.fst,
    fun x k hk ↦ ?_⟩
  dsimp only [cexSemimeasure₁]
  rw [sub_self, abs_zero]
  exact one_div_pos.mpr (Nat.cast_pos.mpr hk)

private lemma isComputableWordFn_cexSemimeasure₂ :
    IsComputableWordFn cexSemimeasure₂ := by
  refine ⟨fun x _ ↦ (1 / 2 : ℚ) ^ x.length,
    (Computability.computable_rat_pow.comp (Computable.const (1 / 2 : ℚ))
      Primrec.list_length.to_comp).comp Computable.fst,
    fun x k hk ↦ ?_⟩
  dsimp only [cexSemimeasure₂]
  push_cast
  rw [sub_self, abs_zero]
  exact one_div_pos.mpr (Nat.cast_pos.mpr hk)

private lemma normalizeSemimeasure_cexSemimeasure₁_replicate_false (n : ℕ) :
    normalizeSemimeasure cexSemimeasure₁ (List.replicate n false) =
      ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero =>
    rw [List.replicate_zero, normalizeSemimeasure_nil]
    norm_num
  | succ n ih =>
    rw [List.replicate_succ',
      normalizeSemimeasure_append_false_eq isPositiveSemimeasure_cexSemimeasure₁,
      ih, cexSemimeasure₁_append_false, cexSemimeasure₁_append_true, List.length_replicate]
    have hpos : 0 < cexSemimeasure₁ (List.replicate n false) := cexSemimeasure₁_pos _
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hden : (3 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 - 1 := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hden0 : ((n : ℝ) + 2) ^ 2 - 1 ≠ 0 := by linarith
    have hsum : 0 < cexSemimeasure₁ (List.replicate n false) * (1 / 2) +
        cexSemimeasure₁ (List.replicate n false) * (1 / (2 * (((n : ℝ) + 2) ^ 2 - 1))) := by
      positivity
    push_cast
    field_simp [hpos.ne', hn1.ne', hn2.ne', hden0, hsum.ne']
    ring

private lemma normalizeSemimeasure_cexSemimeasure₂ (x : List Bool) :
    normalizeSemimeasure cexSemimeasure₂ x = fairCoinPreMeasure x := by
  induction x using List.reverseRecOn with
  | nil => rw [normalizeSemimeasure_nil, fairCoinPreMeasure_def]; simp
  | append_singleton xs b ih =>
    have hstep : ∀ c : Bool,
        cexSemimeasure₂ (xs ++ [c]) = cexSemimeasure₂ xs * (1 / 2) := by
      intro c; dsimp only [cexSemimeasure₂]
      rw [List.length_append, List.length_singleton, pow_succ]
    have hpos : 0 < cexSemimeasure₂ xs := isPositiveSemimeasure_cexSemimeasure₂.1 xs
    cases b
    · rw [normalizeSemimeasure_append_false_eq isPositiveSemimeasure_cexSemimeasure₂, ih,
        hstep false, hstep true, fairCoinPreMeasure_def, fairCoinPreMeasure_def,
        List.length_append, List.length_singleton, pow_succ]
      field_simp [hpos.ne']; ring
    · rw [normalizeSemimeasure_append_true, ih,
        hstep false, hstep true, fairCoinPreMeasure_def, fairCoinPreMeasure_def,
        List.length_append, List.length_singleton, pow_succ]
      field_simp [hpos.ne']; ring

private lemma prefixList_const_false (n : ℕ) :
    ProbabilityTheory.prefixList n (fun _ : ℕ ↦ false) = List.replicate n false := by
  induction n with
  | zero => rw [ProbabilityTheory.prefixList_zero, List.replicate_zero]
  | succ n ih =>
    rw [ProbabilityTheory.prefixList_succ, ih, List.replicate_succ']

/-- **Counterexample to normalization preserving domination or absolute continuity**
(`solomonoff-dilemma-final.tex:204`, `arXiv:2206.06473v1`): there exist two computable, strictly
positive semimeasures $\mu_1, \mu_2$ with $\mu_1(x) \le \mu_2(x)$ for all $x \in \mathcal{B}^*$
(so $\mu_2$ dominates $\mu_1$) whose recursive normalizations $\bar{\mu}_1, \bar{\mu}_2$ fail
multiplicative domination ($\neg \exists c > 0, \forall x, c \bar{\mu}_1(x) \le \bar{\mu}_2(x)$)
and fail absolute continuity ($\neg (P_1 \ll P_2)$). -/
theorem not_domination_and_not_ac_normalizeSemimeasure :
    ∃ (μ₁ μ₂ : List Bool → ℝ) (hμ₁ : IsPositiveSemimeasure μ₁) (hμ₂ : IsPositiveSemimeasure μ₂),
      IsComputableWordFn μ₁ ∧ IsComputableWordFn μ₂ ∧
      (∀ x : List Bool, μ₁ x ≤ μ₂ x) ∧
      (¬ ∃ c : ℝ, 0 < c ∧
        ∀ x : List Bool, c * normalizeSemimeasure μ₁ x ≤ normalizeSemimeasure μ₂ x) ∧
      ¬ ((isPreMeasure_normalizeSemimeasure hμ₁).toMeasure ≪
        (isPreMeasure_normalizeSemimeasure hμ₂).toMeasure) := by
  refine ⟨cexSemimeasure₁, cexSemimeasure₂, isPositiveSemimeasure_cexSemimeasure₁,
    isPositiveSemimeasure_cexSemimeasure₂, isComputableWordFn_cexSemimeasure₁,
    isComputableWordFn_cexSemimeasure₂, cexSemimeasure₁_le_cexSemimeasure₂, ?_, ?_⟩
  · rintro ⟨c, hc_pos, hdom⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos hc_pos (by norm_num : (0 : ℝ) < 1 / 2))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hgt : (1 / 2 : ℝ) < normalizeSemimeasure cexSemimeasure₁ (List.replicate n false) := by
      rw [normalizeSemimeasure_cexSemimeasure₁_replicate_false,
        div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    have h2 : normalizeSemimeasure cexSemimeasure₂ (List.replicate n false) = (1 / 2 : ℝ) ^ n := by
      rw [normalizeSemimeasure_cexSemimeasure₂, fairCoinPreMeasure_def, List.length_replicate]
      norm_num
    have hle := hdom (List.replicate n false)
    rw [h2] at hle
    linarith [mul_lt_mul_of_pos_left hgt hc_pos]
  · intro hac
    let s₀ : ℕ → Bool := fun _ ↦ false
    let hp₁ := isPreMeasure_normalizeSemimeasure isPositiveSemimeasure_cexSemimeasure₁
    let hp₂ := isPreMeasure_normalizeSemimeasure isPositiveSemimeasure_cexSemimeasure₂
    have hge_half : (1 / 2 : ℝ) ≤ hp₁.toMeasure.real {s₀} := by
      refine ge_of_tendsto (tendsto_measureReal_wordCylinder_prefixList hp₁.toMeasure s₀)
        (Eventually.of_forall fun n ↦ ?_)
      rw [hp₁.toMeasure_real_wordCylinder, prefixList_const_false,
        normalizeSemimeasure_cexSemimeasure₁_replicate_false,
        div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    have h1_ne : hp₁.toMeasure {s₀} ≠ 0 := by
      intro h0
      have hreal : hp₁.toMeasure.real {s₀} = 0 := by simp [Measure.real_def, h0]
      linarith
    have h2_eq : Computability.fairCoinMeasure = hp₂.toMeasure := by
      refine hp₂.eq_toMeasure_of_forall_measureReal_wordCylinder fun x ↦ ?_
      rw [← toMeasure_fairCoinPreMeasure,
        isPreMeasure_fairCoinPreMeasure.toMeasure_real_wordCylinder,
        normalizeSemimeasure_cexSemimeasure₂]
    have h2_zero : hp₂.toMeasure {s₀} = 0 := by
      rw [← h2_eq]
      exact Computability.fairCoinMeasure_singleton s₀
    exact h1_ne (hac h2_zero)

end NormalizationCounterexample

end Papers.arxiv_2206_06473
