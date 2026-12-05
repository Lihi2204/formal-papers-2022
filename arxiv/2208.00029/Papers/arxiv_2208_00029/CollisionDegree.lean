module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Siddhartha Jain, "Communication
   Complexity of Collision", arXiv:2208.00029, https://arxiv.org/abs/2208.00029. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00029.Defs
import Papers.arxiv_2208_00029.CoppersmithRivlin
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Degree Lower Bound for Collision (`deg_{1/3}(Col_N) = Ω(N^{1/3})`)

Self-contained proof under standard Lean axioms of the Aaronson–Shi–Kutin lower bound
`deg_{1/3}(Col_N) = Ω(N^{1/3})` cited in Lemma 7 (`lem:lift`, `collision.tex:265-270`) of Mika Göös
and Siddhartha Jain, *Communication Complexity of Collision* (`arXiv:2208.00029`).

## Proof outline

1. **Aaronson–Shi–Kutin bivariate symmetrization** (`exists_symmetrization_poly`): averaging a
   degree-`d` polynomial `p` on `({0, 1}^n)^N` over the permutation-symmetrized `(m, a)`-collision
   distribution (`N - m` inputs 1-to-1 and `m` inputs `a`-to-1 on disjoint ranges, for `a ∣ m ≤ N`)
   yields a bivariate polynomial `Q(X₀, X₁)` of total degree at most `d` bounded by `4/3` on all
   valid `(m, a)`, with `Q(N, 1) ≤ 1/3` and `Q(N, 2) ≥ 2/3`.
2. **Exponential damping and Nisan–Szegedy**: applying `coppersmithRivlin_extrapolation` along
   `m = t * a` bounds `|Q(N, a)| ≤ (4/3) exp(25) exp(40 d² a / N)` for `1 ≤ a ≤ K := ⌊N / (2d)⌋`.
   Multiplying by `(1 - a / K)^(20 d)` gives a degree-`O(d)` polynomial bounded by `O(1)` on
   `{1, …, K}` with slope `≥ 1/5` on `[1, 2]`, so Nisan–Szegedy
   (`Polynomial.mul_le_sq_mul_of_le_abs_eval_derivative`) forces `K = O(d²)`, hence `N = O(d³)`.

## Main results

* `Papers.arxiv_2208_00029.col_approxDegree_lower_bound`:
  `2 ^ n ≤ 10 ^ 16 * (partialApproxDegree (1 / 3) (colBoolFn n)) ^ 3` for all `n ≥ 1`.
-/

public section

namespace Papers.arxiv_2208_00029

open Cslib Finset Polynomial
open scoped BigOperators NNReal

/-! ### Part 1: Aaronson–Shi–Kutin `(m, a)`-symmetrization -/

section Symmetrization

/-- Canonical `(m, a)`-collision function on `Fin N`: the first `N - m` inputs are mapped 1-to-1
to `0, …, N - m - 1`, and the remaining `m` inputs are mapped `a`-to-1 to
`N - m, …, N - m + m / a - 1`. -/
private def canonFn (N m a : ℕ) (hm : m ≤ N) (i : Fin N) : Fin N :=
  if _h : i.val < N - m then
    ⟨i.val, by omega⟩
  else
    ⟨(N - m) + (i.val - (N - m)) / a, by
      have hdiv : (i.val - (N - m)) / a < m := by
        have hlt : i.val - (N - m) < m := by omega
        exact (Nat.div_le_self _ a).trans_lt hlt
      omega⟩

/-- Fiber cardinality of `canonFn N m a` at any value `v : Fin N`. -/
private theorem card_fiber_canonFn {N m a : ℕ} (ha : 1 ≤ a) (hm : m ≤ N) (hdiv : a ∣ m)
    (v : Fin N) :
    #{i : Fin N | canonFn N m a hm i = v} =
      if v.val < N - m then 1 else if v.val < N - m + m / a then a else 0 := by
  split_ifs with h1 h2
  · have hfilt : (Finset.univ.filter fun i : Fin N => canonFn N m a hm i = v) = {v} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      unfold canonFn
      split_ifs with hi
      · constructor
        · intro h; ext; exact congrArg Fin.val h
        · intro h; subst h; rfl
      · constructor
        · intro h; exfalso
          have hval : N - m + (i.val - (N - m)) / a = v.val := congrArg Fin.val h
          have hge : N - m ≤ N - m + (i.val - (N - m)) / a := Nat.le_add_right _ _
          omega
        · intro h; subst h; omega
    rw [hfilt, Finset.card_singleton]
  · obtain ⟨q, rfl⟩ := hdiv
    have hq : a * q / a = q := Nat.mul_div_right q (by omega)
    have hdiv_lt : v.val - (N - a * q) < q := by omega
    have hbij : #{i : Fin N | canonFn N (a * q) a hm i = v} = Fintype.card (Fin a) := by
      refine Finset.card_bij
        (fun i _ => ⟨(i.val - (N - a * q)) % a, Nat.mod_lt _ (by omega)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ heq => ?_)
        (fun r _ => ?_)
      · have h1' := (Finset.mem_filter.mp hi₁).2
        have h2' := (Finset.mem_filter.mp hi₂).2
        unfold canonFn at h1' h2'
        split_ifs at h1' with hc1
        · exfalso; have := congrArg Fin.val h1'; dsimp at this; omega
        · split_ifs at h2' with hc2
          · exfalso; have := congrArg Fin.val h2'; dsimp at this; omega
          · have hv1 : (i₁.val - (N - a * q)) / a = v.val - (N - a * q) := by
              have hval : N - a * q + (i₁.val - (N - a * q)) / a = v.val := congrArg Fin.val h1'
              omega
            have hv2 : (i₂.val - (N - a * q)) / a = v.val - (N - a * q) := by
              have hval : N - a * q + (i₂.val - (N - a * q)) / a = v.val := congrArg Fin.val h2'
              omega
            have hrem : (i₁.val - (N - a * q)) % a = (i₂.val - (N - a * q)) % a :=
              congrArg Fin.val heq
            have heq_sub : i₁.val - (N - a * q) = i₂.val - (N - a * q) := by
              rw [← Nat.div_add_mod (i₁.val - (N - a * q)) a,
                ← Nat.div_add_mod (i₂.val - (N - a * q)) a, hv1, hv2, hrem]
            ext; omega
      · let idx : ℕ := (N - a * q) + (v.val - (N - a * q)) * a + r.val
        have hidx_lt : idx < N := by
          have hstep : (v.val - (N - a * q)) * a + r.val < q * a := by
            have : (v.val - (N - a * q) + 1) * a ≤ q * a := Nat.mul_le_mul_right a (by omega)
            nlinarith [r.isLt]
          have hcomm : q * a = a * q := mul_comm q a
          omega
        refine ⟨⟨idx, hidx_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · unfold canonFn
          have hge : ¬idx < N - a * q := by omega
          simp only [hge, ↓reduceDIte]
          ext; dsimp [idx]
          have hsub : (N - a * q + (v.val - (N - a * q)) * a + r.val) - (N - a * q) =
              r.val + (v.val - (N - a * q)) * a := by omega
          rw [hsub, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt r.isLt, zero_add]
          omega
        · ext; dsimp [idx]
          have hsub : (N - a * q + (v.val - (N - a * q)) * a + r.val) - (N - a * q) =
              r.val + (v.val - (N - a * q)) * a := by omega
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    simpa [Fintype.card_fin] using hbij
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    unfold canonFn at h
    split_ifs at h with hi
    · have := congrArg Fin.val h; dsimp at this; omega
    · obtain ⟨q, rfl⟩ := hdiv
      have hq : a * q / a = q := Nat.mul_div_right q (by omega)
      have hlt : (i.val - (N - a * q)) / a < q := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have hcomm : q * a = a * q := mul_comm q a
        omega
      have hval : N - a * q + (i.val - (N - a * q)) / a = v.val := congrArg Fin.val h
      omega

/-- The permutation-symmetrized expectation over `D_{m, a}`. -/
private noncomputable def avgMA (N m a : ℕ) (hm : m ≤ N)
    (F : (Fin N → Fin N) → ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
    F (fun i => τ (canonFn N m a hm (σ i)))) / ((N.factorial : ℝ) ^ 2)

/-- `avgMA` preserves uniform absolute bounds. -/
private theorem abs_avgMA_le {N m a : ℕ} (hm : m ≤ N)
    {F : (Fin N → Fin N) → ℝ} {B : ℝ} (hF : ∀ z, |F z| ≤ B) :
    |avgMA N m a hm F| ≤ B := by
  unfold avgMA
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hfac_pos, div_le_iff₀ hfac_pos]
  calc |∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          F (fun i => τ (canonFn N m a hm (σ i)))|
      ≤ ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          |F (fun i => τ (canonFn N m a hm (σ i)))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), ∑ _τ : Equiv.Perm (Fin N), B :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hF _
    _ = B * (N.factorial : ℝ) ^ 2 := by
        simp [Fintype.card_perm, Fintype.card_fin, sq]; ring

/-- Number of permutations `π : Perm α` agreeing with a given injective map `g : s → α` on a
subset `s : Finset α` equals `(|α| - #s)!`. -/
private theorem card_perm_restrict_eq {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (g : s → α) (hg : Function.Injective g) :
    #{π : Equiv.Perm α | ∀ x : s, π x = g x} = (Fintype.card α - s.card).factorial := by
  classical
  let t : Finset α := Finset.univ.image g
  have hcard_t : t.card = s.card := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_coe]
  have hcard_compl : Fintype.card {x : α // x ∉ s} = Fintype.card {y : α // y ∉ t} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, hcard_t]
  let e_compl : {x : α // x ∉ s} ≃ {y : α // y ∉ t} :=
    Fintype.equivOfCardEq hcard_compl
  let e_s : {x : α // x ∈ s} ≃ {y : α // y ∈ t} :=
    Equiv.ofBijective (fun x => ⟨g x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun x₁ x₂ h => hg (Subtype.ext_iff.mp h), fun ⟨y, hy⟩ => by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨x, rfl⟩⟩
  let π₀ : Equiv.Perm α :=
    (Equiv.sumCompl (· ∈ s)).symm.trans
      ((Equiv.sumCongr e_s e_compl).trans (Equiv.sumCompl (· ∈ t)))
  have hπ₀ : ∀ x : s, π₀ x = g x := fun x => by
    simp only [π₀, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos x.2, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    rfl
  have hbij : #{π : Equiv.Perm α | ∀ x : s, π x = g x} =
      Fintype.card (Equiv.Perm {x : α // x ∉ s}) := by
    refine Finset.card_bij
      (fun π hπ =>
        have hfix : ∀ x ∈ s, (π₀⁻¹ * π) x = x := fun x hx => by
          have h1 := (Finset.mem_filter.mp hπ).2 ⟨x, hx⟩
          simp [Equiv.Perm.mul_apply, h1, ← hπ₀ ⟨x, hx⟩]
        Equiv.Perm.subtypePerm (π₀⁻¹ * π) fun x => by
          constructor
          · intro hx hmem
            rw [hfix x hmem] at hx
            exact hx hmem
          · intro hx hmem
            have h1 := hfix ((π₀⁻¹ * π) x) hmem
            have h2 := (π₀⁻¹ * π).injective h1
            exact hx (h2 ▸ hmem))
      (fun _ _ => Finset.mem_univ _)
      (fun π₁ hπ₁ π₂ hπ₂ heq => ?_)
      (fun ρ _ => ?_)
    · apply mul_left_cancel (a := π₀⁻¹)
      ext x
      by_cases hx : x ∈ s
      · have h1 := (Finset.mem_filter.mp hπ₁).2 ⟨x, hx⟩
        have h2 := (Finset.mem_filter.mp hπ₂).2 ⟨x, hx⟩
        simp [Equiv.Perm.mul_apply, h1, h2]
      · have := congrArg (fun τ : Equiv.Perm {x : α // x ∉ s} => (τ ⟨x, hx⟩).1) heq
        simpa using this
    · refine ⟨π₀ * Equiv.Perm.ofSubtype ρ,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_⟩, ?_⟩
      · simp [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem ρ (not_not.mpr x.2),
          hπ₀ x]
      · ext ⟨x, hx⟩
        simp
  rw [hbij, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_coe]

/-- Number of injective functions from `s` into `t` equals `(#t).descFactorial #s`. -/
private theorem card_inj_fun {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) :
    #{f : s → t | Function.Injective f} = t.card.descFactorial s.card := by
  have hbij : #{f : s → t | Function.Injective f} = Fintype.card (s ↪ t) := by
    refine Finset.card_bij (fun f hf => ⟨f, (Finset.mem_filter.mp hf).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => by ext x; exact congrArg Subtype.val (congrArg (fun e : s ↪ t => e x) h))
      (fun e _ => ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, by ext; rfl⟩)
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]

/-- Count of pairs `(σ, τ) ∈ Perm(Fin N)²` realizing a fixed indicator pattern
`∀ j ∈ J, τ (canonFn (σ j)) = f j`. -/
private theorem card_perm_pair_pattern {N m a : ℕ} (ha : 1 ≤ a) (hm : m ≤ N) (hdiv : a ∣ m)
    (J : Finset (Fin N)) (f : Fin N → Fin N) :
    let W := J.image f
    let k : Fin N → ℕ := fun w => #{j ∈ J | f j = w}
    let W₁ := W.filter fun w => k w = 1
    (#{p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) |
        ∀ j ∈ J, p.2 (canonFn N m a hm (p.1 j)) = f j} : ℝ) =
      ∑ U ∈ W₁.powerset,
        (((N - W.card).factorial : ℝ) * ((N - J.card).factorial : ℝ)) *
          (((N - m).descFactorial U.card : ℕ) : ℝ) *
          (((m / a).descFactorial (W.card - U.card) : ℕ) : ℝ) *
          ∏ w ∈ W \ U, ((a.descFactorial (k w) : ℕ) : ℝ) := by
  classical
  intro W k W₁
  have hswap : #{p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) |
      ∀ j ∈ J, p.2 (canonFn N m a hm (p.1 j)) = f j} =
      ∑ τ : Equiv.Perm (Fin N),
        #{σ : Equiv.Perm (Fin N) | ∀ j ∈ J, canonFn N m a hm (σ j) = τ (f j)} := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.2⁻¹, p.1⟩) (fun p hp => ?_)
      (fun p₁ _ p₂ _ h => by
        have h1 : p₁.2⁻¹ = p₂.2⁻¹ := congrArg Sigma.fst h
        have h2 : p₁.1 = p₂.1 := by
          have := Sigma.mk.inj_iff.mp h
          exact eq_of_heq this.2
        exact Prod.ext h2 (inv_injective h1))
      (fun ⟨τ, σ⟩ h => ?_)
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      intro j hj
      rw [← hp j hj]
      exact (Equiv.symm_apply_apply p.2 _).symm
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
      refine ⟨(σ, τ⁻¹), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, by simp⟩
      rw [h j hj]
      exact Equiv.symm_apply_apply τ _
  have hcount_sigma (τ : Equiv.Perm (Fin N)) :
      #{σ : Equiv.Perm (Fin N) | ∀ j ∈ J, canonFn N m a hm (σ j) = τ (f j)} =
        (N - J.card).factorial *
          ∏ w ∈ W, (#{i : Fin N | canonFn N m a hm i = τ w}).descFactorial (k w) := by
    let G : Finset (J → Fin N) :=
      Finset.univ.filter fun g =>
        Function.Injective g ∧ ∀ j : J, canonFn N m a hm (g j) = τ (f j)
    have h1 : #{σ : Equiv.Perm (Fin N) | ∀ j ∈ J, canonFn N m a hm (σ j) = τ (f j)} =
        ∑ g ∈ G, #{σ : Equiv.Perm (Fin N) | ∀ j : J, σ j = g j} := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun σ : Equiv.Perm (Fin N) =>
          ∀ j ∈ J, canonFn N m a hm (σ j) = τ (f j))
        (t := G) (f := fun σ (j : J) => σ j) (fun σ hσ => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, G] at hσ ⊢
          exact ⟨fun j₁ j₂ h => Subtype.ext (σ.injective h), fun j => hσ j.1 j.2⟩)
      rw [hfib]
      refine Finset.sum_congr rfl fun g hg => ?_
      congr 1; ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, G] at hg ⊢
      exact ⟨fun h => h.2, fun h => ⟨fun j hj => by rw [h ⟨j, hj⟩]; exact hg.2 ⟨j, hj⟩, h⟩⟩
    have h2 : ∑ g ∈ G, #{σ : Equiv.Perm (Fin N) | ∀ j : J, σ j = g j} =
        G.card * (N - J.card).factorial := by
      have : ∀ g ∈ G, #{σ : Equiv.Perm (Fin N) | ∀ j : J, σ j = g j} = (N - J.card).factorial := by
        intro g hg
        simpa [Fintype.card_fin] using card_perm_restrict_eq J g (Finset.mem_filter.mp hg).2.1
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    let Jw (w : Fin N) : Finset (Fin N) := J.filter fun j => f j = w
    let Fw (w : Fin N) : Finset (Fin N) := Finset.univ.filter fun i => canonFn N m a hm i = τ w
    let tupleSet : Finset ((w : W) → (Jw w → Fw w)) :=
      Finset.univ.filter fun gs => ∀ w : W, Function.Injective (gs w)
    have hG_card : G.card = tupleSet.card := by
      refine Finset.card_bij
        (fun g hg w j => ⟨g ⟨j.1, (Finset.mem_filter.mp j.2).1⟩, by
          have hg' := (Finset.mem_filter.mp hg).2
          simp only [Fw, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hg'.2, (Finset.mem_filter.mp j.2).2]⟩)
        (fun g hg => by
          have hg' := (Finset.mem_filter.mp hg).2
          simp only [tupleSet, Finset.mem_filter, Finset.mem_univ, true_and]
          intro w j₁ j₂ h
          exact Subtype.ext (congrArg (Subtype.val (p := (· ∈ J))) (hg'.1 (Subtype.ext_iff.mp h))))
        (fun g₁ _ g₂ _ heq => by
          funext j
          have hw : f j.1 ∈ W := Finset.mem_image.mpr ⟨j.1, j.2, rfl⟩
          have hjw : j.1 ∈ Jw (f j.1) := Finset.mem_filter.mpr ⟨j.2, rfl⟩
          exact congrArg (fun fn : (w : W) → (Jw w → Fw w) => (fn ⟨f j.1, hw⟩ ⟨j.1, hjw⟩).1) heq)
        (fun gs hgs => by
          have hgs' := (Finset.mem_filter.mp hgs).2
          let g : J → Fin N := fun j =>
            (gs ⟨f j.1, Finset.mem_image.mpr ⟨j.1, j.2, rfl⟩⟩
              ⟨j.1, Finset.mem_filter.mpr ⟨j.2, rfl⟩⟩).1
          refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · intro j₁ j₂ h12
            have hfw1 : canonFn N m a hm (g j₁) = τ (f j₁.1) :=
              (Finset.mem_filter.mp (gs ⟨f j₁.1, _⟩ ⟨j₁.1, _⟩).2).2
            have hfw2 : canonFn N m a hm (g j₂) = τ (f j₂.1) :=
              (Finset.mem_filter.mp (gs ⟨f j₂.1, _⟩ ⟨j₂.1, _⟩).2).2
            have hf_eq : f j₁.1 = f j₂.1 := τ.injective (hfw1.symm.trans (h12 ▸ hfw2))
            let w : W := ⟨f j₁.1, Finset.mem_image.mpr ⟨j₁.1, j₁.2, rfl⟩⟩
            have hsub : ∀ (v : Fin N) (hv : v ∈ W) (hv2 : f j₂.1 = v),
                (gs ⟨f j₂.1, Finset.mem_image.mpr ⟨j₂.1, j₂.2, rfl⟩⟩
                  ⟨j₂.1, Finset.mem_filter.mpr ⟨j₂.2, rfl⟩⟩).1 =
                (gs ⟨v, hv⟩ ⟨j₂.1, Finset.mem_filter.mpr ⟨j₂.2, hv2⟩⟩).1 := by
              rintro v hv rfl; rfl
            have h2' : gs w ⟨j₁.1, Finset.mem_filter.mpr ⟨j₁.2, rfl⟩⟩ =
                gs w ⟨j₂.1, Finset.mem_filter.mpr ⟨j₂.2, hf_eq.symm⟩⟩ :=
              Subtype.ext (h12.trans (hsub w.1 w.2 hf_eq.symm))
            exact Subtype.ext (congrArg (Subtype.val (p := (· ∈ Jw w.1))) (hgs' w h2'))
          · intro j
            exact (Finset.mem_filter.mp (gs ⟨f j.1, _⟩ ⟨j.1, _⟩).2).2
          · funext w j
            apply Subtype.ext
            dsimp [g]
            have hw : f j.1 = w.1 := (Finset.mem_filter.mp j.2).2
            have hsub : ∀ (v : Fin N) (hv : v ∈ W) (hj : j.1 ∈ Jw v) (hEq : f j.1 = v),
                (gs ⟨f j.1, Finset.mem_image.mpr ⟨j.1, (Finset.mem_filter.mp hj).1, rfl⟩⟩
                  ⟨j.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, rfl⟩⟩).1 =
                (gs ⟨v, hv⟩ ⟨j.1, hj⟩).1 := by
              rintro v hv hj rfl; rfl
            exact hsub w.1 w.2 j.2 hw)
    have htuple : tupleSet.card = ∏ w ∈ W, (Fw w).card.descFactorial (k w) := by
      have hpi : tupleSet = Fintype.piFinset fun w : W =>
          Finset.univ.filter fun g : Jw w → Fw w => Function.Injective g := by
        ext gs; simp [tupleSet, Fintype.mem_piFinset]
      rw [hpi, Fintype.card_piFinset,
        Finset.prod_coe_sort W (fun w => #{g : Jw w → Fw w | Function.Injective g})]
      refine Finset.prod_congr rfl fun w _ => ?_
      simpa [Jw, k] using card_inj_fun (Jw w) (Fw w)
    rw [h1, h2, hG_card, htuple, mul_comm]
  rw [hswap]
  simp_rw [hcount_sigma]
  let L : Finset (Fin N) := Finset.univ.filter fun v => v.val < N - m
  let R : Finset (Fin N) := Finset.univ.filter fun v => N - m ≤ v.val ∧ v.val < N - m + m / a
  have hLcard : L.card = N - m := by
    have hbij : L.card = Fintype.card (Fin (N - m)) := by
      refine Finset.card_bij (fun v hv => ⟨v.val, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := N - m)) h))
        (fun x _ => ⟨⟨x.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩)
    simpa [Fintype.card_fin] using hbij
  have hRcard : R.card = m / a := by
    have hbij : R.card = Fintype.card (Fin (m / a)) := by
      refine Finset.card_bij (fun v hv => ⟨v.val - (N - m), by
          have := (Finset.mem_filter.mp hv).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun v₁ hv₁ v₂ hv₂ h => by
          have h1 := (Finset.mem_filter.mp hv₁).2
          have h2 := (Finset.mem_filter.mp hv₂).2
          have := congrArg Fin.val h; dsimp at this; ext; omega)
        (fun x _ => ⟨⟨(N - m) + x.val, by
          have : m / a ≤ m := Nat.div_le_self m a; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
          by ext; simp⟩)
    simpa [Fintype.card_fin] using hbij
  have hLR_disj : Disjoint L R :=
    Finset.disjoint_left.mpr fun v h1 h2 => by
      simp only [L, R, Finset.mem_filter] at h1 h2; omega
  have hterm_tau (τ : Equiv.Perm (Fin N)) :
      ((N - J.card).factorial *
        ∏ w ∈ W, (#{i : Fin N | canonFn N m a hm i = τ w}).descFactorial (k w) : ℕ) =
      if (∀ w ∈ W, τ w ∈ L ∨ τ w ∈ R) ∧ (∀ w ∈ W, τ w ∈ L → k w = 1) then
        (N - J.card).factorial * ∏ w ∈ W \ (W.filter fun w => τ w ∈ L), a.descFactorial (k w)
      else 0 := by
    split_ifs with hcond
    · congr 1
      have hsp : W = (W.filter fun w => τ w ∈ L) ∪ (W \ (W.filter fun w => τ w ∈ L)) := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]; tauto
      have hdj : Disjoint (W.filter fun w => τ w ∈ L) (W \ (W.filter fun w => τ w ∈ L)) :=
        disjoint_sdiff_self_right
      conv_lhs => rw [hsp, Finset.prod_union hdj]
      have h1 : ∏ w ∈ W.filter (fun w => τ w ∈ L),
          (#{i : Fin N | canonFn N m a hm i = τ w}).descFactorial (k w) = 1 := by
        refine Finset.prod_eq_one fun w hw => ?_
        obtain ⟨hwW, hwL⟩ := Finset.mem_filter.mp hw
        have hltL : (τ w).val < N - m := (Finset.mem_filter.mp hwL).2
        rw [card_fiber_canonFn ha hm hdiv (τ w)]
        simp only [hltL, ↓reduceIte, hcond.2 w hwW hwL]
        rfl
      rw [h1, one_mul]
      refine Finset.prod_congr rfl fun w hw => ?_
      obtain ⟨hwW, hwNotL⟩ := Finset.mem_sdiff.mp hw
      have hnotL : τ w ∉ L := fun hL => hwNotL (Finset.mem_filter.mpr ⟨hwW, hL⟩)
      have hR : τ w ∈ R := (hcond.1 w hwW).resolve_left hnotL
      have hR' := (Finset.mem_filter.mp hR).2
      rw [card_fiber_canonFn ha hm hdiv (τ w)]
      have hgeL : ¬(τ w).val < N - m := by omega
      simp only [hgeL, hR'.2, ↓reduceIte]
    · rw [mul_eq_zero]; right
      rw [Finset.prod_eq_zero_iff]
      by_cases h1 : ∀ w ∈ W, τ w ∈ L ∨ τ w ∈ R
      · have h2 : ¬∀ w ∈ W, τ w ∈ L → k w = 1 := fun h2 => hcond ⟨h1, h2⟩
        push Not at h2
        obtain ⟨w, hwW, hwL, hkw⟩ := h2
        have hkw_ge : 2 ≤ k w := by
          obtain ⟨j, hjJ, rfl⟩ := Finset.mem_image.mp hwW
          have hpos : 0 < k (f j) := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjJ, rfl⟩⟩
          omega
        refine ⟨w, hwW, ?_⟩
        have hltL : (τ w).val < N - m := (Finset.mem_filter.mp hwL).2
        rw [card_fiber_canonFn ha hm hdiv (τ w)]
        simp only [hltL, ↓reduceIte, Nat.descFactorial_eq_zero_iff_lt]
        omega
      · push Not at h1
        obtain ⟨w, hwW, hnotL, hnotR⟩ := h1
        have hkw_pos : 1 ≤ k w := by
          obtain ⟨j, hjJ, rfl⟩ := Finset.mem_image.mp hwW
          exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjJ, rfl⟩⟩
        refine ⟨w, hwW, ?_⟩
        simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
          not_and] at hnotL hnotR
        rw [card_fiber_canonFn ha hm hdiv (τ w)]
        have hgeL : ¬(τ w).val < N - m := by omega
        have hgeR : ¬(τ w).val < N - m + m / a := by omega
        simp only [hgeL, hgeR, ↓reduceIte, Nat.descFactorial_eq_zero_iff_lt]
        omega
  have hsum_nat :
      ∑ τ : Equiv.Perm (Fin N),
        (N - J.card).factorial *
          ∏ w ∈ W, (#{i : Fin N | canonFn N m a hm i = τ w}).descFactorial (k w) =
      ∑ U ∈ W₁.powerset,
        (N - W.card).factorial * (N - J.card).factorial *
          (N - m).descFactorial U.card * (m / a).descFactorial (W.card - U.card) *
          ∏ w ∈ W \ U, a.descFactorial (k w) := by
    simp_rw [hterm_tau]
    let validTau : Finset (Equiv.Perm (Fin N)) :=
      Finset.univ.filter fun τ => (∀ w ∈ W, τ w ∈ L ∨ τ w ∈ R) ∧ (∀ w ∈ W, τ w ∈ L → k w = 1)
    rw [← Finset.sum_filter
      (p := fun τ : Equiv.Perm (Fin N) =>
        (∀ w ∈ W, τ w ∈ L ∨ τ w ∈ R) ∧ (∀ w ∈ W, τ w ∈ L → k w = 1))]
    rw [← Finset.sum_fiberwise_of_maps_to (s := validTau)
      (g := fun τ : Equiv.Perm (Fin N) => W.filter fun w => τ w ∈ L)
      (t := W₁.powerset) (fun τ hτ => by
        have hτ' := (Finset.mem_filter.mp hτ).2
        rw [Finset.mem_powerset]
        intro w hw
        obtain ⟨hwW, hwL⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨hwW, hτ'.2 w hwW hwL⟩)]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUW₁ : U ⊆ W₁ := Finset.mem_powerset.mp hU
    have hUW : U ⊆ W := hUW₁.trans (Finset.filter_subset _ _)
    have hconst : ∀ τ ∈ validTau.filter (fun τ => W.filter (fun w => τ w ∈ L) = U),
        (N - J.card).factorial * ∏ w ∈ W \ (W.filter fun w => τ w ∈ L), a.descFactorial (k w) =
        (N - J.card).factorial * ∏ w ∈ W \ U, a.descFactorial (k w) := fun τ hτ => by
      rw [(Finset.mem_filter.mp hτ).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hcount_tau : (validTau.filter fun τ => W.filter (fun w => τ w ∈ L) = U).card =
        (N - W.card).factorial * (N - m).descFactorial U.card *
          (m / a).descFactorial (W.card - U.card) := by
      let injU := Finset.univ.filter fun g : U → L => Function.Injective g
      let injWU := Finset.univ.filter fun g : (W \ U : Finset (Fin N)) → R => Function.Injective g
      have hcard_prod : (injU ×ˢ injWU).card =
          (N - m).descFactorial U.card * (m / a).descFactorial (W.card - U.card) := by
        rw [Finset.card_product, card_inj_fun, card_inj_fun, hLcard, hRcard,
          Finset.card_sdiff_of_subset hUW]
      let proj (τ : Equiv.Perm (Fin N))
          (hτ : τ ∈ validTau.filter fun τ => W.filter (fun w => τ w ∈ L) = U) :
          (U → L) × ((W \ U : Finset (Fin N)) → R) :=
        (fun u => ⟨τ u.1, by
            have h1 := (Finset.mem_filter.mp hτ).2
            have hu : u.1 ∈ W.filter (fun w => τ w ∈ L) :=
              Eq.mpr (congrArg (fun S => u.1 ∈ S) h1) u.2
            exact (Finset.mem_filter.mp hu).2⟩,
         fun w => ⟨τ w.1, by
            have hvalid := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
            have h1 := (Finset.mem_filter.mp hτ).2
            have hwW : w.1 ∈ W := (Finset.mem_sdiff.mp w.2).1
            have hwNotU : w.1 ∉ U := (Finset.mem_sdiff.mp w.2).2
            have hwNotL : τ w.1 ∉ L := fun hL =>
              hwNotU (Eq.mp (congrArg (fun S => w.1 ∈ S) h1) (Finset.mem_filter.mpr ⟨hwW, hL⟩))
            exact (hvalid.1 w.1 hwW).resolve_left hwNotL⟩)
      let S_tau := validTau.filter fun τ => W.filter (fun w => τ w ∈ L) = U
      let f_map (p : (U → L) × ((W \ U : Finset (Fin N)) → R)) (w : W) : Fin N :=
        if hw : w.1 ∈ U then (p.1 ⟨w.1, hw⟩).1 else (p.2 ⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, hw⟩⟩).1
      have hfib_sum : S_tau.card =
          ∑ p ∈ injU ×ˢ injWU, #{τ : Equiv.Perm (Fin N) | ∀ w : W, τ w = f_map p w} := by
        have hdisj_union : ∀ p ∈ injU ×ˢ injWU,
            #{τ : Equiv.Perm (Fin N) | ∀ w : W, τ w = f_map p w} =
            #{τ ∈ S_tau | ∀ w : W, τ w = f_map p w} := fun p hp => by
          congr 1; ext τ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_tau, validTau]
          constructor
          · intro hτ
            refine ⟨⟨⟨fun w hw => ?_, fun w hw hwL => ?_⟩, ?_⟩, hτ⟩
            · rw [hτ ⟨w, hw⟩]; dsimp [f_map]
              split_ifs with hwu
              · exact Or.inl (p.1 ⟨w, hwu⟩).2
              · exact Or.inr (p.2 ⟨w, Finset.mem_sdiff.mpr ⟨hw, hwu⟩⟩).2
            · rw [hτ ⟨w, hw⟩] at hwL; dsimp [f_map] at hwL
              split_ifs at hwL with hwu
              · exact (Finset.mem_filter.mp (hUW₁ hwu)).2
              · exact absurd hwL (Finset.disjoint_right.mp hLR_disj
                  (p.2 ⟨w, Finset.mem_sdiff.mpr ⟨hw, hwu⟩⟩).2)
            · ext w
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hwW, hwL⟩
                rw [hτ ⟨w, hwW⟩] at hwL; dsimp [f_map] at hwL
                split_ifs at hwL with hwu
                · exact hwu
                · exact absurd hwL (Finset.disjoint_right.mp hLR_disj
                    (p.2 ⟨w, Finset.mem_sdiff.mpr ⟨hwW, hwu⟩⟩).2)
              · intro hwu
                refine ⟨hUW hwu, ?_⟩
                rw [hτ ⟨w, hUW hwu⟩]; simp [f_map, hwu]
          · exact And.right
        rw [Finset.sum_congr rfl hdisj_union, ← Finset.card_biUnion]
        · congr 1; ext τ
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro hτ
            refine ⟨proj τ hτ, ?_, hτ, fun w => ?_⟩
            · simp only [Finset.mem_product, injU, injWU, Finset.mem_filter, Finset.mem_univ,
                true_and, proj]
              exact ⟨fun u₁ u₂ h => Subtype.ext (τ.injective (Subtype.ext_iff.mp h)),
                fun w₁ w₂ h => Subtype.ext (τ.injective (Subtype.ext_iff.mp h))⟩
            · dsimp [f_map, proj]
              split_ifs <;> rfl
          · rintro ⟨_, _, hτ, _⟩; exact hτ
        · intro p₁ _ p₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro τ h1 h2
          have heq1 := (Finset.mem_filter.mp h1).2
          have heq2 := (Finset.mem_filter.mp h2).2
          apply hne
          ext u : 2
          · have h := (heq1 ⟨u.1, hUW u.2⟩).symm.trans (heq2 ⟨u.1, hUW u.2⟩)
            simpa [f_map, u.2] using h
          · have h := (heq1 ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩).symm.trans
              (heq2 ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩)
            simpa [f_map, (Finset.mem_sdiff.mp u.2).2] using h
      have hfib_const : ∀ p ∈ injU ×ˢ injWU,
          #{τ : Equiv.Perm (Fin N) | ∀ w : W, τ w = f_map p w} = (N - W.card).factorial := by
        intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        have hinj : Function.Injective (f_map p) := by
          intro w₁ w₂ h12
          dsimp [f_map] at h12
          split_ifs at h12 with h1 h2 h2
          · exact Subtype.ext (congrArg (Subtype.val : U → Fin N)
              ((Finset.mem_filter.mp hp1).2 (Subtype.ext h12)))
          · exfalso
            exact Finset.disjoint_left.mp hLR_disj (p.1 ⟨w₁.1, h1⟩).2
              (h12 ▸ (p.2 ⟨w₂.1, Finset.mem_sdiff.mpr ⟨w₂.2, h2⟩⟩).2)
          · exfalso
            exact Finset.disjoint_left.mp hLR_disj (p.1 ⟨w₂.1, h2⟩).2
              (h12.symm ▸ (p.2 ⟨w₁.1, Finset.mem_sdiff.mpr ⟨w₁.2, h1⟩⟩).2)
          · exact Subtype.ext (congrArg (Subtype.val : (W \ U : Finset (Fin N)) → Fin N)
              ((Finset.mem_filter.mp hp2).2 (Subtype.ext h12)))
        simpa [Fintype.card_fin] using card_perm_restrict_eq W (f_map p) hinj
      rw [hfib_sum, Finset.sum_congr rfl hfib_const, Finset.sum_const, smul_eq_mul,
        hcard_prod]
      ring
    rw [hcount_tau]
    ring
  exact_mod_cast hsum_nat

/-- Algebraic cancellation identity for the `a`-to-1 part. -/
private theorem descFactorial_div_mul_prod_eq {m a t : ℕ} (ha : 1 ≤ a) (hdiv : a ∣ m)
    (k : Fin t → ℕ) (hk : ∀ i, 1 ≤ k i) :
    (((m / a).descFactorial t : ℕ) : ℝ) * ∏ i : Fin t, ((a.descFactorial (k i) : ℕ) : ℝ) =
      ∏ i : Fin t, (((m : ℝ) - (i.val : ℝ) * (a : ℝ)) *
        ∏ l ∈ Finset.Ico 1 (k i), ((a : ℝ) - (l : ℝ))) := by
  obtain ⟨q, rfl⟩ := hdiv
  have hq : a * q / a = q := Nat.mul_div_right q (by omega)
  rw [hq]
  have hdesc (n : ℕ) (hn : 1 ≤ n) :
      ((a.descFactorial n : ℕ) : ℝ) = (a : ℝ) * ∏ l ∈ Finset.Ico 1 n, ((a : ℝ) - (l : ℝ)) := by
    have hgen : ∀ n : ℕ, ((a.descFactorial n : ℕ) : ℝ) =
        ∏ l ∈ Finset.range n, ((a : ℝ) - (l : ℝ)) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih, mul_comm]
        by_cases han : n ≤ a
        · rw [Nat.cast_sub han]
        · have hzero : ∏ l ∈ Finset.range n, ((a : ℝ) - (l : ℝ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : a < n)) (sub_self _)
          rw [hzero, zero_mul, zero_mul]
    rw [hgen n]
    have h0 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h0, Finset.prod_insert (by simp), Nat.cast_zero, sub_zero]
  have hq_prod : ((q.descFactorial t : ℕ) : ℝ) = ∏ i : Fin t, ((q : ℝ) - (i.val : ℝ)) := by
    have hgen : ∀ n : ℕ, ((q.descFactorial n : ℕ) : ℝ) =
        ∏ l ∈ Finset.range n, ((q : ℝ) - (l : ℝ)) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih, mul_comm]
        by_cases hqn : n ≤ q
        · rw [Nat.cast_sub hqn]
        · have hzero : ∏ l ∈ Finset.range n, ((q : ℝ) - (l : ℝ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : q < n)) (sub_self _)
          rw [hzero, zero_mul, zero_mul]
    rw [hgen t, ← Fin.prod_univ_eq_prod_range (fun l => (q : ℝ) - (l : ℝ)) t]
  rw [hq_prod]
  simp_rw [fun i => hdesc (k i) (hk i)]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  push_cast; ring

private theorem mvPoly_totalDegree_sum_le {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem mvPoly_totalDegree_sub {σ R : Type*} [CommRing R]
    (p q : MvPolynomial σ R) : (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  have hneg : (-q).totalDegree ≤ q.totalDegree := by
    rw [show -q = MvPolynomial.C (-1 : R) * q by simp]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl hneg)

private theorem mvPoly_totalDegree_prod_le {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- For any indicator monomial `M_{J, f}(z) = ∏_{j ∈ J} 1[z j = f j]` with `#J ≤ d`, there exists
a bivariate polynomial `Q ∈ MvPolynomial (Fin 2) ℝ` of total degree at most `d` matching
`avgMA N m a` on all valid `(m, a)` with `1 ≤ a`, `m ≤ N`, `a ∣ m`. -/
private theorem exists_mvPoly_avgMA_indicator {N d : ℕ} (J : Finset (Fin N)) (hJ : J.card ≤ d)
    (f : Fin N → Fin N) :
    ∃ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree ≤ d ∧
      ∀ (m a : ℕ) (_ha : 1 ≤ a) (hm : m ≤ N), a ∣ m →
        MvPolynomial.eval ![(m : ℝ), (a : ℝ)] Q =
          avgMA N m a hm (fun z => if ∀ j ∈ J, z j = f j then 1 else 0) := by
  classical
  let W := J.image f
  let k : Fin N → ℕ := fun w => #{j ∈ J | f j = w}
  let W₁ := W.filter fun w => k w = 1
  let termU (U : Finset (Fin N)) : MvPolynomial (Fin 2) ℝ :=
    let c : ℝ :=
      ((N - W.card).factorial : ℝ) * ((N - J.card).factorial : ℝ) / ((N.factorial : ℝ) ^ 2)
    let p1 : MvPolynomial (Fin 2) ℝ :=
      ∏ j ∈ Finset.range U.card,
        (MvPolynomial.C (N : ℝ) - MvPolynomial.X 0 - MvPolynomial.C (j : ℝ))
    let eWU : Fin (W \ U).card ≃ (W \ U : Finset (Fin N)) := (W \ U).equivFin.symm
    let p2 : MvPolynomial (Fin 2) ℝ :=
      ∏ i : Fin (W \ U).card,
        ((MvPolynomial.X 0 - MvPolynomial.C (i.val : ℝ) * MvPolynomial.X 1) *
          ∏ l ∈ Finset.Ico 1 (k (eWU i).1), (MvPolynomial.X 1 - MvPolynomial.C (l : ℝ)))
    MvPolynomial.C c * p1 * p2
  refine ⟨∑ U ∈ W₁.powerset, termU U, ?_, ?_⟩
  · refine mvPoly_totalDegree_sum_le _ _ d fun U hU => ?_
    have hUW₁ : U ⊆ W₁ := Finset.mem_powerset.mp hU
    have hUW : U ⊆ W := hUW₁.trans (Finset.filter_subset _ _)
    have hdeg_lin0 (j : ℕ) :
        (MvPolynomial.C (N : ℝ) - MvPolynomial.X (0 : Fin 2) -
          MvPolynomial.C (j : ℝ)).totalDegree ≤ 1 := by
      refine (mvPoly_totalDegree_sub _ _).trans
        (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
      exact (mvPoly_totalDegree_sub _ _).trans
        (max_le (by rw [MvPolynomial.totalDegree_C]; omega) (by simp))
    have hdeg_p1 :
        (∏ j ∈ Finset.range U.card,
          (MvPolynomial.C (N : ℝ) - MvPolynomial.X (0 : Fin 2) -
            MvPolynomial.C (j : ℝ))).totalDegree ≤ U.card := by
      refine (mvPoly_totalDegree_prod_le _ _).trans ?_
      calc ∑ j ∈ Finset.range U.card, _
          ≤ ∑ _j ∈ Finset.range U.card, 1 := Finset.sum_le_sum fun j _ => hdeg_lin0 j
        _ = U.card := by simp
    let eWU : Fin (W \ U).card ≃ (W \ U : Finset (Fin N)) := (W \ U).equivFin.symm
    have hdeg_lin1 (i : ℕ) :
        (MvPolynomial.X (0 : Fin 2) -
          MvPolynomial.C (i : ℝ) * MvPolynomial.X 1).totalDegree ≤ 1 := by
      refine (mvPoly_totalDegree_sub _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; simp)
    have hdeg_lin2 (l : ℕ) :
        (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (l : ℝ)).totalDegree ≤ 1 :=
      (mvPoly_totalDegree_sub _ _).trans
        (max_le (by simp) (by rw [MvPolynomial.totalDegree_C]; omega))
    have hdeg_p2 :
        (∏ i : Fin (W \ U).card,
          ((MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (i.val : ℝ) * MvPolynomial.X 1) *
            ∏ l ∈ Finset.Ico 1 (k (eWU i).1),
              (MvPolynomial.X 1 - MvPolynomial.C (l : ℝ)))).totalDegree ≤
          ∑ w ∈ W \ U, k w := by
      refine (mvPoly_totalDegree_prod_le _ _).trans ?_
      have hterm_deg (i : Fin (W \ U).card) :
          ((MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (i.val : ℝ) * MvPolynomial.X 1) *
            ∏ l ∈ Finset.Ico 1 (k (eWU i).1),
              (MvPolynomial.X 1 - MvPolynomial.C (l : ℝ))).totalDegree ≤ k (eWU i).1 := by
        have hkw : 1 ≤ k (eWU i).1 := by
          have hwW : (eWU i).1 ∈ W := (Finset.mem_sdiff.mp (eWU i).2).1
          obtain ⟨j, hjJ, hjf⟩ := Finset.mem_image.mp hwW
          exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjJ, hjf⟩⟩
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hpr : (∏ l ∈ Finset.Ico 1 (k (eWU i).1),
            (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (l : ℝ))).totalDegree ≤
            k (eWU i).1 - 1 := by
          refine (mvPoly_totalDegree_prod_le _ _).trans ?_
          calc ∑ l ∈ Finset.Ico 1 (k (eWU i).1), _
              ≤ ∑ _l ∈ Finset.Ico 1 (k (eWU i).1), 1 := Finset.sum_le_sum fun l _ => hdeg_lin2 l
            _ = k (eWU i).1 - 1 := by simp
        have h1 := hdeg_lin1 i.val
        omega
      calc ∑ i : Fin (W \ U).card, _
          ≤ ∑ i : Fin (W \ U).card, k (eWU i).1 := Finset.sum_le_sum fun i _ => hterm_deg i
        _ = ∑ w ∈ W \ U, k w := by
            rw [← Finset.sum_coe_sort (W \ U) k]
            exact Fintype.sum_equiv eWU _ _ fun _ => rfl
    have hsum_k : U.card + ∑ w ∈ W \ U, k w = J.card := by
      have hU_sum : U.card = ∑ w ∈ U, k w := by
        have h1 : ∀ w ∈ U, k w = 1 := fun w hw => (Finset.mem_filter.mp (hUW₁ hw)).2
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hU_sum, ← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hUW]
      exact (Finset.card_eq_sum_card_fiberwise fun j hj => Finset.mem_image_of_mem f hj).symm
    have hdeg_cp1 :
        (MvPolynomial.C (((N - W.card).factorial : ℝ) * ((N - J.card).factorial : ℝ) /
            ((N.factorial : ℝ) ^ 2)) *
          ∏ j ∈ Finset.range U.card,
            (MvPolynomial.C (N : ℝ) - MvPolynomial.X (0 : Fin 2) -
              MvPolynomial.C (j : ℝ))).totalDegree ≤ U.card := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact hdeg_p1
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    exact (Nat.add_le_add hdeg_cp1 hdeg_p2).trans (by omega)
  · intro m a ha hm hdiv
    rw [map_sum]
    have havg : avgMA N m a hm (fun z => if ∀ j ∈ J, z j = f j then 1 else 0) =
        (#{p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) |
          ∀ j ∈ J, p.2 (canonFn N m a hm (p.1 j)) = f j} : ℝ) / ((N.factorial : ℝ) ^ 2) := by
      unfold avgMA
      congr 1
      rw [← Fintype.sum_prod_type', Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => by dsimp only; split_ifs <;> simp
    rw [havg, card_perm_pair_pattern ha hm hdiv J f, Finset.sum_div]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUW₁ : U ⊆ W₁ := Finset.mem_powerset.mp hU
    have hUW : U ⊆ W := hUW₁.trans (Finset.filter_subset _ _)
    dsimp only [termU]
    simp only [map_mul, map_prod, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hp1 : ∏ j ∈ Finset.range U.card, ((N : ℝ) - (m : ℝ) - (j : ℝ)) =
        (((N - m).descFactorial U.card : ℕ) : ℝ) := by
      have hgen : ∀ n : ℕ, (((N - m).descFactorial n : ℕ) : ℝ) =
          ∏ l ∈ Finset.range n, ((N : ℝ) - (m : ℝ) - (l : ℝ)) := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih, mul_comm]
          by_cases hnm : n ≤ N - m
          · rw [Nat.cast_sub hnm, Nat.cast_sub hm]
          · have hzero : ∏ l ∈ Finset.range n, ((N : ℝ) - (m : ℝ) - (l : ℝ)) = 0 := by
              refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : N - m < n)) ?_
              rw [Nat.cast_sub hm]; ring
            rw [hzero, zero_mul, zero_mul]
      exact (hgen U.card).symm
    let eWU : Fin (W \ U).card ≃ (W \ U : Finset (Fin N)) := (W \ U).equivFin.symm
    have hp2 : ∏ i : Fin (W \ U).card,
        (((m : ℝ) - (i.val : ℝ) * (a : ℝ)) *
          ∏ l ∈ Finset.Ico 1 (k (eWU i).1), ((a : ℝ) - (l : ℝ))) =
        (((m / a).descFactorial (W.card - U.card) : ℕ) : ℝ) *
          ∏ w ∈ W \ U, ((a.descFactorial (k w) : ℕ) : ℝ) := by
      have hcard_sdiff : (W \ U).card = W.card - U.card := Finset.card_sdiff_of_subset hUW
      have hk_pos : ∀ i : Fin (W \ U).card, 1 ≤ k (eWU i).1 := fun i => by
        obtain ⟨j, hjJ, hjf⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp (eWU i).2).1
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjJ, hjf⟩⟩
      rw [← hcard_sdiff, ← descFactorial_div_mul_prod_eq ha hdiv (fun i => k (eWU i).1) hk_pos]
      congr 1
      rw [← Finset.prod_coe_sort (W \ U) (fun w => ((a.descFactorial (k w) : ℕ) : ℝ))]
      exact Fintype.prod_equiv eWU _ _ fun _ => rfl
    rw [hp1, hp2]
    ring

/-- Lifting `exists_mvPoly_avgMA_indicator` to any polynomial `f ∈ lowDegree d` on
`Fin (2^n) × Fin n → Bool` via linearity (`Submodule.span_induction`). -/
private theorem exists_mvPoly_avgMA_lowDegree {n d : ℕ}
    {f : (Fin (2 ^ n) × Fin n → Bool) → ℝ}
    (hf : f ∈ BitString.lowDegree ℝ (Fin (2 ^ n) × Fin n) d) :
    ∃ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree ≤ d ∧
      ∀ (m a : ℕ) (_ha : 1 ≤ a) (hm : m ≤ 2 ^ n), a ∣ m →
        MvPolynomial.eval ![(m : ℝ), (a : ℝ)] Q =
          avgMA (2 ^ n) m a hm (fun z => f fun q => (BitString.equivFin n).symm (z q.1) q.2) := by
  classical
  let N := 2 ^ n
  let enc : (Fin N → Fin N) → (Fin N × Fin n → Bool) :=
    fun z q => (BitString.equivFin n).symm (z q.1) q.2
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    let J : Finset (Fin N) := S.image Prod.fst
    have hJ : J.card ≤ d := Finset.card_image_le.trans hS
    let compat : Finset (J → Fin N) :=
      Finset.univ.filter fun g =>
        ∀ (q : Fin N × Fin n) (hq : q ∈ S),
          (BitString.equivFin n).symm (g ⟨q.1, Finset.mem_image_of_mem _ hq⟩) q.2 = true
    have hdecomp (z : Fin N → Fin N) :
        BitString.monomial ℝ S (enc z) =
          ∑ g ∈ compat,
            if ∀ j ∈ J, z j = (if hj : j ∈ J then g ⟨j, hj⟩ else ⟨0, by positivity⟩)
            then (1 : ℝ) else 0 := by
      rw [BitString.monomial_apply]
      let gz : J → Fin N := fun j => z j.1
      have hunique (g : J → Fin N) :
          (∀ j ∈ J, z j = if hj : j ∈ J then g ⟨j, hj⟩ else ⟨0, by positivity⟩) ↔ g = gz := by
        constructor
        · intro h; funext ⟨j, hj⟩; simpa [gz, hj] using (h j hj).symm
        · rintro rfl j hj; simp [gz, hj]
      simp_rw [hunique]
      by_cases hsat : ∀ q ∈ S, enc z q = true
      · simp only [eq_true hsat, ↓reduceIte]
        have hmem : gz ∈ compat :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => hsat q hq⟩
        rw [Finset.sum_eq_single gz (fun g _ hne => by simp [hne]) (fun h => absurd hmem h)]
        simp
      · simp only [hsat, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun g hg => ?_
        have hne : g ≠ gz := by
          rintro rfl
          exact hsat (Finset.mem_filter.mp hg).2
        simp [hne]
    have hterm (g : J → Fin N) :
        ∃ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree ≤ d ∧
          ∀ (m a : ℕ) (_ha : 1 ≤ a) (hm : m ≤ N), a ∣ m →
            MvPolynomial.eval ![(m : ℝ), (a : ℝ)] Q =
              avgMA N m a hm (fun z =>
                if ∀ j ∈ J, z j = (if hj : j ∈ J then g ⟨j, hj⟩ else ⟨0, by positivity⟩)
                then 1 else 0) :=
      exists_mvPoly_avgMA_indicator J hJ
        (fun j => if hj : j ∈ J then g ⟨j, hj⟩ else ⟨0, by positivity⟩)
    choose Qg hQg_deg hQg_eval using hterm
    refine ⟨∑ g ∈ compat, Qg g,
      mvPoly_totalDegree_sum_le _ _ d fun g _ => hQg_deg g,
      fun m a ha hm hdiv => ?_⟩
    rw [map_sum]
    simp_rw [fun g => hQg_eval g m a ha hm hdiv, avgMA, ← Finset.sum_div]
    congr 1
    have hsum_enc :
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          BitString.monomial ℝ S (fun q => (BitString.equivFin n).symm
            (τ (canonFn N m a hm (σ q.1))) q.2) =
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          ∑ g ∈ compat,
            if ∀ j ∈ J, τ (canonFn N m a hm (σ j)) =
              (if hj : j ∈ J then g ⟨j, hj⟩ else ⟨0, by positivity⟩)
            then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ =>
        hdecomp (fun j => τ (canonFn N m a hm (σ j)))
    rw [hsum_enc, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun τ _ => rfl)
  | zero =>
    refine ⟨0, by simp, fun m a _ hm _ => by simp [avgMA]⟩
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    obtain ⟨Q₁, hQ₁d, hQ₁e⟩ := ih₁
    obtain ⟨Q₂, hQ₂d, hQ₂e⟩ := ih₂
    refine ⟨Q₁ + Q₂, (MvPolynomial.totalDegree_add _ _).trans (max_le hQ₁d hQ₂d),
      fun m a ha hm hdiv => ?_⟩
    rw [map_add, hQ₁e m a ha hm hdiv, hQ₂e m a ha hm hdiv, avgMA, avgMA, avgMA, ← add_div]
    congr 1
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  | smul c f _ ih =>
    obtain ⟨Q, hQd, hQe⟩ := ih
    refine ⟨MvPolynomial.C c * Q,
      (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hQd),
      fun m a ha hm hdiv => ?_⟩
    rw [map_mul, MvPolynomial.eval_C, hQe m a ha hm hdiv, avgMA, avgMA, mul_div_assoc']
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

private theorem colBoolFn_enc_eq (n : ℕ) (z : Fin (2 ^ n) → Fin (2 ^ n)) :
    colBoolFn n (fun q => (BitString.equivFin n).symm (z q.1) q.2) = colFn z := by
  have h1 : IsOneToOne (fun (j : Fin (2 ^ n)) (i : Fin n) =>
      (BitString.equivFin n).symm (z j) i) ↔ IsOneToOne z := by
    simp only [isOneToOne_iff_card_fiber]
    refine forall_congr' fun i =>
      iff_of_eq (congrArg (· = 1) (congrArg Finset.card (Finset.filter_congr fun j _ => ?_)))
    exact ⟨fun h => (BitString.equivFin n).symm.injective h, fun h => by rw [h]⟩
  have h2 : IsTwoToOne (fun (j : Fin (2 ^ n)) (i : Fin n) =>
      (BitString.equivFin n).symm (z j) i) ↔ IsTwoToOne z := by
    simp only [isTwoToOne_iff_card_fiber]
    refine forall_congr' fun i =>
      iff_of_eq (congrArg (· = 2) (congrArg Finset.card (Finset.filter_congr fun j _ => ?_)))
    exact ⟨fun h => (BitString.equivFin n).symm.injective h, fun h => by rw [h]⟩
  rw [colBoolFn_apply]
  exact colFn_eq_of_iff h1 h2

/-- **Aaronson–Shi–Kutin bivariate symmetrization**: any real polynomial `p` of degree at most `d`
on `({0, 1}^n)^N` (`N = 2 ^ n`, `n ≥ 1`) that `1/3`-approximates `Col_N` averages over `D_{m, a}`
to a bivariate polynomial `Q(X₀, X₁)` of total degree at most `d` such that `|Q(m, a)| ≤ 4/3` for
all valid `(m, a)`, `Q(N, 1) ≤ 1/3`, and `Q(N, 2) ≥ 2/3`. -/
private theorem exists_symmetrization_poly {n d : ℕ} (hn : 1 ≤ n)
    {p : (Fin (2 ^ n) × Fin n → Bool) → ℝ} (hp : p ∈ BitString.lowDegree ℝ (Fin (2 ^ n) × Fin n) d)
    (happrox : IsPartialApprox (1 / 3) (colBoolFn n) p) :
    ∃ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree ≤ d ∧
      (∀ (m a : ℕ), 1 ≤ a → m ≤ 2 ^ n → a ∣ m →
        |MvPolynomial.eval ![(m : ℝ), (a : ℝ)] Q| ≤ 4 / 3) ∧
      MvPolynomial.eval ![((2 ^ n : ℕ) : ℝ), 1] Q ≤ 1 / 3 ∧
      2 / 3 ≤ MvPolynomial.eval ![((2 ^ n : ℕ) : ℝ), 2] Q := by
  let enc : (Fin (2 ^ n) → Fin (2 ^ n)) → (Fin (2 ^ n) × Fin n → Bool) :=
    fun z q => (BitString.equivFin n).symm (z q.1) q.2
  obtain ⟨Q, hQdeg, hQeval⟩ := exists_mvPoly_avgMA_lowDegree hp
  have hp_all : ∀ x, |p x| ≤ 4 / 3 := fun x => by
    cases hfx : colBoolFn n x with
    | none =>
      have := happrox.2 x hfx
      norm_num at this
      exact this
    | some b =>
      have := happrox.1 x b hfx
      cases b <;> simp only [BitString.bitVal_false, BitString.bitVal_true, sub_zero,
        NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at this
      · exact this.trans (by norm_num)
      · rw [abs_le] at this ⊢; constructor <;> linarith
  refine ⟨Q, hQdeg, ?_, ?_, ?_⟩
  · intro m a ha hm hdiv
    rw [hQeval m a ha hm hdiv]
    exact abs_avgMA_le hm fun z => hp_all (enc z)
  · have h1 := hQeval (2 ^ n) 1 le_rfl le_rfl (one_dvd _)
    rw [Nat.cast_one] at h1
    rw [h1]
    unfold avgMA
    rw [div_le_iff₀ (by positivity)]
    have hcan1 : ∀ x : Fin (2 ^ n), canonFn (2 ^ n) (2 ^ n) 1 le_rfl x = x := fun x => by
      ext
      simp only [canonFn, Nat.sub_self, Nat.not_lt_zero, ↓reduceDIte, zero_add, Nat.sub_zero,
        Nat.div_one]
    have hle : ∀ σ τ : Equiv.Perm (Fin (2 ^ n)),
        p (enc (fun i => τ (canonFn (2 ^ n) (2 ^ n) 1 le_rfl (σ i)))) ≤ 1 / 3 := fun σ τ => by
      have hfun : (fun i : Fin (2 ^ n) => τ (canonFn (2 ^ n) (2 ^ n) 1 le_rfl (σ i))) =
          fun i => τ (σ i) := funext fun i => by rw [hcan1]
      rw [hfun]
      have h11 : IsOneToOne (fun i : Fin (2 ^ n) => τ (σ i)) := by
        rw [isOneToOne_iff_injective]
        intro i₁ i₂ h
        exact σ.injective (τ.injective h)
      have hcb : colBoolFn n (enc (fun i => τ (σ i))) = some false :=
        (colBoolFn_enc_eq n (fun i => τ (σ i))).trans (colFn_eq_some_false_iff.mpr h11)
      have ha' := happrox.1 (enc (fun i => τ (σ i))) false hcb
      simp only [BitString.bitVal_false, sub_zero, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat] at ha'
      exact (le_abs_self _).trans ha'
    refine (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => hle σ τ).trans_eq ?_
    simp [Fintype.card_perm, Fintype.card_fin, sq]
    ring
  · have h2div : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega : n ≠ 0)
    have h2 := hQeval (2 ^ n) 2 (by omega) le_rfl h2div
    rw [Nat.cast_ofNat] at h2
    rw [h2]
    unfold avgMA
    rw [le_div_iff₀ (by positivity)]
    have hge : ∀ σ τ : Equiv.Perm (Fin (2 ^ n)),
        (2 / 3 : ℝ) ≤ p (enc (fun i => τ (canonFn (2 ^ n) (2 ^ n) 2 le_rfl (σ i)))) :=
      fun σ τ => by
      let z : Fin (2 ^ n) → Fin (2 ^ n) := fun i => τ (canonFn (2 ^ n) (2 ^ n) 2 le_rfl (σ i))
      have h21 : IsTwoToOne z := by
        intro i
        have hbij : #{j : Fin (2 ^ n) | z j = z i} =
            #{j' : Fin (2 ^ n) | canonFn (2 ^ n) (2 ^ n) 2 le_rfl j' =
              canonFn (2 ^ n) (2 ^ n) 2 le_rfl (σ i)} := by
          refine Finset.card_bij (fun j _ => σ j) (fun j hj => ?_)
            (fun _ _ _ _ h => σ.injective h) (fun j' hj' => ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, z] at hj ⊢
            exact τ.injective hj
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
            exact ⟨σ⁻¹ j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [z, hj']⟩, by simp⟩
        rw [hbij, card_fiber_canonFn (by omega) le_rfl h2div]
        have hlt : (canonFn (2 ^ n) (2 ^ n) 2 le_rfl (σ i)).val < 2 ^ n / 2 := by
          unfold canonFn
          simp only [Nat.sub_self, Nat.not_lt_zero, ↓reduceDIte, zero_add, Nat.sub_zero]
          exact Nat.div_lt_div_of_lt_of_dvd h2div (σ i).isLt
        simp only [Nat.sub_self, Nat.not_lt_zero, zero_add, hlt, ↓reduceIte]
      have hcb : colBoolFn n (enc z) = some true :=
        (colBoolFn_enc_eq n z).trans
          ((@colFn_eq_some_true_iff _ _ _ ⟨⟨0, by positivity⟩⟩ _).mpr h21)
      have ha' := happrox.1 (enc z) true hcb
      simp only [BitString.bitVal_true, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
        abs_le] at ha'
      linarith
    calc (2 / 3 : ℝ) * (((2 ^ n).factorial : ℝ)) ^ 2
        = ∑ _σ : Equiv.Perm (Fin (2 ^ n)), ∑ _τ : Equiv.Perm (Fin (2 ^ n)), (2 / 3 : ℝ) := by
          simp [Fintype.card_perm, Fintype.card_fin, sq]; ring
      _ ≤ ∑ σ : Equiv.Perm (Fin (2 ^ n)), ∑ τ : Equiv.Perm (Fin (2 ^ n)),
            p (enc (fun i => τ (canonFn (2 ^ n) (2 ^ n) 2 le_rfl (σ i)))) :=
          Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => hge σ τ

end Symmetrization

/-! ### Part 2: Main theorem `deg_{1/3}(Col_N) = Ω(N^{1/3})` -/

/-- Specializing a bivariate polynomial `Q(X₀, X₁)` of total degree `≤ d` along an affine line
`t ↦ (c₀ + c₁ t, d₀ + d₁ t)` yields a univariate polynomial of degree `≤ d`. -/
private theorem exists_univariate_of_mvPoly {d : ℕ} (Q : MvPolynomial (Fin 2) ℝ)
    (hQ : Q.totalDegree ≤ d) (c₀ c₁ d₀ d₁ : ℝ) :
    ∃ q : ℝ[X], q.natDegree ≤ d ∧
      ∀ t : ℝ, q.eval t = MvPolynomial.eval ![c₀ + c₁ * t, d₀ + d₁ * t] Q := by
  let L : Fin 2 → ℝ[X] := ![C c₀ + C c₁ * X, C d₀ + C d₁ * X]
  let q : ℝ[X] := MvPolynomial.aeval L Q
  refine ⟨q, ?_, fun t => ?_⟩
  · rw [show q = ∑ s ∈ Q.support, C (Q.coeff s) * (L 0 ^ s 0 * L 1 ^ s 1) by
      dsimp [q]
      conv_lhs => rw [Q.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [MvPolynomial.aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (by simp),
        Fin.prod_univ_two]]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    have hL0 : (L 0).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    have hL1 : (L 1).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    have hdeg_s : s 0 + s 1 ≤ d := by
      have h1 := MvPolynomial.le_totalDegree hs
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h1
      exact h1.trans hQ
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine Polynomial.natDegree_mul_le.trans ?_
    have hp0 : (L 0 ^ s 0).natDegree ≤ s 0 :=
      Polynomial.natDegree_pow_le.trans (by nlinarith)
    have hp1 : (L 1 ^ s 1).natDegree ≤ s 1 :=
      Polynomial.natDegree_pow_le.trans (by nlinarith)
    omega
  · dsimp [q]
    have hcomp : (Polynomial.aeval t).comp (MvPolynomial.aeval L) =
        MvPolynomial.aeval ![c₀ + c₁ * t, d₀ + d₁ * t] := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [L]
    have := AlgHom.congr_fun hcomp Q
    rw [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at this
    exact this.trans (by rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]; rfl)

/-- **Aaronson–Shi–Kutin collision approximate-degree lower bound** (cited in `collision.tex:269`):
for every `n ≥ 1` (`N = 2 ^ n` even), the `1/3`-approximate degree `d = deg_{1/3}(Col_N)` satisfies
`2 ^ n ≤ 10 ^ 16 * d ^ 3` (`d = Ω(N^{1/3})`). -/
theorem col_approxDegree_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    (2 ^ n : ℝ) ≤ (10 ^ 16 : ℝ) * (partialApproxDegree (1 / 3) (colBoolFn n) : ℝ) ^ 3 := by
  set N : ℕ := 2 ^ n
  set d : ℕ := partialApproxDegree (1 / 3) (colBoolFn n)
  obtain ⟨p, hp, happrox⟩ := exists_mem_lowDegree_partialApproxDegree (1 / 3) (colBoolFn n)
  obtain ⟨Q, hQdeg, hQbd, hQ1, hQ2⟩ := exists_symmetrization_poly hn hp happrox
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hQdeg0 : Q.totalDegree ≤ 0 := hd0 ▸ hQdeg
    obtain ⟨h, hhdeg, hheval⟩ := exists_univariate_of_mvPoly Q hQdeg0 (N : ℝ) 0 0 1
    have hconst : h = Polynomial.C (h.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hhdeg)
    have he1 := hheval 1
    have he2 := hheval 2
    rw [hconst, Polynomial.eval_C] at he1 he2
    norm_num at he1 he2
    linarith [hQ1, hQ2]
  by_cases hsmall : N ≤ 4000 * d ^ 2
  · have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have h1 : (N : ℝ) ≤ 4000 * (d : ℝ) ^ 2 := by exact_mod_cast hsmall
    have h2 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by nlinarith [sq_nonneg (d : ℝ)]
    have h3 : (N : ℝ) ≤ (10 ^ 16 : ℝ) * (d : ℝ) ^ 3 := by nlinarith [sq_nonneg (d : ℝ)]
    simpa only [N, d, Nat.cast_pow, Nat.cast_ofNat] using h3
  push Not at hsmall
  let K : ℕ := N / (2 * d)
  let m : ℕ := 20 * d
  have hK_ge : 2000 * d ≤ K := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  have hK_ge_2 : 2 ≤ K := by omega
  have hK_le : (K : ℝ) ≤ (N : ℝ) / (2 * (d : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self N (2 * d)
  obtain ⟨h, hhdeg, hheval⟩ := exists_univariate_of_mvPoly Q hQdeg (N : ℝ) 0 0 1
  have hh_apply (a : ℝ) : h.eval a = MvPolynomial.eval ![(N : ℝ), a] Q := by
    simpa using hheval a
  have hh_bd : ∀ a : ℕ, 1 ≤ a → a ≤ K →
      |h.eval (a : ℝ)| ≤
        (4 / 3 : ℝ) * Real.exp 25 * Real.exp (40 * (d : ℝ) ^ 2 * (a : ℝ) / (N : ℝ)) := by
    intro a ha1 haK
    let Ma : ℕ := N / a
    have h2d_Ma : 2 * d ≤ Ma := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have hKa : 2 * d * a ≤ 2 * d * K := Nat.mul_le_mul_left _ haK
      exact hKa.trans (Nat.mul_div_le N (2 * d))
    obtain ⟨qa, hqadeg, hqaeval⟩ := exists_univariate_of_mvPoly Q hQdeg 0 (a : ℝ) (a : ℝ) 0
    have hqa_int : ∀ t : ℕ, t ≤ Ma → |qa.eval (t : ℝ)| ≤ 4 / 3 := fun t ht => by
      have h1 := hqaeval (t : ℝ)
      simp only [zero_add, zero_mul, add_zero] at h1
      rw [h1]
      have htm : t * a ≤ N := by
        have hta : t * a ≤ Ma * a := Nat.mul_le_mul_right a ht
        exact hta.trans (Nat.div_mul_le_self N a)
      have hcast : (a : ℝ) * (t : ℝ) = ((t * a : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      exact hQbd (t * a) a ha1 htm (dvd_mul_left a t)
    have haR : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hx1 : (Ma : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ haR]; exact_mod_cast Nat.div_mul_le_self N a
    have hx2 : (N : ℝ) / (a : ℝ) ≤ (Ma : ℝ) + 1 := by
      rw [div_le_iff₀ haR]
      have : N < (Ma + 1) * a := by
        have hdiv : a * Ma + N % a = N := Nat.div_add_mod N a
        have hmod := Nat.mod_lt N (by omega : 0 < a)
        have hcomm : Ma * a = a * Ma := mul_comm Ma a
        rw [add_mul, one_mul, hcomm]; omega
      exact_mod_cast this.le
    have hcr := coppersmithRivlin_extrapolation hd1 h2d_Ma hqadeg (by norm_num) hqa_int hx1 hx2
    have hqa_Na : qa.eval ((N : ℝ) / (a : ℝ)) = h.eval (a : ℝ) := by
      rw [hqaeval, hh_apply]
      simp only [zero_add, zero_mul, add_zero, mul_div_cancel₀ _ haR.ne']
    rw [hqa_Na] at hcr
    have hMa_ge : (N : ℝ) / (2 * (a : ℝ)) ≤ (Ma : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hnat : N ≤ 2 * Ma * a := by
        have h1 : 2 ≤ Ma := by omega
        have hdiv : a * Ma + N % a = N := Nat.div_add_mod N a
        have hmod := Nat.mod_lt N (by omega : 0 < a)
        have hcomm : Ma * a = a * Ma := mul_comm Ma a
        have h2a : a ≤ a * Ma := Nat.le_mul_of_pos_right a (by omega)
        rw [mul_assoc, hcomm]; omega
      exact_mod_cast hnat.trans_eq (by ring)
    have hexp_le : 20 * (d : ℝ) ^ 2 / (Ma : ℝ) ≤ 40 * (d : ℝ) ^ 2 * (a : ℝ) / (N : ℝ) := by
      have hMa_pos : (0 : ℝ) < Ma := by exact_mod_cast (by omega : 0 < Ma)
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      rw [div_le_div_iff₀ hMa_pos hN_pos]
      have hmul := (div_le_iff₀ (by positivity)).mp hMa_ge
      nlinarith [sq_nonneg (d : ℝ)]
    calc |h.eval (a : ℝ)|
        ≤ Real.exp 25 * (4 / 3 : ℝ) * Real.exp (20 * (d : ℝ) ^ 2 / (Ma : ℝ)) := hcr
      _ ≤ (4 / 3 : ℝ) * Real.exp 25 * Real.exp (40 * (d : ℝ) ^ 2 * (a : ℝ) / (N : ℝ)) := by
          rw [mul_comm (Real.exp 25) (4 / 3 : ℝ)]
          gcongr
  let damp : ℝ[X] := (1 - C ((K : ℝ)⁻¹) * (X + 1)) ^ m
  let g : ℝ[X] := h.comp (X + 1) * damp
  have hg_eval (t : ℝ) : g.eval t = h.eval (t + 1) * (1 - (t + 1) / (K : ℝ)) ^ m := by
    simp only [g, damp, eval_mul, eval_comp, eval_add, eval_X, eval_one, eval_pow, eval_sub,
      eval_C, div_eq_inv_mul]
  have hg_deg : g.natDegree ≤ 21 * d := by
    have h1 : (h.comp (X + 1)).natDegree ≤ d := by
      refine Polynomial.natDegree_comp_le.trans ?_
      have : (X + 1 : ℝ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
      nlinarith
    have h2 : damp.natDegree ≤ m := by
      refine Polynomial.natDegree_pow_le.trans ?_
      have hlin : (1 - C ((K : ℝ)⁻¹) * (X + 1 : ℝ[X])).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        exact (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
      nlinarith
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hB_def : ∀ k : ℕ, k ≤ K - 1 → |g.eval (k : ℝ)| ≤ (4 / 3 : ℝ) * Real.exp 25 := by
    intro k hk
    rw [hg_eval]
    have ha1 : 1 ≤ k + 1 := by omega
    have haK : k + 1 ≤ K := by omega
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hbase_nn : 0 ≤ 1 - ((k : ℝ) + 1) / (K : ℝ) := by
      rw [sub_nonneg, div_le_one hKpos]
      exact_mod_cast haK
    have hdamp_le : (1 - ((k : ℝ) + 1) / (K : ℝ)) ^ m ≤
        Real.exp (-(40 * (d : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) / (N : ℝ))) := by
      have h1 : 1 - ((k : ℝ) + 1) / (K : ℝ) ≤ Real.exp (-(((k : ℝ) + 1) / (K : ℝ))) := by
        have := Real.add_one_le_exp (-(((k : ℝ) + 1) / (K : ℝ))); linarith
      calc (1 - ((k : ℝ) + 1) / (K : ℝ)) ^ m
          ≤ (Real.exp (-(((k : ℝ) + 1) / (K : ℝ)))) ^ m := pow_le_pow_left₀ hbase_nn h1 m
        _ = Real.exp (-((m : ℝ) * (((k : ℝ) + 1) / (K : ℝ)))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(40 * (d : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) / (N : ℝ))) := by
            apply Real.exp_le_exp.mpr
            rw [neg_le_neg_iff]
            have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
            have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
            have hKmul : (K : ℝ) * (2 * (d : ℝ)) ≤ (N : ℝ) := (le_div_iff₀ (by positivity)).mp hK_le
            have hmR : (m : ℝ) = 20 * (d : ℝ) := by dsimp [m]; push_cast; ring
            rw [hmR, Nat.cast_add, Nat.cast_one, mul_div_assoc', div_le_div_iff₀ hNpos hKpos]
            have hfac : 0 ≤ 20 * (d : ℝ) * ((k : ℝ) + 1) := by positivity
            have hmul := mul_le_mul_of_nonneg_left hKmul hfac
            linarith
    rw [abs_mul, abs_of_nonneg (pow_nonneg hbase_nn m)]
    have hha := hh_bd (k + 1) ha1 haK
    rw [Nat.cast_add, Nat.cast_one] at hha
    calc |h.eval ((k : ℝ) + 1)| * (1 - ((k : ℝ) + 1) / (K : ℝ)) ^ m
        ≤ ((4 / 3 : ℝ) * Real.exp 25 *
            Real.exp (40 * (d : ℝ) ^ 2 * ((k : ℝ) + 1) / (N : ℝ))) *
          Real.exp (-(40 * (d : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) / (N : ℝ))) :=
          mul_le_mul hha hdamp_le (pow_nonneg hbase_nn m) (by positivity)
      _ = (4 / 3 : ℝ) * Real.exp 25 := by
          rw [mul_assoc, ← Real.exp_add, Nat.cast_add, Nat.cast_one, add_neg_cancel, Real.exp_zero,
            mul_one]
  have hmK : (m : ℝ) / (K : ℝ) ≤ 1 / 100 := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    rw [div_le_iff₀ hKpos]
    have : (2000 * d : ℝ) ≤ K := by exact_mod_cast hK_ge
    have hmR : (m : ℝ) = 20 * (d : ℝ) := by dsimp [m]; push_cast; ring
    linarith
  have hbern (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : 1 - (m : ℝ) * c ≤ (1 - c) ^ m := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -c by linarith) m
    simpa [sub_eq_add_neg, mul_neg] using h
  have hg_diff : (1 / 5 : ℝ) ≤ g.eval 1 - g.eval 0 := by
    rw [hg_eval 1, hg_eval 0]
    norm_num only
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK_ge_2
    have h1_lo : 1 - 1 / 100 ≤ (1 - 1 / (K : ℝ)) ^ m := by
      have hb1 := hbern (1 / (K : ℝ)) (by positivity) (by rw [div_le_one hKpos]; linarith)
      have : (m : ℝ) * (1 / (K : ℝ)) ≤ 1 / 100 := by rw [mul_one_div]; exact hmK
      linarith
    have h1_hi : (1 - 1 / (K : ℝ)) ^ m ≤ 1 :=
      pow_le_one₀ (by rw [sub_nonneg, div_le_one hKpos]; linarith)
        (by linarith [div_pos one_pos hKpos])
    have h2_lo : 1 - 2 / 100 ≤ (1 - 2 / (K : ℝ)) ^ m := by
      have hb2 := hbern (2 / (K : ℝ)) (by positivity) (by rw [div_le_one hKpos]; exact hK2)
      have : (m : ℝ) * (2 / (K : ℝ)) ≤ 2 / 100 := by
        calc (m : ℝ) * (2 / (K : ℝ)) = 2 * ((m : ℝ) / (K : ℝ)) := by ring
          _ ≤ 2 * (1 / 100) := by linarith
          _ = 2 / 100 := by norm_num
      linarith
    have h2_hi : (1 - 2 / (K : ℝ)) ^ m ≤ 1 :=
      pow_le_one₀ (by rw [sub_nonneg, div_le_one hKpos]; exact hK2)
        (by linarith [div_pos two_pos hKpos])
    have hh1_le : h.eval 1 ≤ 1 / 3 := by rw [hh_apply]; exact hQ1
    have hh1_ge : -(4 / 3 : ℝ) ≤ h.eval 1 := by
      rw [hh_apply]
      have := hQbd N 1 le_rfl le_rfl (one_dvd N)
      rw [Nat.cast_one] at this
      exact (abs_le.mp this).1
    have hh2_ge : 2 / 3 ≤ h.eval 2 := by rw [hh_apply]; exact hQ2
    nlinarith
  obtain ⟨ξ, hξ, hξg⟩ := exists_hasDerivAt_eq_slope (fun t => g.eval t)
    (fun t => (derivative g).eval t) zero_lt_one g.continuous.continuousOn
    fun t _ => g.hasDerivAt t
  rw [sub_zero, div_one] at hξg
  have hK1_pos : 0 < K - 1 := by omega
  have hξ_mem : ξ ∈ Set.Icc (0 : ℝ) ((K - 1 : ℕ) : ℝ) :=
    ⟨hξ.1.le, hξ.2.le.trans (by exact_mod_cast (by omega : 1 ≤ K - 1))⟩
  have hns := Polynomial.mul_le_sq_mul_of_le_abs_eval_derivative hg_deg hK1_pos
    (b₁ := -((4 / 3 : ℝ) * Real.exp 25)) (b₂ := (4 / 3 : ℝ) * Real.exp 25)
    (fun k hk => abs_le.mp (hB_def k hk)) hξ_mem (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (by rw [hξg]; exact hg_diff.trans (le_abs_self _))
  have hexp25 : Real.exp 25 ≤ (272 / 100 : ℝ) ^ 25 := by
    have he : Real.exp 1 ≤ 272 / 100 := Real.exp_one_lt_d9.le.trans (by norm_num)
    calc Real.exp 25 = (Real.exp 1) ^ 25 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (272 / 100 : ℝ) ^ 25 := pow_le_pow_left₀ (Real.exp_pos 1).le he 25
  have hK1_ge : (N : ℝ) / (4 * (d : ℝ)) ≤ ((K - 1 : ℕ) : ℝ) := by
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    rw [div_le_iff₀ (by positivity)]
    have hnat : N ≤ 4 * d * (K - 1) := by
      have hdiv : 2 * d * K + N % (2 * d) = N := Nat.div_add_mod N (2 * d)
      have hmod := Nat.mod_lt N (by omega : 0 < 2 * d)
      have hK3 : 3 ≤ K := by omega
      have hsub : 4 * d * (K - 1) = 4 * d * K - 4 * d := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have h4le : 4 * d ≤ 4 * d * K := Nat.le_mul_of_pos_right _ (by omega)
      have h2le : 2 * d * K + 2 * d ≤ 4 * d * K - 4 * d := by
        have hstep : 2 * d * K + 6 * d ≤ 4 * d * K := by
          have : 6 * d ≤ 2 * d * K := by nlinarith
          have : 2 * d * K + 2 * d * K = 4 * d * K := by ring
          omega
        omega
      omega
    exact_mod_cast hnat.trans_eq (by ring)
  have hN_bound : (N : ℝ) / (20 * (d : ℝ)) ≤
      ((21 * d : ℕ) : ℝ) ^ 2 * (1 / 5 + 8 / 3 * (272 / 100 : ℝ) ^ 25) := by
    have h1 : (1 / 5 : ℝ) * ((N : ℝ) / (4 * (d : ℝ))) ≤ (1 / 5 : ℝ) * ((K - 1 : ℕ) : ℝ) := by
      gcongr
    have h2 : (1 / 5 : ℝ) + ((4 / 3 : ℝ) * Real.exp 25 - -((4 / 3 : ℝ) * Real.exp 25)) ≤
        1 / 5 + 8 / 3 * (272 / 100 : ℝ) ^ 25 := by linarith
    have h3 : ((21 * d : ℕ) : ℝ) ^ 2 *
        (1 / 5 + ((4 / 3 : ℝ) * Real.exp 25 - -((4 / 3 : ℝ) * Real.exp 25))) ≤
        ((21 * d : ℕ) : ℝ) ^ 2 * (1 / 5 + 8 / 3 * (272 / 100 : ℝ) ^ 25) := by gcongr
    have h4 : (1 / 5 : ℝ) * ((N : ℝ) / (4 * (d : ℝ))) = (N : ℝ) / (20 * (d : ℝ)) := by ring
    linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hmul := (div_le_iff₀ (show (0 : ℝ) < 20 * d by positivity)).mp hN_bound
  push_cast at hmul
  have hconst : (21 : ℝ) ^ 2 * (1 / 5 + 8 / 3 * (272 / 100 : ℝ) ^ 25) * 20 ≤ (10 : ℝ) ^ 16 := by
    norm_num
  have hfinal : (N : ℝ) ≤ (10 : ℝ) ^ 16 * (d : ℝ) ^ 3 := by
    have hpos_d3 : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
    calc (N : ℝ) ≤ ((21 * (d : ℝ)) ^ 2 * (1 / 5 + 8 / 3 * (272 / 100 : ℝ) ^ 25)) * (20 * (d : ℝ)) :=
          hmul
      _ = ((21 : ℝ) ^ 2 * (1 / 5 + 8 / 3 * (272 / 100 : ℝ) ^ 25) * 20) * (d : ℝ) ^ 3 := by ring
      _ ≤ (10 : ℝ) ^ 16 * (d : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hconst hpos_d3
  simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hfinal

end Papers.arxiv_2208_00029
