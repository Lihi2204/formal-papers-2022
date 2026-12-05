module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Attila Joó, "Matching
   variables to equations in infinite linear equation systems", arXiv:2211.12917 (v1),
   https://arxiv.org/abs/2211.12917. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12917.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Limit-Ordinal Counterexample to the Unrepaired Rank-Margin Lemma (`arXiv:2211.12917v1`)

Formalization of the Erratum 1 counterexample and disproof for Lemma 3.2 (`\label{lem: main}`,
lines 350–354 and line 362) of J. Pascal Gollin and Attila Joó, *Matching variables to equations
in infinite linear equation systems* (`arXiv:2211.12917v1`,
`Infinite_thin_linear_equation_systems.tex`):

In `arXiv:2211.12917v1`, Lemma 3.2 assumes only that `BipartiteGraph.mu` takes non-negative
finite values on all proper initial segments of a saturated string `f`, and line 362 claims that
at a limit ordinal `α` the set `{β < α | BipartiteGraph.mu (f ↾ β) = BipartiteGraph.mu f}` is
unbounded in `α`. For `α = ω`, `I = J = ℕ`, `F = ℚ`, `A = (1 : Matrix ℕ ℕ ℚ)` (which is row-thin
with trivial thin kernel), and `Papers.arxiv_2211_12917.omegaBotString` enumerating all bottom
vertices `Sum.inr n` in order, every proper initial segment `β < ω` has non-negative finite
margin `BipartiteGraph.mu (BipartiteGraph.restrictLe omegaBotString hβ.le) = n`, yet
`BipartiteGraph.mu omegaBotString = ⊤` (`+∞`), which cannot equal any finite integer
`|I'| - rank(A ↾ (I' × J'))`.

## Main declarations

* `Papers.arxiv_2211_12917.omegaBotString`: the bottom-only transfinite string of length `ω`.
* `Papers.arxiv_2211_12917.mu_omegaBotString`: `BipartiteGraph.mu omegaBotString = ⊤`.
* `Papers.arxiv_2211_12917.omegaBotString_unrepaired_lemma_main_counterexample`: explicit
  counterexample bundle at `α = ω`, `A = (1 : Matrix ℕ ℕ ℚ)`, and `f = omegaBotString`.
* `Papers.arxiv_2211_12917.not_forall_unrepaired_lemma_main_omega0`: disproof of the
  universally quantified unrepaired Lemma 3.2 at `α = ω` when `BipartiteGraph.mu f ≠ ⊤` is
  omitted.
-/

public section

universe w'

namespace Papers.arxiv_2211_12917

open Matrix BipartiteGraph

/-- The transfinite string `Set.Iio Ordinal.omega0 → ℕ ⊕ ℕ` enumerating all bottom vertices
`Sum.inr n` in order. In `arXiv:2211.12917v1`, every proper prefix has finite non-negative margin
`n`, whereas the limit margin at `ω` is `⊤ = +∞`. -/
noncomputable def omegaBotString : Set.Iio Ordinal.omega0.{w'} → ℕ ⊕ ℕ :=
  fun ξ ↦ Sum.inr (Ordinal.lt_omega0.mp ξ.2.out).choose

private lemma omegaBotString_natCast (n : ℕ) :
    omegaBotString.{w'} ⟨(n : Ordinal.{w'}), Ordinal.natCast_lt_omega0 n⟩ = Sum.inr n := by
  unfold omegaBotString
  congr 1
  have hspec := (Ordinal.lt_omega0.mp (Ordinal.natCast_lt_omega0.{w'} n)).choose_spec
  exact (Nat.cast_inj (R := Ordinal.{w'})).mp hspec.symm

private lemma injective_omegaBotString : Function.Injective omegaBotString.{w'} := by
  intro ξ₁ ξ₂ h
  have hnat : (Ordinal.lt_omega0.mp ξ₁.2.out).choose = (Ordinal.lt_omega0.mp ξ₂.2.out).choose :=
    Sum.inr.inj h
  refine Subtype.ext ?_
  rw [(Ordinal.lt_omega0.mp ξ₁.2.out).choose_spec, (Ordinal.lt_omega0.mp ξ₂.2.out).choose_spec,
    hnat]

private lemma mu_restrictLe_omegaBotString {β : Ordinal.{w'}} (hβ : β < Ordinal.omega0.{w'})
    {n : ℕ} (hn : β = n) :
    BipartiteGraph.mu (BipartiteGraph.restrictLe omegaBotString.{w'} hβ.le) =
      ((n : ℤ) : EInt) := by
  let f_β := BipartiteGraph.restrictLe omegaBotString.{w'} hβ.le
  have htop : BipartiteGraph.topRange f_β = ∅ := by
    ext k
    simp only [BipartiteGraph.mem_topRange_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨ξ, hξ⟩
    dsimp only [f_β, BipartiteGraph.restrictLe_apply, omegaBotString] at hξ
    nomatch hξ
  have hbot : BipartiteGraph.botRange f_β = (Finset.range n : Set ℕ) := by
    ext k
    simp only [BipartiteGraph.mem_botRange_iff, Finset.coe_range, Set.mem_Iio, f_β,
      BipartiteGraph.restrictLe_apply]
    constructor
    · rintro ⟨ξ, hξ⟩
      have hm : (Ordinal.lt_omega0.mp (lt_of_lt_of_le ξ.2.out hβ.le)).choose = k := Sum.inr.inj hξ
      have hξ_eq : ξ.1 = (k : Ordinal.{w'}) := by
        rw [(Ordinal.lt_omega0.mp (lt_of_lt_of_le ξ.2.out hβ.le)).choose_spec, hm]
      have hlt : (k : Ordinal.{w'}) < (n : Ordinal.{w'}) := hξ_eq ▸ hn ▸ ξ.2.out
      exact Nat.cast_lt.mp hlt
    · intro hkn
      have hlt_β : (k : Ordinal.{w'}) < β := hn.symm ▸ Nat.cast_lt.mpr hkn
      refine ⟨⟨(k : Ordinal.{w'}), hlt_β⟩, ?_⟩
      exact omegaBotString_natCast.{w'} k
  rw [BipartiteGraph.mu_eq_ncard_sub_of_lt_omega0 hβ
    (BipartiteGraph.injective_restrictLe injective_omegaBotString hβ.le)]
  change ((((BipartiteGraph.botRange f_β).ncard : ℤ) -
    ((BipartiteGraph.topRange f_β).ncard : ℤ) : ℤ) : EInt) = ((n : ℤ) : EInt)
  rw [hbot, htop, Set.ncard_coe_finset, Finset.card_range, Set.ncard_empty]
  simp

/-- The transfinite string `Papers.arxiv_2211_12917.omegaBotString` at limit length `ω` has
margin `⊤` (`+∞`). -/
@[simp]
theorem mu_omegaBotString : BipartiteGraph.mu omegaBotString.{w'} = ⊤ := by
  have hbound : ∀ m : ℕ, ((m : ℤ) : EInt) ≤ BipartiteGraph.mu omegaBotString.{w'} := fun m ↦ by
    rw [BipartiteGraph.mu_limit_eq_iSup_iInf Ordinal.isSuccLimit_omega0 omegaBotString.{w'}]
    refine le_iSup_of_le ⟨(m : Ordinal.{w'}), Ordinal.natCast_lt_omega0 m⟩ (le_iInf₂ fun β hβ ↦ ?_)
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp β.2.out
    have hle_ord : (m : Ordinal.{w'}) ≤ β.1 := hβ
    rw [hk] at hle_ord
    have hmk : m ≤ k := Nat.cast_le.mp hle_ord
    rw [mu_restrictLe_omegaBotString β.2.out hk, WithBotTop.coe_le_coe]
    omega
  generalize hmu : BipartiteGraph.mu omegaBotString.{w'} = x at hbound
  induction x using WithBotTop.rec with
  | bot => exact False.elim ((WithBot.bot_lt_coe (0 : WithTop ℤ)).not_ge (hbound 0))
  | coe z =>
    have hle := WithBotTop.coe_le_coe.mp (hbound (z.toNat + 1))
    omega
  | top => rfl

private lemma isRowThin_one_nat_rat : (1 : Matrix ℕ ℕ ℚ).IsRowThin := by
  rw [isRowThin_def]
  intro i
  refine ({i} : Finset ℕ).finite_toSet.subset fun j hj ↦ ?_
  rw [Finset.mem_coe, Finset.mem_singleton]
  by_contra hne
  exact hj (Matrix.one_apply_ne' hne)

private lemma eq_zero_of_thinMulVec_one_nat_rat {x : ℕ → ℚ}
    (hx : (1 : Matrix ℕ ℕ ℚ).thinMulVec x = 0) : x = 0 := by
  ext i
  have hsupp : Function.support ((1 : Matrix ℕ ℕ ℚ) i) ⊆ ({i} : Finset ℕ) := fun j hj ↦ by
    rw [Finset.mem_coe, Finset.mem_singleton]
    by_contra hne
    exact hj (Matrix.one_apply_ne' hne)
  have hi := congr_fun hx i
  rw [thinMulVec_eq_sum_of_support_subset x hsupp, Finset.sum_singleton, Matrix.one_apply_eq,
    one_mul] at hi
  exact hi

/-- Explicit $\alpha = \omega$ counterexample to the unrepaired Lemma 3.2 of
`arXiv:2211.12917v1`: for `A = (1 : Matrix ℕ ℕ ℚ)` and `f = omegaBotString`, `A` is row-thin with
trivial thin kernel, `f` is injective and `(supportBipartiteGraph A)`-saturated, and every proper
initial segment `β < ω` has finite non-negative `BipartiteGraph.mu`, yet `BipartiteGraph.mu f = ⊤`
cannot equal `|I'| - rank(A ↾ (I' × J'))` for any `I', J' : Finset ℕ`. -/
theorem omegaBotString_unrepaired_lemma_main_counterexample :
    (1 : Matrix ℕ ℕ ℚ).IsRowThin ∧
      (∀ x : ℕ → ℚ, (1 : Matrix ℕ ℕ ℚ).thinMulVec x = 0 → x = 0) ∧
      Function.Injective omegaBotString.{w'} ∧
      (supportBipartiteGraph (1 : Matrix ℕ ℕ ℚ)).IsSaturated omegaBotString.{w'} ∧
      (∀ (β : Ordinal.{w'}) (hβ : β < Ordinal.omega0.{w'}),
        0 ≤ BipartiteGraph.mu (BipartiteGraph.restrictLe omegaBotString.{w'} hβ.le) ∧
          BipartiteGraph.mu (BipartiteGraph.restrictLe omegaBotString.{w'} hβ.le) ≠ ⊤) ∧
      (((∅ : Finset ℕ) : Set ℕ) ⊆ BipartiteGraph.botRange omegaBotString.{w'}) ∧
      BipartiteGraph.mu omegaBotString.{w'} = ⊤ ∧
      ¬ ∃ (I' : Finset ℕ) (J' : Finset ℕ),
        BipartiteGraph.mu omegaBotString.{w'} =
          ((((I'.card : ℤ) -
            (((1 : Matrix ℕ ℕ ℚ).submatrix
              (Subtype.val : I' → ℕ) (Subtype.val : J' → ℕ)).rank : ℤ)) : ℤ) : EInt) := by
  refine ⟨isRowThin_one_nat_rat, fun _ ↦ eq_zero_of_thinMulVec_one_nat_rat,
    injective_omegaBotString, ?_, ?_, by simp, mu_omegaBotString, ?_⟩
  · rw [BipartiteGraph.isSaturated_def]
    intro ξ s hs
    nomatch hs
  · intro β hβ
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hβ
    rw [mu_restrictLe_omegaBotString hβ hn]
    exact ⟨WithBotTop.coe_le_coe.mpr (Int.natCast_nonneg n), WithBotTop.coe_ne_top _⟩
  · rintro ⟨I', J', hEq⟩
    rw [mu_omegaBotString] at hEq
    exact WithBotTop.coe_ne_top _ hEq.symm

/-- Disproof of the unrepaired Lemma 3.2 of `arXiv:2211.12917v1` at `α = ω`
when the hypothesis `BipartiteGraph.mu f ≠ ⊤` is omitted. -/
theorem not_forall_unrepaired_lemma_main_omega0 :
    ¬ ∀ (A : Matrix ℕ ℕ ℚ) (f : Set.Iio Ordinal.omega0.{w'} → ℕ ⊕ ℕ) (I₀ : Finset ℕ),
      A.IsRowThin →
      (∀ x : ℕ → ℚ, A.thinMulVec x = 0 → x = 0) →
      Function.Injective f →
      (supportBipartiteGraph A).IsSaturated f →
      (∀ (β : Ordinal.{w'}) (hβ : β < Ordinal.omega0.{w'}),
        0 ≤ BipartiteGraph.mu (BipartiteGraph.restrictLe f hβ.le) ∧
          BipartiteGraph.mu (BipartiteGraph.restrictLe f hβ.le) ≠ ⊤) →
      (I₀ : Set ℕ) ⊆ BipartiteGraph.botRange f →
      ∃ (I' : Finset ℕ) (J' : Finset ℕ),
        I₀ ⊆ I' ∧
          (I' : Set ℕ) ⊆ BipartiteGraph.botRange f ∧
          (J' : Set ℕ) ⊆ BipartiteGraph.topRange f ∧
          BipartiteGraph.mu f =
            ((((I'.card : ℤ) -
              ((A.submatrix (Subtype.val : I' → ℕ) (Subtype.val : J' → ℕ)).rank : ℤ)) : ℤ) :
              EInt) := by
  intro hall
  obtain ⟨hA, htriv, hinj, hsat, hfin, hI₀, _, hno⟩ :=
    omegaBotString_unrepaired_lemma_main_counterexample.{w'}
  obtain ⟨I', J', _, _, _, hEq⟩ := hall 1 omegaBotString.{w'} ∅ hA htriv hinj hsat hfin hI₀
  exact hno ⟨I', J', hEq⟩

end Papers.arxiv_2211_12917
