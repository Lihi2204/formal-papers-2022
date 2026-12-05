module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Polverino, Paolo Santonastaso, John
   Sheekey, Ferdinando Zullo, "Divisible Linear Rank Metric Codes", arXiv:2211.08180,
   https://arxiv.org/abs/2211.08180, DOI: https://doi.org/10.1109/tit.2023.3241780. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.FieldTheory.FiniteDirection.Theorem
public import PaperLib.LinearAlgebra.LinearSet.Basic
public import PaperLib.LinearAlgebra.LinearSet.StormeSziklai
public import PaperLib.LinearAlgebra.LinearSet.TraceDuality

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases

/-!
# Divisible Linear Rank Metric Codes: Section 2 (Directions and Trace Duality)

This module formalizes Section 2 of Olga Polverino, Paolo Santonastaso, John Sheekey, and
Ferdinando Zullo, *"Divisible Linear Rank Metric Codes"*, `arXiv:2211.08180` (IEEE Transactions
on Information Theory, 2023):

1. **Subsection 2.1 — Directions of functions**:
   - `univariate_direction_theorem` (`\label{th:directions}`, Blokhuis–Ball–Brouwer–Storme–Sziklai
     1999 and Ball 2003/2008).
   - `higher_dim_direction_theorem` (`\label{th:dirmoreind}`, Storme and Sziklai 2001, Theorem 9
     and Corollary 10, repaired per `README.md#formalization-notes`), accompanied by genuine-carrier
     counterexamples
     `errata_thm22_bound_counterexample`, `errata_thm22_subfield_counterexample`, and
     `errata_thm22_gcd_counterexample`.
2. **Subsection 2.2 — Dual of `𝔽_q`-subspaces**:
   - `orthogonal_traceComposeSesqForm_eq_orthogonal` (`W^{⊥'} = W^⊥` on `𝔽_{q^m}`-subspaces).
   - `finrank_inf_traceDual_orthogonal` (`\label{prop:weightdual}`, Polverino 2010, Property 2.6).

## Main declarations

* `Papers.arxiv_2211_08180.univariate_direction_theorem`
* `Papers.arxiv_2211_08180.higher_dim_direction_theorem`
* `Papers.arxiv_2211_08180.errata_thm22_bound_counterexample`
* `Papers.arxiv_2211_08180.errata_thm22_subfield_counterexample`
* `Papers.arxiv_2211_08180.errata_thm22_gcd_counterexample`
* `Papers.arxiv_2211_08180.orthogonal_traceComposeSesqForm_eq_orthogonal`
* `Papers.arxiv_2211_08180.finrank_inf_traceDual_orthogonal`

## Source correspondence

* `main.tex` (`arXiv:2211.08180`):
  * Theorem `\label{th:directions}` (`main.tex:200-210`): `univariate_direction_theorem`.
  * Theorem `\label{th:dirmoreind}` (`main.tex:214-224`): `higher_dim_direction_theorem`,
    `errata_thm22_bound_counterexample`, `errata_thm22_subfield_counterexample`,
    `errata_thm22_gcd_counterexample` (see `README.md#formalization-notes`).
  * Proposition `\label{prop:weightdual}` (`main.tex:228-242`):
    `orthogonal_traceComposeSesqForm_eq_orthogonal`, `finrank_inf_traceDual_orthogonal`.
-/

public section

namespace Papers.arxiv_2211_08180

open scoped LinearAlgebra.Projectivization Matrix

/-! ### 1. Subsection 2.1 — Directions of Functions -/

section DirectionsOfFunctions

/-- **Theorem 2.1** (`\label{th:directions}`, `main.tex:200-210`; Blokhuis–Ball–Brouwer–Storme–
Sziklai 1999 and Ball 2003/2008): let `f : F → F` on a finite field `F` of characteristic
`p = ringChar F` and cardinality `q = Nat.card F = p ^ h`, let
`N = (FiniteField.directionSet f).ncard`, and let `s = p ^ e` (`FiniteField.IsMaxDirectionPrimePow
e f`) be the maximal prime power dividing every secant-direction line intersection count of the
graph of `f`. Then:
1. Either (a) `s = 1` and `q + 3 ≤ 2 * N` and `N ≤ q + 1`, (b) `e ∣ h` (`q = p ^ h`), `1 < s < q`,
   and `q / s + 1 ≤ N` with `(s - 1) * N ≤ q - 1`, or (c) `s = q` and `N = 1`; and
2. If `2 < s`, the translated graph `x ↦ f x - f 0` is linear over a subfield `K : Subfield F` of
   cardinality `s = p ^ e` (so `{p : F × F | p.2 = f p.1}` is a `K`-affine subspace of `F × F`). -/
theorem univariate_direction_theorem {F : Type*} [Field F] [Finite F]
    {e : ℕ} {f : F → F}
    (hmax : FiniteField.IsMaxDirectionPrimePow e f) :
    ((ringChar F ^ e = 1 ∧ Nat.card F + 3 ≤ 2 * (FiniteField.directionSet f).ncard ∧
        (FiniteField.directionSet f).ncard ≤ Nat.card F + 1) ∨
      ((∃ h : ℕ, Nat.card F = ringChar F ^ h ∧ e ∣ h) ∧ 1 < ringChar F ^ e ∧
        ringChar F ^ e < Nat.card F ∧
        Nat.card F / ringChar F ^ e + 1 ≤ (FiniteField.directionSet f).ncard ∧
        (ringChar F ^ e - 1) * (FiniteField.directionSet f).ncard ≤ Nat.card F - 1) ∨
      (ringChar F ^ e = Nat.card F ∧ (FiniteField.directionSet f).ncard = 1)) ∧
    (2 < ringChar F ^ e →
      ∃ K : Subfield F, Nat.card K = ringChar F ^ e ∧
        FiniteField.IsSubfieldLinearGraph K (fun x ↦ f x - f 0)) := by
  refine ⟨?_, fun hs2 ↦ ?_⟩
  · have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
    have _ : Fact (ringChar F).Prime := ⟨hp⟩
    let _ := ZMod.algebra F (ringChar F)
    have hcardF : Nat.card F = ringChar F ^ Module.finrank (ZMod (ringChar F)) F := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod (ringChar F)) (V := F), Nat.card_zmod]
    rcases FiniteField.directionSet_trichotomy hmax with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨⟨_, hcardF, h2.1⟩, h2.2⟩)
    · exact Or.inr (Or.inr h3)
  · have hg_dir : FiniteField.directionSet (fun x ↦ f x - f 0) = FiniteField.directionSet f := by
      ext d
      simp only [FiniteField.mem_directionSet, sub_sub_sub_cancel_right]
    have hg_cnt : ∀ d c : F,
        FiniteField.lineIntersectionCount (fun x ↦ f x - f 0) d c =
          FiniteField.lineIntersectionCount f d (c + f 0) := by
      intro d c
      simp only [FiniteField.lineIntersectionCount_def]
      congr 1
      ext x
      change f x - f 0 - d * x = c ↔ f x - d * x = c + f 0
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    have hg_dvd : ∀ s' : ℕ,
        FiniteField.HasLineMultiplicityDvd s' (fun x ↦ f x - f 0) ↔
          FiniteField.HasLineMultiplicityDvd s' f := by
      intro s'
      simp only [FiniteField.hasLineMultiplicityDvd_iff, hg_dir]
      refine ⟨fun h d hd c ↦ ?_, fun h d hd c ↦ by rw [hg_cnt]; exact h d hd (c + f 0)⟩
      have := h d hd (c - f 0)
      rwa [hg_cnt, sub_add_cancel] at this
    have hmax_g : FiniteField.IsMaxDirectionPrimePow e (fun x ↦ f x - f 0) := by
      rw [FiniteField.isMaxDirectionPrimePow_iff] at hmax ⊢
      exact ⟨(hg_dvd _).mpr hmax.1, fun e' he' ↦ hmax.2 e' ((hg_dvd _).mp he')⟩
    exact FiniteField.isSubfieldLinearGraph_of_two_lt_maxDirectionPrimePow hmax_g hs2 (sub_self _)

/-- **Theorem 2.2** (`\label{th:dirmoreind}`, `main.tex:214-224`; Storme and Sziklai 2001,
Theorem 9 and Corollary 10, repaired per `README.md#formalization-notes`): let `F` be a finite field
of characteristic
`p = ringChar F` and cardinality `q = Nat.card F = p ^ h`, let `V` be a finite-dimensional
`F`-vector space of dimension `n = Module.finrank F V ≥ 2`, and let `S ⊆ V` satisfy
`S.ncard = q ^ (n - 1)` and the strict Rédei-type direction bound
`2 * (Projectivization.affineDirectionSet F S).ncard < (q + 3) * q ^ (n - 2) + 2 * qSum q (n - 2)`.
Then:
1. Every affine line `affineLine F v P` in a non-determined direction `P ∉ D` meets `S` in `1`
   point, while there exists a unique maximal `e ≥ 1` with `e ∣ h` (`q = p ^ h`) such that `p ^ e`
   divides `(S ∩ affineLine F v P).ncard` for every `P ∈ D` and `v : V`; and
2. Whenever `2 < p ^ e`, `S` is an affine subspace (`AffineSubspace K V`) over a subfield
   `K : Subfield F` of cardinality `p ^ e` (`𝔽_{p^e}`). -/
theorem higher_dim_direction_theorem {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hn : 2 ≤ Module.finrank F V) {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    (hD : 2 * (Projectivization.affineDirectionSet F S).ncard <
      (Nat.card F + 3) * Nat.card F ^ (Module.finrank F V - 2) +
        2 * Projectivization.qSum (Nat.card F) (Module.finrank F V - 2)) :
    (∀ P : ℙ F V, P ∉ Projectivization.affineDirectionSet F S →
      ∀ v : V, (S ∩ Projectivization.affineLine F v P).ncard = 1) ∧
    ∃ e : ℕ, Projectivization.IsMaxAffineDirectionPrimePow F e S ∧
      1 ≤ e ∧ (∃ h : ℕ, Nat.card F = ringChar F ^ h ∧ e ∣ h) ∧
      (2 < ringChar F ^ e →
        ∃ (K : Subfield F) (A : AffineSubspace K V),
          Nat.card K = ringChar F ^ e ∧ (A : Set V) = S) := by
  obtain ⟨h1, e, hmax, he1, hedvd⟩ :=
    Projectivization.storme_sziklai_line_multiplicity hn hS hD
  exact ⟨h1, e, hmax, he1, hedvd, fun hs2 ↦
    Projectivization.storme_sziklai_subfield_affineSubspace hn hS hD hmax hs2⟩

/-- **Errata Counterexample 1 (Direction bound `≤` without `+ 1`, `main.tex:217`)**: on
`V = Fin 2 → ZMod 3` (`q = 3, n = 2`), the parabola `S = {v | v 1 = (v 0) ^ 2}` has `|S| = 3`,
contains `0`, and determines `|D| = 3` directions, satisfying `main.tex:217`'s non-strict bound
`2 * |D| ≤ (q + 3) * q ^ (n - 2)` (`6 ≤ 6`), yet has secant-direction lines meeting `S` in `1`
point (`¬ HasAffineLineMultiplicityDvd (ZMod 3) 3 S`) and is not an affine subspace over
`ZMod 3`. -/
theorem errata_thm22_bound_counterexample :
    ∃ S : Set (Fin 2 → ZMod 3),
      (0 : Fin 2 → ZMod 3) ∈ S ∧
      S.ncard = Nat.card (ZMod 3) ^ (Module.finrank (ZMod 3) (Fin 2 → ZMod 3) - 1) ∧
      2 * (Projectivization.affineDirectionSet (ZMod 3) S).ncard ≤
        (Nat.card (ZMod 3) + 3) *
          Nat.card (ZMod 3) ^ (Module.finrank (ZMod 3) (Fin 2 → ZMod 3) - 2) ∧
      ¬ Projectivization.HasAffineLineMultiplicityDvd (ZMod 3) 3 S ∧
      ¬ ∃ A : AffineSubspace (ZMod 3) (Fin 2 → ZMod 3), (A : Set (Fin 2 → ZMod 3)) = S := by
  let S : Set (Fin 2 → ZMod 3) := {v | v 1 = (v 0) ^ 2}
  refine ⟨S, by simp [S], ?_, ?_, ?_, ?_⟩
  · have hbij : S = Set.range (fun x : ZMod 3 ↦ ![x, x ^ 2]) := by
      ext v
      change v 1 = (v 0) ^ 2 ↔ ∃ x : ZMod 3, ![x, x ^ 2] = v
      refine ⟨fun hv ↦ ⟨v 0, ?_⟩, ?_⟩
      · ext i; fin_cases i <;> simp [hv]
      · rintro ⟨x, rfl⟩; simp
    rw [hbij, Set.ncard_range_of_injective (fun x y h ↦ congr_fun h 0),
      Nat.card_zmod, Module.finrank_fin_fun]
    norm_num
  · have hnot : Projectivization.mk (ZMod 3) (![(0 : ZMod 3), 1]) (by decide) ∉
        Projectivization.affineDirectionSet (ZMod 3) S := by
      rw [Projectivization.mem_affineDirectionSet_iff]
      rintro ⟨u, hu, v, hv, hne, hmk⟩
      obtain ⟨c, hc⟩ :=
        (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ hne (by decide)).mp hmk
      have h0 : u 0 - v 0 = 0 := by
        have := congr_fun hc 0
        simpa [Units.smul_def] using this.symm
      have hu0 : u 0 = v 0 := sub_eq_zero.mp h0
      have hu1 : u 1 = (u 0) ^ 2 := hu
      have hv1 : v 1 = (v 0) ^ 2 := hv
      apply hne
      ext i
      fin_cases i
      · simp [hu0]
      · simp [hu1, hv1, hu0]
    have hsub : Projectivization.affineDirectionSet (ZMod 3) S ⊆
        (Set.univ \ {Projectivization.mk (ZMod 3) (![(0 : ZMod 3), 1]) (by decide)}) :=
      fun P hP ↦ ⟨trivial, fun h ↦ hnot (h ▸ hP)⟩
    have hle : (Projectivization.affineDirectionSet (ZMod 3) S).ncard ≤ 3 := by
      have hcard_univ : (Set.univ : Set (ℙ (ZMod 3) (Fin 2 → ZMod 3))).ncard = 4 := by
        rw [Projectivization.ncard_univ_eq_qSum (K := ZMod 3), Nat.card_zmod,
          Module.finrank_fin_fun]
        rfl
      have hsdiff : (Set.univ \
          {Projectivization.mk (ZMod 3) (![(0 : ZMod 3), 1]) (by decide)}).ncard = 3 := by
        rw [Set.ncard_sdiff (Set.subset_univ _), hcard_univ, Set.ncard_singleton]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hsdiff.le
    rw [Nat.card_zmod, Module.finrank_fin_fun]
    omega
  · intro hdvd
    have h10_ne : (![(1 : ZMod 3), 0] : Fin 2 → ZMod 3) ≠ 0 := by decide
    let P := Projectivization.mk (ZMod 3) (![(1 : ZMod 3), 0]) h10_ne
    have hP : P ∈ Projectivization.affineDirectionSet (ZMod 3) S := by
      rw [Projectivization.mem_affineDirectionSet_iff]
      refine ⟨![2, 1], by decide, ![1, 1], by decide, by decide, ?_⟩
      exact (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ (by decide) h10_ne).mpr
        ⟨1, by ext i; fin_cases i <;> decide⟩
    have hline : S ∩ Projectivization.affineLine (ZMod 3) 0 P = {0} := by
      ext v
      rw [Set.mem_inter_iff, Projectivization.mem_affineLine_mk_iff (ZMod 3) h10_ne,
        Set.mem_singleton_iff]
      change (v 1 = (v 0) ^ 2 ∧ ∃ c : ZMod 3, 0 + c • ![(1 : ZMod 3), 0] = v) ↔ v = 0
      constructor
      · rintro ⟨hv, c, rfl⟩
        have hc2 : c ^ 2 = 0 := by simpa using hv.symm
        have hc0 : c = 0 := sq_eq_zero_iff.mp hc2
        ext i; fin_cases i <;> simp [hc0]
      · rintro rfl
        exact ⟨by simp, 0, by ext i; fin_cases i <;> simp⟩
    have h3 := hdvd P hP 0
    rw [hline, Set.ncard_singleton] at h3
    omega
  · rintro ⟨A, hAS⟩
    have h0A : (0 : Fin 2 → ZMod 3) ∈ A := by
      have : (0 : Fin 2 → ZMod 3) ∈ (A : Set _) := by rw [hAS]; simp [S]
      exact this
    have h1A : (![(1 : ZMod 3), 1] : Fin 2 → ZMod 3) ∈ A := by
      have : (![(1 : ZMod 3), 1] : Fin 2 → ZMod 3) ∈ (A : Set _) := by rw [hAS]; decide
      exact this
    have hdir : (![(1 : ZMod 3), 1] : Fin 2 → ZMod 3) ∈ A.direction := by
      simpa using AffineSubspace.vsub_mem_direction h1A h0A
    have h2dir : ((2 : ZMod 3) • ![(1 : ZMod 3), 1] : Fin 2 → ZMod 3) ∈ A.direction :=
      A.direction.smul_mem 2 hdir
    have h2A : ((2 : ZMod 3) • ![(1 : ZMod 3), 1] : Fin 2 → ZMod 3) ∈ (A : Set _) := by
      simpa using AffineSubspace.vadd_mem_of_mem_direction h2dir h0A
    rw [hAS] at h2A
    revert h2A; decide

/-- **Errata Counterexample 2 (Subfield `𝔽_{q^e}` vs `𝔽_{p^e}`, `main.tex:223`)**: on
`V = Fin 2 → GaloisField 3 2` (`p = 3, h = 2, q = 9, n = 2`), the Frobenius graph
`S = {(x, x ^ 3) | x ∈ 𝔽_9}` has `|S| = 9`, contains `0`, satisfies the strict Storme–Sziklai
direction bound `2 * |D| < q + 3` (`8 < 12`, since `|D| = 4`), and has maximal exponent `e = 1`
(`1 ∣ 2`), so `S` is `𝔽_3`-linear (`𝔽_{p^1}`), **not** `𝔽_9`-linear (`𝔽_{q^1}`). -/
theorem errata_thm22_subfield_counterexample :
    ∃ S : Set (Fin 2 → GaloisField 3 2),
      (0 : Fin 2 → GaloisField 3 2) ∈ S ∧
      S.ncard =
        Nat.card (GaloisField 3 2) ^
          (Module.finrank (GaloisField 3 2) (Fin 2 → GaloisField 3 2) - 1) ∧
      2 * (Projectivization.affineDirectionSet (GaloisField 3 2) S).ncard <
        (Nat.card (GaloisField 3 2) + 3) *
          Nat.card (GaloisField 3 2) ^
            (Module.finrank (GaloisField 3 2) (Fin 2 → GaloisField 3 2) - 2) +
          2 * Projectivization.qSum (Nat.card (GaloisField 3 2))
            (Module.finrank (GaloisField 3 2) (Fin 2 → GaloisField 3 2) - 2) ∧
      Projectivization.IsMaxAffineDirectionPrimePow (GaloisField 3 2) 1 S ∧
      ¬ ∃ A : AffineSubspace (GaloisField 3 2) (Fin 2 → GaloisField 3 2),
        (A : Set (Fin 2 → GaloisField 3 2)) = S := by
  have hcardE : Nat.card (GaloisField 3 2) = 9 := GaloisField.card 3 2 (by norm_num)
  have hcharE : ringChar (GaloisField 3 2) = 3 := by
    have hchar : CharP (GaloisField 3 2) 3 :=
      (RingHom.charP_iff_charP (algebraMap (ZMod 3) (GaloisField 3 2)) 3).mp inferInstance
    exact CharP.eq (GaloisField 3 2) (ringChar.of_eq rfl) hchar
  let U : Submodule (ZMod 3) (Fin 2 → GaloisField 3 2) :=
    { carrier := {v : Fin 2 → GaloisField 3 2 | v 1 = (v 0) ^ 3}
      add_mem' := fun {u v} hu hv ↦ by
        change (u + v) 1 = ((u + v) 0) ^ 3
        change u 1 = (u 0) ^ 3 at hu
        change v 1 = (v 0) ^ 3 at hv
        simp only [Pi.add_apply]
        rw [hu, hv, ← add_pow_char]
      zero_mem' := by simp
      smul_mem' := fun c {v} hv ↦ by
        change (c • v) 1 = ((c • v) 0) ^ 3
        change v 1 = (v 0) ^ 3 at hv
        have hc3 : c ^ 3 = c := by fin_cases c <;> rfl
        simp only [Pi.smul_apply, Algebra.smul_def]
        rw [hv, mul_pow, ← map_pow, hc3] }
  classical
  let S : Set (Fin 2 → GaloisField 3 2) := (U : Set (Fin 2 → GaloisField 3 2))
  have hS_ncard : S.ncard = 9 := by
    have hbij : S = Set.range (fun x : GaloisField 3 2 ↦ ![x, x ^ 3]) := by
      ext v
      change v 1 = (v 0) ^ 3 ↔ ∃ x : GaloisField 3 2, ![x, x ^ 3] = v
      refine ⟨fun hv ↦ ⟨v 0, ?_⟩, ?_⟩
      · ext i; fin_cases i <;> simp [hv]
      · rintro ⟨x, rfl⟩; simp
    rw [hbij, Set.ncard_range_of_injective (fun x y h ↦ congr_fun h 0), hcardE]
  have hdimU : Module.finrank (ZMod 3) U = 2 := by
    have hcardU : Nat.card U = 3 ^ Module.finrank (ZMod 3) U := by
      simpa using Module.natCard_eq_pow_finrank (K := ZMod 3) (V := U)
    have hcardU9 : Nat.card U = 9 := by
      change Nat.card ↥S = 9
      rw [Nat.card_coe_set_eq]
      exact hS_ncard
    rw [hcardU9] at hcardU
    have : 3 ^ 2 = 3 ^ Module.finrank (ZMod 3) U := by omega
    exact (Nat.pow_right_injective (by norm_num) this).symm
  have hD_eq : Projectivization.affineDirectionSet (GaloisField 3 2) S =
      Projectivization.linearSet (GaloisField 3 2) U :=
    Projectivization.affineDirectionSet_eq_linearSet U
  have hD_le : (Projectivization.affineDirectionSet (GaloisField 3 2) S).ncard ≤ 4 := by
    rw [hD_eq]
    have h := Projectivization.ncard_linearSet_le_sum_pow (E := GaloisField 3 2) U
    rw [hdimU, Nat.card_zmod] at h
    simpa [Finset.sum_range_succ] using h
  have hnot_aff : ¬ ∃ A : AffineSubspace (GaloisField 3 2) (Fin 2 → GaloisField 3 2),
      (A : Set (Fin 2 → GaloisField 3 2)) = S := by
    rintro ⟨A, hAS⟩
    have h0A : (0 : Fin 2 → GaloisField 3 2) ∈ A := by
      have : (0 : Fin 2 → GaloisField 3 2) ∈ (A : Set _) := by rw [hAS]; exact U.zero_mem
      exact this
    have h1S : (![(1 : GaloisField 3 2), 1] : Fin 2 → GaloisField 3 2) ∈ S := by
      change (![(1 : GaloisField 3 2), 1] : Fin 2 → GaloisField 3 2) 1 =
        (![(1 : GaloisField 3 2), 1] 0) ^ 3
      simp
    have h1A : (![(1 : GaloisField 3 2), 1] : Fin 2 → GaloisField 3 2) ∈ A := by
      have : (![(1 : GaloisField 3 2), 1] : Fin 2 → GaloisField 3 2) ∈ (A : Set _) := by
        rw [hAS]; exact h1S
      exact this
    have hdir : (![(1 : GaloisField 3 2), 1] : Fin 2 → GaloisField 3 2) ∈ A.direction := by
      simpa using AffineSubspace.vsub_mem_direction h1A h0A
    have hall : ∀ c : GaloisField 3 2, c ^ 3 = c := by
      intro c
      have hcdir : (c • ![(1 : GaloisField 3 2), 1] : Fin 2 → GaloisField 3 2) ∈ A.direction :=
        A.direction.smul_mem c hdir
      have hcA : (c • ![(1 : GaloisField 3 2), 1] : Fin 2 → GaloisField 3 2) ∈ (A : Set _) := by
        simpa using AffineSubspace.vadd_mem_of_mem_direction hcdir h0A
      rw [hAS] at hcA
      have : c = c ^ 3 := by simpa [S, U] using hcA
      exact this.symm
    let p : Polynomial (GaloisField 3 2) := Polynomial.X ^ 3 - Polynomial.X
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hdeg : p.natDegree = 3 := by
        dsimp [p]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
      rw [hp0, Polynomial.natDegree_zero] at hdeg
      omega
    have hdeg_le : p.natDegree ≤ 3 := by
      dsimp [p]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
    let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
    have hsub : (Finset.univ : Finset (GaloisField 3 2)) ⊆ p.roots.toFinset := by
      intro c _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
      simp [p, hall c]
    have hcard_univ : (Finset.univ : Finset (GaloisField 3 2)).card = 9 := by
      simpa [Nat.card_eq_fintype_card] using hcardE
    have hcard_roots : p.roots.toFinset.card ≤ 3 :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hdeg_le)
    have := Finset.card_le_card hsub
    omega
  refine ⟨S, U.zero_mem, ?_, ?_, ?_, hnot_aff⟩
  · rw [hS_ncard, hcardE, Module.finrank_fin_fun]
    norm_num
  · rw [hcardE, Module.finrank_fin_fun]
    have hq0 : Projectivization.qSum 9 (2 - 2) = 0 := rfl
    rw [hq0]
    omega
  · have hdvd1 :
        Projectivization.HasAffineLineMultiplicityDvd (GaloisField 3 2)
          (ringChar (GaloisField 3 2) ^ 1) S := by
      rw [hcharE, pow_one, Projectivization.hasAffineLineMultiplicityDvd_iff, hD_eq]
      intro P hP v
      by_cases hne : (S ∩ Projectivization.affineLine (GaloisField 3 2) v P).Nonempty
      · obtain ⟨u₀, hu₀S, hu₀L⟩ := hne
        rw [← Projectivization.affineLine_eq_of_mem (GaloisField 3 2) hu₀L]
        have hbij : (S ∩ Projectivization.affineLine (GaloisField 3 2) u₀ P).ncard =
            ((P.submodule : Set (Fin 2 → GaloisField 3 2)) ∩
              (U : Set (Fin 2 → GaloisField 3 2))).ncard := by
          have himg : S ∩ Projectivization.affineLine (GaloisField 3 2) u₀ P =
              (fun z ↦ u₀ + z) ''
                ((P.submodule : Set (Fin 2 → GaloisField 3 2)) ∩
                  (U : Set (Fin 2 → GaloisField 3 2))) := by
            ext w
            simp only [Set.mem_inter_iff, Projectivization.mem_affineLine_iff, Set.mem_image]
            constructor
            · rintro ⟨hwS, hwP⟩
              exact ⟨w - u₀, ⟨hwP, U.sub_mem hwS hu₀S⟩, add_sub_cancel u₀ w⟩
            · rintro ⟨z, ⟨hzP, hzU⟩, rfl⟩
              exact ⟨U.add_mem hu₀S hzU, by simpa using hzP⟩
          rw [himg, Set.ncard_image_of_injective _ (add_right_injective u₀)]
        rw [hbij, Projectivization.ncard_submodule_inter_eq_pow_linearSetWeight, Nat.card_zmod]
        have hw1 : 1 ≤ Projectivization.linearSetWeight (GaloisField 3 2) U P :=
          (Projectivization.linearSetWeight_pos_iff_mem_linearSet U P).mpr hP
        exact dvd_pow_self 3 (by omega)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
        exact dvd_zero 3
    refine ⟨hdvd1, fun e' he' ↦ ?_⟩
    by_contra! hgt
    have he2 : 2 ≤ e' := by omega
    have hdvd9 : Projectivization.HasAffineLineMultiplicityDvd (GaloisField 3 2) 9 S := by
      intro P hP v
      have h := he' P hP v
      rw [hcharE] at h
      have h9 : 9 ∣ 3 ^ e' := by
        refine ⟨3 ^ (e' - 2), ?_⟩
        calc 3 ^ e' = 3 ^ (2 + (e' - 2)) := by congr 1; omega
          _ = 9 * 3 ^ (e' - 2) := by rw [pow_add]; norm_num
      exact dvd_trans h9 h
    have h1ne : (![(1 : GaloisField 3 2), 1] : Fin 2 → GaloisField 3 2) ≠ 0 := by simp
    let P₀ := Projectivization.mk (GaloisField 3 2) (![(1 : GaloisField 3 2), 1]) h1ne
    have hP₀ : P₀ ∈ Projectivization.affineDirectionSet (GaloisField 3 2) S := by
      rw [hD_eq, Projectivization.mk_mem_linearSet_iff]
      exact ⟨1, one_ne_zero, by
        change ((1 : GaloisField 3 2) • ![(1 : GaloisField 3 2), 1]) 1 =
          (((1 : GaloisField 3 2) • ![(1 : GaloisField 3 2), 1]) 0) ^ 3
        simp⟩
    have h9dvd := hdvd9 P₀ hP₀ 0
    have hpos : 0 < (S ∩ Projectivization.affineLine (GaloisField 3 2) 0 P₀).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr
        ⟨0, U.zero_mem, Projectivization.self_mem_affineLine (GaloisField 3 2) 0 P₀⟩
    have hge9 : 9 ≤ (S ∩ Projectivization.affineLine (GaloisField 3 2) 0 P₀).ncard :=
      Nat.le_of_dvd hpos h9dvd
    have hline_eq : Projectivization.affineLine (GaloisField 3 2) 0 P₀ =
        (P₀.submodule : Set (Fin 2 → GaloisField 3 2)) := by
      ext w; simp [Projectivization.mem_affineLine_iff]
    have hP₀_card : (P₀.submodule : Set (Fin 2 → GaloisField 3 2)).ncard = 9 := by
      have h1 : Module.finrank (GaloisField 3 2) P₀.submodule = 1 :=
        Projectivization.finrank_submodule P₀
      have h2 := Module.natCard_eq_pow_finrank (K := GaloisField 3 2) (V := P₀.submodule)
      rw [h1, pow_one, hcardE] at h2
      change Nat.card ↥(P₀.submodule : Set (Fin 2 → GaloisField 3 2)) = 9 at h2
      rwa [Nat.card_coe_set_eq] at h2
    rw [hline_eq] at hge9
    have heqS : S ∩ (P₀.submodule : Set (Fin 2 → GaloisField 3 2)) = S :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by rw [hS_ncard]; exact hge9)
    have heqP : S ∩ (P₀.submodule : Set (Fin 2 → GaloisField 3 2)) =
        (P₀.submodule : Set (Fin 2 → GaloisField 3 2)) :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by rw [hP₀_card]; exact hge9)
    exact hnot_aff ⟨P₀.submodule.toAffineSubspace, by simpa using heqP.symm.trans heqS⟩

/-- **Errata Counterexample 3 (Vacuous `e_l = 0` vs `e_l ≥ 1`, `main.tex:221-223`)**: on
`V = Fin 2 → ZMod 3` (`p = 3, h = 1, q = 3, n = 2`), the parabola `S = {(x, x ^ 2) | x ∈ ZMod 3}`
has `0 ∈ S`, `|S| = 3 = 3 ^ (2 - 1)`, and `|D| = 3`, so `main.tex:217`'s printed bound
`2 * |D| ≤ (q + 3) * q ^ (n - 2)` (`6 ≤ 6`) holds; moreover, for every affine line `l`, either
`|S ∩ l| = 1` or `p ^ 0 = 1 ∣ |S ∩ l|` with `0 ∣ h` (`gcd = 0`), yet `S` is **not** an affine
subspace over `ZMod 3` (`𝔽_{3^0}` is undefined and `S` is non-affine). -/
theorem errata_thm22_gcd_counterexample :
    ∃ S : Set (Fin 2 → ZMod 3),
      (0 : Fin 2 → ZMod 3) ∈ S ∧
      S.ncard = Nat.card (ZMod 3) ^ (Module.finrank (ZMod 3) (Fin 2 → ZMod 3) - 1) ∧
      2 * (Projectivization.affineDirectionSet (ZMod 3) S).ncard ≤
        (Nat.card (ZMod 3) + 3) *
          Nat.card (ZMod 3) ^ (Module.finrank (ZMod 3) (Fin 2 → ZMod 3) - 2) ∧
      Projectivization.HasAffineLineMultiplicityDvd (ZMod 3) (ringChar (ZMod 3) ^ 0) S ∧
      ¬ ∃ A : AffineSubspace (ZMod 3) (Fin 2 → ZMod 3),
        (A : Set (Fin 2 → ZMod 3)) = S := by
  obtain ⟨S, h0, hcard, hD, _, hnot⟩ := errata_thm22_bound_counterexample
  refine ⟨S, h0, hcard, hD, ?_, hnot⟩
  intro P _ v
  rw [pow_zero]
  exact one_dvd _

end DirectionsOfFunctions

/-! ### 2. Subsection 2.2 — Dual of `𝔽_q`-Subspaces -/

section TraceDualityPreliminaries

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [FiniteDimensional F E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  [FiniteDimensional E V] {ρ : E →+* E} {ρF : F →+* F}

omit [FiniteDimensional F E] [FiniteDimensional E V] in
/-- **`W^{⊥'} = W^⊥` on `E`-subspaces** (`main.tex:236`): for a sesquilinear form `B` on `V` with
surjective companion `ρ` and `Algebra.trace F E ≠ 0`, the right orthogonal complement of an
`E`-subspace `W : Submodule E V` under the trace-composed form `σ' = Tr_{E/F} ∘ B` coincides with
`(W.orthogonalBilin B).restrictScalars F`. -/
theorem orthogonal_traceComposeSesqForm_eq_orthogonal
    {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    (htr : Algebra.trace F E ≠ 0) (hρ : Function.Surjective ρ) (W : Submodule E V) :
    (W.restrictScalars F).orthogonalBilin (LinearMap.traceComposeSesqForm F B hcompat) =
      (W.orthogonalBilin B).restrictScalars F :=
  LinearMap.orthogonalBilin_traceComposeSesqForm_restrictScalars hcompat htr hρ W

/-- **Proposition 2.3** (`\label{prop:weightdual}`, `main.tex:238-242`; Polverino 2010,
Property 2.6): for any `F`-subspace `U : Submodule F V` and any `E`-subspace `W : Submodule E V`,
`dim_F (U^{⊥'} ∩ W^⊥) + dim_F U + dim_F W = dim_F (U ∩ W) + dim_F V` (stated in rearrangement-safe
`ℕ` addition form as well as exact signed `ℤ` form via `TraceDuality`). -/
theorem finrank_inf_traceDual_orthogonal
    {B : V →ₛₗ[ρ] V →ₗ[E] E}
    (hcompat : ∀ c : F, algebraMap F E (ρF c) = ρ (algebraMap F E c))
    (htr : Algebra.trace F E ≠ 0) (hρ : Function.Surjective ρ) (hρF : Function.Surjective ρF)
    (hB : B.Nondegenerate) (U : Submodule F V) (W : Submodule E V) :
    Module.finrank F
        ↥(U.orthogonalBilin (LinearMap.traceComposeSesqForm F B hcompat) ⊓
          (W.orthogonalBilin B).restrictScalars F) +
      Module.finrank F U + Module.finrank F (W.restrictScalars F) =
      Module.finrank F ↥(U ⊓ W.restrictScalars F) + Module.finrank F V := by
  let _ : FiniteDimensional F V := FiniteDimensional.trans F E V
  have h := LinearMap.finrank_inf_orthogonalBilin_traceComposeSesqForm_add
    hcompat htr hρ hρF hB W U
  have hW : Module.finrank F (W.restrictScalars F) = Module.finrank E W * Module.finrank F E := by
    change Module.finrank F ↥W = Module.finrank E ↥W * Module.finrank F E
    rw [← Module.finrank_mul_finrank F E W, mul_comm]
  have hV : Module.finrank F V = Module.finrank E V * Module.finrank F E := by
    rw [← Module.finrank_mul_finrank F E V, mul_comm]
  omega

end TraceDualityPreliminaries

end Papers.arxiv_2211_08180
