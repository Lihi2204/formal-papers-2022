module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Ehud Friedgut, Gil Kalai, Guy
   Kindler, "The Success Probability in Levine’s Hat Problem, and Independent Sets in Graphs",
   arXiv:2208.06858, https://arxiv.org/abs/2208.06858, DOI: https://doi.org/10.1137/22m1515975.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import PaperLib.Combinatorics.SimpleGraph.AvgInducedIndep
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Monotone.Basic
public import Papers.arxiv_2208_06858.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Tactic

/-!
# Random Subgraph Independence Parameters and Conjectures

This module formalizes Section 2.4 of Alon–Friedgut–Kalai–Kindler:
- the normalized independence number `barAlpha`,
- positively correlated `1/2`-marginal subset distributions `IsPosCorrHalfDist` (including the
  uniform subset distribution via the FKG inequality and the positive-correlation conditional
  marginal bound),
- the induced independence number `inducedIndepNum` (`(G.induce (W : Set V)).indepNum`) and
  random-subgraph parameters `alphaStar` (over vertex partitions `∀ v, ∃! i, v ∈ U i`) and
  `alphaStarStar` (reusing `SimpleGraph.avgInducedIndepRatio` from
  `PaperLib.Combinatorics.SimpleGraph.AvgInducedIndep`), including isomorphism invariance,
  disjoint-union invariance, bounds, and concrete anti-collapse witnesses
  `alphaStar (⊤ : SimpleGraph (Fin 2)) = 3 / 8`,
  `alphaStar (⊤ : SimpleGraph (Fin 2)) < barAlpha (⊤ : SimpleGraph (Fin 2))`, and
  `alphaStarStar (⊤ : SimpleGraph (Fin 2)) = 3 / 8`,
- the extremal gap functions `epsStar` (with `epsStar_le_one_eighth`), `epsStarStar`, and the
  open conjectures `RandomIndSetConjecture` and `AlphaStarConjecture`,

all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2208_06858

open Finset

section NormalizedIndepNum

/-- The normalized independence number `ᾱ(G) = α(G) / |V(G)|` of a finite graph. -/
noncomputable def barAlpha {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (G.indepNum : ℝ) / (Fintype.card V : ℝ)

/-- Definitional expansion of `barAlpha`. -/
theorem barAlpha_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    barAlpha G = (G.indepNum : ℝ) / (Fintype.card V : ℝ) := by rfl

/-- On an empty vertex type, `barAlpha G = 0`. -/
@[simp]
theorem barAlpha_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    barAlpha G = 0 := by
  simp [barAlpha_def]

/-- `barAlpha G` is nonnegative. -/
theorem barAlpha_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) : 0 ≤ barAlpha G := by
  rw [barAlpha_def]; positivity

/-- `barAlpha G` is at most `1`. -/
theorem barAlpha_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) : barAlpha G ≤ 1 := by
  rw [barAlpha_def]
  by_cases hV : Fintype.card V = 0
  · simp [hV]
  · rw [div_le_one (by positivity)]
    obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    exact_mod_cast hs.card_eq ▸ s.card_le_univ

/-- On a nonempty finite graph, `barAlpha G > 0`. -/
theorem barAlpha_pos {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    0 < barAlpha G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 : 1 ≤ G.indepNum := by
    simpa using (show G.IsIndepSet (({v} : Finset V) : Set V) by
      simp [SimpleGraph.IsIndepSet]).card_le_indepNum
  rw [barAlpha_def]
  positivity

/-- Graph isomorphisms preserve `barAlpha`. -/
theorem barAlpha_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    barAlpha G = barAlpha H := by
  rw [barAlpha_def, barAlpha_def, SimpleGraph.indepNum_eq_of_iso e, SimpleGraph.Iso.card_eq e]

/-- Disjoint union of `k ≥ 1` copies of `G` preserves `barAlpha`. -/
theorem barAlpha_disjointUnion_const {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) :
    barAlpha (SimpleGraph.disjointUnion fun _ : Fin k ↦ G) = barAlpha G := by
  rw [barAlpha_def, barAlpha_def, SimpleGraph.indepNum_disjointUnion, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Fintype.card_sigma, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul, Nat.cast_mul]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  exact mul_div_mul_left _ _ hk0

/-- The edgeless graph on a nonempty finite vertex type has `barAlpha = 1`. -/
@[simp]
theorem barAlpha_bot {V : Type*} [Fintype V] [Nonempty V] :
    barAlpha (⊥ : SimpleGraph V) = 1 := by
  rw [barAlpha_def, SimpleGraph.indepNum_bot, Nat.card_eq_fintype_card]
  exact div_self (by positivity)

/-- The complete graph on a nonempty finite vertex type has `barAlpha = 1 / |V|`. -/
@[simp]
theorem barAlpha_top {V : Type*} [Fintype V] [Nonempty V] :
    barAlpha (⊤ : SimpleGraph V) = 1 / (Fintype.card V : ℝ) := by
  rw [barAlpha_def, SimpleGraph.indepNum_top_of_nonempty, Nat.cast_one]

end NormalizedIndepNum

section PosCorrHalfDist

/-- A probability distribution `D` on `Finset (Fin r)` belongs to `𝒟_r` if every element `i`
lies in `R` with marginal probability `1 / 2` and all increasing (upper-set) events are
positively correlated under `D`. -/
def IsPosCorrHalfDist (r : ℕ) (D : Finset (Fin r) → ℝ) : Prop :=
  (∀ R : Finset (Fin r), 0 ≤ D R) ∧
  (∑ R : Finset (Fin r), D R = 1) ∧
  (∀ i : Fin r, ∑ R : Finset (Fin r) with i ∈ R, D R = 1 / 2) ∧
  ∀ U₁ U₂ : Finset (Finset (Fin r)),
    IsUpperSet (U₁ : Set (Finset (Fin r))) → IsUpperSet (U₂ : Set (Finset (Fin r))) →
      (∑ R ∈ U₁, D R) * (∑ R ∈ U₂, D R) ≤ ∑ R ∈ U₁ ∩ U₂, D R

/-- Definitional expansion of `IsPosCorrHalfDist`. -/
theorem isPosCorrHalfDist_def (r : ℕ) (D : Finset (Fin r) → ℝ) :
    IsPosCorrHalfDist r D ↔
      (∀ R : Finset (Fin r), 0 ≤ D R) ∧
      (∑ R : Finset (Fin r), D R = 1) ∧
      (∀ i : Fin r, ∑ R : Finset (Fin r) with i ∈ R, D R = 1 / 2) ∧
      ∀ U₁ U₂ : Finset (Finset (Fin r)),
        IsUpperSet (U₁ : Set (Finset (Fin r))) → IsUpperSet (U₂ : Set (Finset (Fin r))) →
          (∑ R ∈ U₁, D R) * (∑ R ∈ U₂, D R) ≤ ∑ R ∈ U₁ ∩ U₂, D R := by
  exact Iff.rfl

/-- Weights in a `IsPosCorrHalfDist` are nonnegative. -/
theorem IsPosCorrHalfDist.nonneg {r : ℕ} {D : Finset (Fin r) → ℝ}
    (hD : IsPosCorrHalfDist r D) (R : Finset (Fin r)) : 0 ≤ D R :=
  hD.1 R

/-- A `IsPosCorrHalfDist` has total mass `1`. -/
theorem IsPosCorrHalfDist.sum_eq_one {r : ℕ} {D : Finset (Fin r) → ℝ}
    (hD : IsPosCorrHalfDist r D) : ∑ R : Finset (Fin r), D R = 1 :=
  hD.2.1

/-- Every coordinate `i` has marginal probability `1 / 2` under `D`. -/
theorem IsPosCorrHalfDist.marginal_eq_half {r : ℕ} {D : Finset (Fin r) → ℝ}
    (hD : IsPosCorrHalfDist r D) (i : Fin r) :
    ∑ R : Finset (Fin r) with i ∈ R, D R = 1 / 2 :=
  hD.2.2.1 i

/-- Upper-set events are positively correlated under `D`. -/
theorem IsPosCorrHalfDist.pos_corr {r : ℕ} {D : Finset (Fin r) → ℝ}
    (hD : IsPosCorrHalfDist r D) {U₁ U₂ : Finset (Finset (Fin r))}
    (h₁ : IsUpperSet (U₁ : Set (Finset (Fin r))))
    (h₂ : IsUpperSet (U₂ : Set (Finset (Fin r)))) :
    (∑ R ∈ U₁, D R) * (∑ R ∈ U₂, D R) ≤ ∑ R ∈ U₁ ∩ U₂, D R :=
  hD.2.2.2 U₁ U₂ h₁ h₂

/-- Positive correlation conditional lower bound:
`(1 / 2) * Pr[J ⊆ R] ≤ Pr[insert i J ⊆ R]`. -/
theorem posCorrHalfDist_cond_ge_half {r : ℕ} {D : Finset (Fin r) → ℝ}
    (hD : IsPosCorrHalfDist r D) (i : Fin r) (J : Finset (Fin r)) :
    (1 / 2 : ℝ) * ∑ R : Finset (Fin r) with J ⊆ R, D R ≤
      ∑ R : Finset (Fin r) with insert i J ⊆ R, D R := by
  let U₁ : Finset (Finset (Fin r)) := Finset.univ.filter fun R ↦ i ∈ R
  let U₂ : Finset (Finset (Fin r)) := Finset.univ.filter fun R ↦ J ⊆ R
  have hU₁ : IsUpperSet (U₁ : Set (Finset (Fin r))) := by
    intro R₁ R₂ hle hR₁
    simp only [U₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hR₁ ⊢
    exact hle hR₁
  have hU₂ : IsUpperSet (U₂ : Set (Finset (Fin r))) := by
    intro R₁ R₂ hle hR₂
    simp only [U₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hR₂ ⊢
    exact hR₂.trans hle
  have hinter : U₁ ∩ U₂ = Finset.univ.filter fun R : Finset (Fin r) ↦ insert i J ⊆ R := by
    ext R
    simp [U₁, U₂, Finset.insert_subset_iff]
  have hcorr := hD.pos_corr hU₁ hU₂
  rw [hinter] at hcorr
  have hmarg : ∑ R ∈ U₁, D R = 1 / 2 := hD.marginal_eq_half i
  rw [hmarg] at hcorr
  exact hcorr

/-- The uniform probability distribution on `Finset (Fin r)`. -/
noncomputable def unifBoolSubsetDist (r : ℕ) : Finset (Fin r) → ℝ :=
  fun _ ↦ 1 / (2 ^ r : ℝ)

/-- Definitional expansion of `unifBoolSubsetDist`. -/
theorem unifBoolSubsetDist_def (r : ℕ) :
    unifBoolSubsetDist r = fun _ ↦ 1 / (2 ^ r : ℝ) := by rfl

/-- Evaluation of `unifBoolSubsetDist`. -/
@[simp]
theorem unifBoolSubsetDist_apply (r : ℕ) (R : Finset (Fin r)) :
    unifBoolSubsetDist r R = 1 / (2 ^ r : ℝ) := by rfl

/-- The uniform distribution on `Finset (Fin r)` lies in `IsPosCorrHalfDist r`, proved via
Mathlib's FKG inequality. -/
theorem unifBoolSubsetDist_isPosCorrHalfDist (r : ℕ) :
    IsPosCorrHalfDist r (unifBoolSubsetDist r) := by
  refine ⟨fun R ↦ by rw [unifBoolSubsetDist_apply]; positivity, ?_, ?_, ?_⟩
  · simp [unifBoolSubsetDist_apply, Fintype.card_finset]
  · intro i
    let toggle : (Finset (Fin r)) ≃ Finset (Fin r) :=
      { toFun := fun R ↦ if i ∈ R then R.erase i else insert i R
        invFun := fun R ↦ if i ∈ R then R.erase i else insert i R
        left_inv := fun R ↦ by
          by_cases hi : i ∈ R
          · simp [hi]
          · simp [hi]
        right_inv := fun R ↦ by
          by_cases hi : i ∈ R
          · simp [hi]
          · simp [hi] }
    let A : Finset (Finset (Fin r)) := Finset.univ.filter fun R ↦ i ∈ R
    have hdisj : Disjoint A (A.map toggle.toEmbedding) := by
      rw [Finset.disjoint_left]
      intro R hRA hRm
      obtain ⟨S, hSA, rfl⟩ := Finset.mem_map.mp hRm
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hRA hSA
      simp [toggle, hSA] at hRA
    have hunion : A ∪ A.map toggle.toEmbedding = Finset.univ := by
      ext R
      simp only [Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_univ,
        iff_true]
      by_cases hi : i ∈ R
      · exact Or.inl (by simp [A, hi])
      · refine Or.inr ⟨toggle R, ?_, toggle.apply_symm_apply R⟩
        simp [A, toggle, hi]
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin, ← two_mul] at hcard
    have hcardR : (2 : ℝ) * (A.card : ℝ) = (2 ^ r : ℝ) := by exact_mod_cast hcard
    have hsum : ∑ R ∈ A, unifBoolSubsetDist r R = (A.card : ℝ) / (2 ^ r : ℝ) := by
      simp [unifBoolSubsetDist_apply, div_eq_mul_inv]
    change ∑ R ∈ A, unifBoolSubsetDist r R = 1 / 2
    rw [hsum]
    have hpow : (2 ^ r : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff hpow (by norm_num)]
    linarith
  · intro U₁ U₂ hU₁ hU₂
    let f : (Fin r → Bool) → ℝ :=
      fun x ↦ if (Finset.univ.filter fun i ↦ x i = true) ∈ U₁ then 1 else 0
    let g : (Fin r → Bool) → ℝ :=
      fun x ↦ if (Finset.univ.filter fun i ↦ x i = true) ∈ U₂ then 1 else 0
    let μ : (Fin r → Bool) → ℝ := fun _ ↦ 1 / (2 ^ r : ℝ)
    let e : (Fin r → Bool) ≃ Finset (Fin r) :=
      { toFun := fun x ↦ Finset.univ.filter fun i ↦ x i = true
        invFun := fun R i ↦ decide (i ∈ R)
        left_inv := fun x ↦ by funext i; cases hx : x i <;> simp [hx]
        right_inv := fun R ↦ by ext i; simp }
    have he_mono : Monotone e := by
      intro x y hxy i hi
      dsimp [e] at hi ⊢
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ i, ?_⟩
      have hle := hxy i
      rw [hi.2] at hle
      cases hy : y i
      · rw [hy] at hle
        have hfalse : ¬ ((true : Bool) ≤ false) := by decide
        exact absurd hle hfalse
      · rfl
    have hf_mono : Monotone f := by
      intro x y hxy
      dsimp [f]
      split_ifs with hx hy
      · exact le_rfl
      · exact absurd (hU₁ (he_mono hxy) hx) hy
      · norm_num
      · exact le_rfl
    have hg_mono : Monotone g := by
      intro x y hxy
      dsimp [g]
      split_ifs with hx hy
      · exact le_rfl
      · exact absurd (hU₂ (he_mono hxy) hx) hy
      · norm_num
      · exact le_rfl
    have hfkg := fkg (μ := μ) (f := f) (g := g)
      (fun _ ↦ by positivity)
      (fun x ↦ by dsimp [f]; split_ifs <;> norm_num)
      (fun x ↦ by dsimp [g]; split_ifs <;> norm_num)
      hf_mono hg_mono (fun _ _ ↦ le_rfl)
    have hμ_sum : ∑ x : Fin r → Bool, μ x = 1 := by
      simp [μ, Fintype.card_bool, Fintype.card_fin]
    have h_f : ∑ x : Fin r → Bool, μ x * f x = ∑ R ∈ U₁, unifBoolSubsetDist r R := by
      rw [← Equiv.sum_comp e.symm]
      simp only [e, f, μ, unifBoolSubsetDist_apply, Equiv.coe_fn_symm_mk]
      have heq : ∀ R : Finset (Fin r),
          (Finset.univ.filter fun i : Fin r ↦ decide (i ∈ R) = true) = R := by
        intro R; ext i; simp
      simp_rw [heq, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    have h_g : ∑ x : Fin r → Bool, μ x * g x = ∑ R ∈ U₂, unifBoolSubsetDist r R := by
      rw [← Equiv.sum_comp e.symm]
      simp only [e, g, μ, unifBoolSubsetDist_apply, Equiv.coe_fn_symm_mk]
      have heq : ∀ R : Finset (Fin r),
          (Finset.univ.filter fun i : Fin r ↦ decide (i ∈ R) = true) = R := by
        intro R; ext i; simp
      simp_rw [heq, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    have h_fg : ∑ x : Fin r → Bool, μ x * (f x * g x) =
        ∑ R ∈ U₁ ∩ U₂, unifBoolSubsetDist r R := by
      rw [← Equiv.sum_comp e.symm]
      simp only [e, f, g, μ, unifBoolSubsetDist_apply, Equiv.coe_fn_symm_mk]
      have heq : ∀ R : Finset (Fin r),
          (Finset.univ.filter fun i : Fin r ↦ decide (i ∈ R) = true) = R := by
        intro R; ext i; simp
      simp_rw [heq]
      have hite : ∀ R : Finset (Fin r),
          ((if R ∈ U₁ then (1 : ℝ) else 0) * if R ∈ U₂ then 1 else 0) =
            if R ∈ U₁ ∩ U₂ then 1 else 0 := by
        intro R; by_cases h1 : R ∈ U₁ <;> by_cases h2 : R ∈ U₂ <;> simp [h1, h2]
      simp_rw [hite, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    rw [h_f, h_g, hμ_sum, one_mul, h_fg] at hfkg
    exact hfkg

end PosCorrHalfDist

section InducedIndepNum

/-- The independence number of the subgraph of `G` induced on a vertex subset `W`. -/
noncomputable def inducedIndepNum {V : Type*} (G : SimpleGraph V) (W : Finset V) : ℕ :=
  (G.induce (W : Set V)).indepNum

/-- `inducedIndepNum G W` equals `(G.induce (W : Set V)).indepNum`. -/
theorem inducedIndepNum_eq_indepNum_induce {V : Type*}
    (G : SimpleGraph V) (W : Finset V) :
    inducedIndepNum G W = (G.induce (W : Set V)).indepNum := by
  rw [inducedIndepNum]

/-- Definitional expansion of `inducedIndepNum`. -/
theorem inducedIndepNum_def {V : Type*} (G : SimpleGraph V) (W : Finset V) :
    inducedIndepNum G W =
      sSup {n : ℕ | ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I ⊆ W ∧ I.card = n} := by
  classical
  rw [inducedIndepNum_eq_indepNum_induce, SimpleGraph.indepNum]
  congr 1
  ext n
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, ?_⟩
    · intro x hx y hy hxy hadj
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk]
        at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact hs.isIndepSet ha hb (fun h ↦ hxy (congrArg Subtype.val h)) hadj
    · intro x hx
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx
      obtain ⟨a, _, rfl⟩ := hx
      exact a.2
    · rw [Finset.card_map, hs.card_eq]
  · rintro ⟨I, hI, hIW, rfl⟩
    refine ⟨I.subtype (· ∈ W), ⟨?_, ?_⟩⟩
    · intro x hx y hy hxy hadj
      rw [Finset.mem_coe, Finset.mem_subtype] at hx hy
      exact hI hx hy (Subtype.coe_ne_coe.mpr hxy) hadj
    · rw [Finset.card_subtype, Finset.filter_eq_self.mpr fun _ hx ↦ hIW hx]

/-- Every independent set contained in `W` has size at most `inducedIndepNum G W`. -/
theorem card_le_inducedIndepNum {V : Type*} {G : SimpleGraph V}
    {W I : Finset V} (hI : G.IsIndepSet (I : Set V)) (hIW : I ⊆ W) :
    I.card ≤ inducedIndepNum G W := by
  classical
  have hI' : (G.induce (W : Set V)).IsIndepSet ((I.subtype (· ∈ W) : Finset _) : Set _) := by
    intro x hx y hy hxy hadj
    rw [Finset.mem_coe, Finset.mem_subtype] at hx hy
    exact hI hx hy (Subtype.coe_ne_coe.mpr hxy) hadj
  have hcard : (I.subtype (· ∈ W)).card = I.card := by
    rw [Finset.card_subtype, Finset.filter_eq_self.mpr fun _ hx ↦ hIW hx]
  rw [inducedIndepNum_eq_indepNum_induce, ← hcard]
  exact hI'.card_le_indepNum

/-- There exists an independent set `I ⊆ W` of cardinality `inducedIndepNum G W`. -/
theorem exists_isIndepSet_subset_card_eq_inducedIndepNum {V : Type*}
    (G : SimpleGraph V) (W : Finset V) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I ⊆ W ∧ I.card = inducedIndepNum G W := by
  obtain ⟨s, hs⟩ := (G.induce (W : Set V)).exists_isNIndepSet_indepNum
  refine ⟨s.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, ?_⟩
  · intro x hx y hy hxy hadj
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk]
      at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hs.isIndepSet ha hb (fun h ↦ hxy (congrArg Subtype.val h)) hadj
  · intro x hx
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact a.2
  · rw [Finset.card_map, hs.card_eq, inducedIndepNum_eq_indepNum_induce]

/-- `inducedIndepNum G W ≤ G.indepNum`. -/
theorem inducedIndepNum_le_indepNum {V : Type*} [Finite V]
    (G : SimpleGraph V) (W : Finset V) :
    inducedIndepNum G W ≤ G.indepNum := by
  rw [inducedIndepNum_eq_indepNum_induce]
  exact SimpleGraph.indepNum_mono_embedding (SimpleGraph.Embedding.induce (W : Set V))

/-- `inducedIndepNum G` is monotone in `W`. -/
theorem inducedIndepNum_mono {V : Type*} (G : SimpleGraph V)
    {W₁ W₂ : Finset V} (hW : W₁ ⊆ W₂) :
    inducedIndepNum G W₁ ≤ inducedIndepNum G W₂ := by
  obtain ⟨I, hI, hIW₁, hcard⟩ := exists_isIndepSet_subset_card_eq_inducedIndepNum G W₁
  exact hcard ▸ card_le_inducedIndepNum hI (hIW₁.trans hW)

/-- `inducedIndepNum G W ≤ W.card`. -/
theorem inducedIndepNum_le_card {V : Type*} (G : SimpleGraph V) (W : Finset V) :
    inducedIndepNum G W ≤ W.card := by
  classical
  obtain ⟨I, hI⟩ := (G.induce (W : Set V)).exists_isNIndepSet_indepNum
  rw [inducedIndepNum_eq_indepNum_induce, ← hI.card_eq]
  exact I.card_le_univ.trans_eq (by simp)

/-- `inducedIndepNum G ∅ = 0`. -/
@[simp]
theorem inducedIndepNum_empty {V : Type*} (G : SimpleGraph V) :
    inducedIndepNum G ∅ = 0 :=
  Nat.eq_zero_of_le_zero ((inducedIndepNum_le_card G ∅).trans_eq Finset.card_empty)

/-- `inducedIndepNum G Finset.univ = G.indepNum`. -/
@[simp]
theorem inducedIndepNum_univ {V : Type*} [Fintype V] (G : SimpleGraph V) :
    inducedIndepNum G Finset.univ = G.indepNum := by
  refine le_antisymm (inducedIndepNum_le_indepNum G Finset.univ) ?_
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  exact hI.card_eq ▸ card_le_inducedIndepNum hI.isIndepSet (Finset.subset_univ I)

/-- Graph isomorphisms preserve `inducedIndepNum`. -/
theorem inducedIndepNum_map_iso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    inducedIndepNum H (S.map e.toEquiv.toEmbedding) = inducedIndepNum G S := by
  rw [inducedIndepNum_eq_indepNum_induce, inducedIndepNum_eq_indepNum_induce]
  exact (SimpleGraph.indepNum_eq_of_iso <| e.induce
    ⟨fun _ hv ↦ Finset.mem_map_of_mem _ hv, e.injective.injOn, fun _ hw ↦
      let ⟨v, hv, hvw⟩ := Finset.mem_map.mp hw; ⟨v, hv, hvw⟩⟩).symm

/-- In a complete graph, `inducedIndepNum ⊤ W` is `1` if `W.Nonempty` and `0` otherwise. -/
theorem inducedIndepNum_top {V : Type*} (W : Finset V) :
    inducedIndepNum (⊤ : SimpleGraph V) W = if W.Nonempty then 1 else 0 := by
  by_cases hW : W.Nonempty
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hW h, inducedIndepNum_eq_indepNum_induce]
    have : Nonempty (W : Set V) := ⟨⟨hW.choose, hW.choose_spec⟩⟩
    have htop : (⊤ : SimpleGraph V).induce (W : Set V) = ⊤ := by
      ext ⟨a, _⟩ ⟨b, _⟩; simp [Subtype.ext_iff]
    rw [htop, SimpleGraph.indepNum_top_of_nonempty]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hW, Finset.not_nonempty_iff_eq_empty.mp hW,
      inducedIndepNum_empty]

end InducedIndepNum

section RandomSubgraphParams

/-- The union of parts `U i` for `i ∈ R`, avoiding any `[DecidableEq V]` dependency. -/
noncomputable def partUnion {V : Type*} [Fintype V] {r : ℕ}
    (U : Fin r → Finset V) (R : Finset (Fin r)) : Finset V :=
  (Set.toFinite {v : V | ∃ i ∈ R, v ∈ U i}).toFinset

/-- Membership characterization for `partUnion`. -/
@[simp]
theorem mem_partUnion_iff {V : Type*} [Fintype V] {r : ℕ}
    {U : Fin r → Finset V} {R : Finset (Fin r)} {v : V} :
    v ∈ partUnion U R ↔ ∃ i ∈ R, v ∈ U i := by
  simp [partUnion]

/-- When `[DecidableEq V]` is available, `partUnion U R = R.biUnion U`. -/
theorem partUnion_eq_biUnion {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (U : Fin r → Finset V) (R : Finset (Fin r)) :
    partUnion U R = R.biUnion U := by
  ext v; simp

/-- The random-subgraph parameter `α*(G)` (`main.tex:404`), taking the supremum over positively
correlated `1/2`-marginal distributions `D` and vertex partitions `U : Fin r → Finset V`
(`∀ v, ∃! i, v ∈ U i`). -/
noncomputable def alphaStar {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup {x : ℝ | ∃ (r : ℕ) (D : Finset (Fin r) → ℝ) (U : Fin r → Finset V),
    IsPosCorrHalfDist r D ∧ (∀ v : V, ∃! i : Fin r, v ∈ U i) ∧
      x = ∑ R : Finset (Fin r),
        D R * ((inducedIndepNum G (partUnion U R) : ℝ) / (Fintype.card V : ℝ))}

/-- Definitional expansion of `alphaStar`. -/
theorem alphaStar_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    alphaStar G =
      sSup {x : ℝ | ∃ (r : ℕ) (D : Finset (Fin r) → ℝ) (U : Fin r → Finset V),
        IsPosCorrHalfDist r D ∧ (∀ v : V, ∃! i : Fin r, v ∈ U i) ∧
          x = ∑ R : Finset (Fin r),
            D R * ((inducedIndepNum G (partUnion U R) : ℝ) /
              (Fintype.card V : ℝ))} := by
  rfl

private theorem forall_existsUnique_iff_pairwise_disjoint_and_univ_subset_biUnion
    {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (U : Fin r → Finset V) :
    (∀ v : V, ∃! i : Fin r, v ∈ U i) ↔
      Pairwise (Function.onFun Disjoint U) ∧ Finset.univ ⊆ Finset.univ.biUnion U := by
  constructor
  · intro hpart
    refine ⟨fun i j hij ↦ Finset.disjoint_left.mpr fun v hvi hvj ↦ ?_,
      fun v _ ↦ by
        obtain ⟨i, hi, _⟩ := hpart v
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩⟩
    obtain ⟨k, _, hk⟩ := hpart v
    exact hij ((hk i hvi).trans (hk j hvj).symm)
  · rintro ⟨hdisj, hcov⟩ v
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp (hcov (Finset.mem_univ v))
    refine ⟨i, hvi, fun j hvj ↦ ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) hvj hvi

/-- Characterization of `alphaStar` via `Finset.biUnion` when `[DecidableEq V]` is present. -/
theorem alphaStar_eq_sSup_biUnion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    alphaStar G =
      sSup {x : ℝ | ∃ (r : ℕ) (D : Finset (Fin r) → ℝ) (U : Fin r → Finset V),
        IsPosCorrHalfDist r D ∧ Pairwise (Function.onFun Disjoint U) ∧
          (Finset.univ ⊆ Finset.univ.biUnion U) ∧
          x = ∑ R : Finset (Fin r),
            D R * ((inducedIndepNum G (R.biUnion U) : ℝ) / (Fintype.card V : ℝ))} := by
  rw [alphaStar_def]; congr 1; ext x; constructor
  · rintro ⟨r, D, U, hD, hpart, rfl⟩
    obtain ⟨hdisj, hcov⟩ :=
      (forall_existsUnique_iff_pairwise_disjoint_and_univ_subset_biUnion U).mp hpart
    exact ⟨r, D, U, hD, hdisj, hcov,
      Finset.sum_congr rfl fun R _ ↦ by rw [partUnion_eq_biUnion]⟩
  · rintro ⟨r, D, U, hD, hdisj, hcov, rfl⟩
    exact ⟨r, D, U, hD,
      (forall_existsUnique_iff_pairwise_disjoint_and_univ_subset_biUnion U).mpr ⟨hdisj, hcov⟩,
      Finset.sum_congr rfl fun R _ ↦ by rw [partUnion_eq_biUnion]⟩

private theorem alphaStar_set_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    {x : ℝ | ∃ (r : ℕ) (D : Finset (Fin r) → ℝ) (U : Fin r → Finset V),
      IsPosCorrHalfDist r D ∧ (∀ v : V, ∃! i : Fin r, v ∈ U i) ∧
        x = ∑ R : Finset (Fin r),
          D R * ((inducedIndepNum G (partUnion U R) : ℝ) /
            (Fintype.card V : ℝ))}.Nonempty :=
  ⟨_, 1, unifBoolSubsetDist 1, fun _ ↦ Finset.univ, unifBoolSubsetDist_isPosCorrHalfDist 1,
    fun v ↦ ⟨0, Finset.mem_univ v, fun i _ ↦ Subsingleton.elim i 0⟩, rfl⟩

private theorem le_barAlpha_of_mem_alphaStar_set {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∀ x ∈ {x : ℝ | ∃ (r : ℕ) (D : Finset (Fin r) → ℝ) (U : Fin r → Finset V),
      IsPosCorrHalfDist r D ∧ (∀ v : V, ∃! i : Fin r, v ∈ U i) ∧
        x = ∑ R : Finset (Fin r),
          D R * ((inducedIndepNum G (partUnion U R) : ℝ) / (Fintype.card V : ℝ))},
      x ≤ barAlpha G := by
  rintro x ⟨r, D, U, hD, _, rfl⟩
  calc
    ∑ R : Finset (Fin r),
        D R * ((inducedIndepNum G (partUnion U R) : ℝ) / (Fintype.card V : ℝ))
      ≤ ∑ R : Finset (Fin r), D R * barAlpha G := by
        refine Finset.sum_le_sum fun R _ ↦ mul_le_mul_of_nonneg_left ?_ (hD.nonneg R)
        rw [barAlpha_def]
        gcongr
        exact inducedIndepNum_le_indepNum G (partUnion U R)
    _ = (∑ R : Finset (Fin r), D R) * barAlpha G := (Finset.sum_mul _ _ _).symm
    _ = barAlpha G := by rw [hD.sum_eq_one, one_mul]

private theorem alphaStar_set_bddAbove {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove {x : ℝ | ∃ (r : ℕ) (D : Finset (Fin r) → ℝ) (U : Fin r → Finset V),
      IsPosCorrHalfDist r D ∧ (∀ v : V, ∃! i : Fin r, v ∈ U i) ∧
        x = ∑ R : Finset (Fin r),
          D R * ((inducedIndepNum G (partUnion U R) : ℝ) / (Fintype.card V : ℝ))} :=
  ⟨barAlpha G, le_barAlpha_of_mem_alphaStar_set G⟩

/-- Lower bound on `alphaStar G` from any `(r, D, U)` with `IsPosCorrHalfDist r D` and
vertex partition `U`. -/
theorem le_alphaStar {V : Type*} [Fintype V] (G : SimpleGraph V) {r : ℕ}
    {D : Finset (Fin r) → ℝ} (hD : IsPosCorrHalfDist r D) (U : Fin r → Finset V)
    (hpart : ∀ v : V, ∃! i : Fin r, v ∈ U i) :
    (∑ R : Finset (Fin r),
      D R * ((inducedIndepNum G (partUnion U R) : ℝ) / (Fintype.card V : ℝ))) ≤
      alphaStar G :=
  le_csSup (alphaStar_set_bddAbove G) ⟨r, D, U, hD, hpart, rfl⟩

/-- Lower bound on `alphaStar G` using `Finset.biUnion` for a pairwise disjoint vertex
cover `U`. -/
theorem le_alphaStar_of_biUnion {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {r : ℕ} {D : Finset (Fin r) → ℝ} (hD : IsPosCorrHalfDist r D) (U : Fin r → Finset V)
    (hdisj : Pairwise (Function.onFun Disjoint U))
    (hcov : Finset.univ ⊆ Finset.univ.biUnion U) :
    (∑ R : Finset (Fin r),
      D R * ((inducedIndepNum G (R.biUnion U) : ℝ) / (Fintype.card V : ℝ))) ≤
      alphaStar G :=
  (le_of_eq (Finset.sum_congr rfl fun R _ ↦ by rw [partUnion_eq_biUnion])).trans
    (le_alphaStar G hD U
      ((forall_existsUnique_iff_pairwise_disjoint_and_univ_subset_biUnion U).mpr ⟨hdisj, hcov⟩))

/-- `alphaStar G` is nonnegative. -/
theorem alphaStar_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) : 0 ≤ alphaStar G := by
  rw [alphaStar_def]
  refine Real.sSup_nonneg ?_
  rintro x ⟨r, D, U, hD, _, rfl⟩
  exact Finset.sum_nonneg fun R _ ↦ mul_nonneg (hD.nonneg R) (by positivity)

/-- `alphaStar G ≤ barAlpha G`. -/
theorem alphaStar_le_barAlpha {V : Type*} [Fintype V] (G : SimpleGraph V) :
    alphaStar G ≤ barAlpha G :=
  csSup_le (alphaStar_set_nonempty G) (le_barAlpha_of_mem_alphaStar_set G)

/-- `alphaStar G ≤ 1`. -/
theorem alphaStar_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) : alphaStar G ≤ 1 :=
  (alphaStar_le_barAlpha G).trans (barAlpha_le_one G)

/-- On an empty vertex type, `alphaStar G = 0`. -/
@[simp]
theorem alphaStar_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    alphaStar G = 0 :=
  le_antisymm (by simpa using alphaStar_le_barAlpha G) (alphaStar_nonneg G)

private theorem alphaStar_le_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    alphaStar G ≤ alphaStar H := by
  refine csSup_le (alphaStar_set_nonempty G) ?_
  rintro x ⟨r, D, U, hD, hpart, rfl⟩
  let U' : Fin r → Finset W := fun i ↦ (U i).map e.toEquiv.toEmbedding
  have hpart' : ∀ w : W, ∃! i : Fin r, w ∈ U' i := by
    intro w
    obtain ⟨i, hi, huniq⟩ := hpart (e.symm w)
    refine ⟨i, Finset.mem_map.mpr ⟨e.symm w, hi, e.apply_symm_apply w⟩, fun j hj ↦ ?_⟩
    obtain ⟨v, hv, hev⟩ := Finset.mem_map.mp hj
    have hveq : e.symm w = v := e.toEquiv.symm_apply_eq.mpr hev.symm
    exact huniq j (hveq ▸ hv)
  have hsub_eq : ∀ R : Finset (Fin r),
      partUnion U' R = (partUnion U R).map e.toEquiv.toEmbedding := by
    intro R
    ext w
    simp only [mem_partUnion_iff, Finset.mem_map, Equiv.coe_toEmbedding, U']
    constructor
    · rintro ⟨i, hiR, v, hv, rfl⟩
      exact ⟨v, ⟨i, hiR, hv⟩, rfl⟩
    · rintro ⟨v, ⟨i, hiR, hv⟩, rfl⟩
      exact ⟨i, hiR, v, hv, rfl⟩
  refine le_trans (le_of_eq ?_) (le_alphaStar H hD U' hpart')
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [hsub_eq R, inducedIndepNum_map_iso e, SimpleGraph.Iso.card_eq e]

/-- Graph isomorphisms preserve `alphaStar`. -/
theorem alphaStar_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    alphaStar G = alphaStar H :=
  le_antisymm (alphaStar_le_of_iso e) (alphaStar_le_of_iso e.symm)

/-- The binomial random-subset parameter `α**(G)` (`main.tex:405`), reusing
`SimpleGraph.avgInducedIndepRatio`. -/
noncomputable abbrev alphaStarStar {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  G.avgInducedIndepRatio

/-- `alphaStarStar G` equals `G.avgInducedIndepRatio`. -/
theorem alphaStarStar_eq_avgInducedIndepRatio {V : Type*} [Fintype V] (G : SimpleGraph V) :
    alphaStarStar G = G.avgInducedIndepRatio :=
  rfl

/-- Definitional expansion of `alphaStarStar`. -/
theorem alphaStarStar_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    alphaStarStar G =
      (∑ W : Finset V, (inducedIndepNum G W : ℝ) / (Fintype.card V : ℝ)) /
        (2 ^ Fintype.card V : ℝ) := by
  rw [alphaStarStar_eq_avgInducedIndepRatio, SimpleGraph.avgInducedIndepRatio_def,
    SimpleGraph.avgInducedIndepNum_def, div_right_comm, Finset.sum_div]
  simp_rw [inducedIndepNum_eq_indepNum_induce]

/-- On an empty vertex type, `alphaStarStar G = 0`. -/
@[simp]
theorem alphaStarStar_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    alphaStarStar G = 0 := by
  rw [alphaStarStar_eq_avgInducedIndepRatio, SimpleGraph.avgInducedIndepRatio_def,
    Fintype.card_eq_zero, Nat.cast_zero, div_zero]

/-- `alphaStarStar G` is nonnegative. -/
theorem alphaStarStar_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ alphaStarStar G :=
  SimpleGraph.avgInducedIndepRatio_nonneg G

/-- `alphaStarStar G ≤ alphaStar G`. -/
theorem alphaStarStar_le_alphaStar {V : Type*} [Fintype V] (G : SimpleGraph V) :
    alphaStarStar G ≤ alphaStar G := by
  by_cases hV : Nonempty V
  · classical
    let r := Fintype.card V
    let e : Fin r ≃ V := (Fintype.equivFin V).symm
    let U : Fin r → Finset V := fun i ↦ {e i}
    have hpart : ∀ v : V, ∃! i : Fin r, v ∈ U i := by
      intro v
      refine ⟨e.symm v, by simp [U], fun j hj ↦ ?_⟩
      simp only [U, Finset.mem_singleton] at hj
      exact (e.symm_apply_eq.mpr hj).symm
    have hsub : ∀ R : Finset (Fin r), partUnion U R = R.map e.toEmbedding := by
      intro R; ext v
      simp only [mem_partUnion_iff, Finset.mem_map, Equiv.coe_toEmbedding, U,
        Finset.mem_singleton]
      exact ⟨fun ⟨i, hi, hv⟩ ↦ ⟨i, hi, hv.symm⟩, fun ⟨i, hi, hv⟩ ↦ ⟨i, hi, hv.symm⟩⟩
    let E : Finset (Fin r) ≃ Finset V :=
      { toFun := fun R ↦ R.map e.toEmbedding
        invFun := fun W ↦ W.map e.symm.toEmbedding
        left_inv := fun R ↦ by ext i; simp
        right_inv := fun W ↦ by ext v; simp }
    have hsum :
        (∑ R : Finset (Fin r),
          unifBoolSubsetDist r R *
            ((inducedIndepNum G (partUnion U R) : ℝ) / (Fintype.card V : ℝ))) =
          alphaStarStar G := by
      simp_rw [hsub, unifBoolSubsetDist_apply, one_div, ← Finset.mul_sum]
      have hcomp :
          (∑ R : Finset (Fin r), (inducedIndepNum G (R.map e.toEmbedding) : ℝ) /
              (Fintype.card V : ℝ)) =
            ∑ W : Finset V, (inducedIndepNum G W : ℝ) / (Fintype.card V : ℝ) :=
        Equiv.sum_comp E (fun W ↦ (inducedIndepNum G W : ℝ) / (Fintype.card V : ℝ))
      rw [hcomp, alphaStarStar_def, div_eq_inv_mul]
    exact hsum ▸ le_alphaStar G (unifBoolSubsetDist_isPosCorrHalfDist r) U hpart
  · rw [not_nonempty_iff] at hV
    rw [alphaStarStar_of_isEmpty, alphaStar_of_isEmpty]

/-- `alphaStarStar G ≤ barAlpha G`. -/
theorem alphaStarStar_le_barAlpha {V : Type*} [Fintype V] (G : SimpleGraph V) :
    alphaStarStar G ≤ barAlpha G :=
  (alphaStarStar_le_alphaStar G).trans (alphaStar_le_barAlpha G)

private theorem sum_card_inter_finset {V : Type*} [Fintype V] [DecidableEq V] (I : Finset V) :
    ∑ W : Finset V, ((I ∩ W).card : ℝ) = (I.card : ℝ) * (2 ^ Fintype.card V : ℝ) / 2 := by
  have hinter : ∀ W : Finset V,
      ((I ∩ W).card : ℝ) = ∑ v ∈ I, (if v ∈ W then (1 : ℝ) else 0) := by
    intro W
    have h1 : I ∩ W = I.filter (· ∈ W) := by ext v; simp
    rw [h1, Finset.card_filter]
    push_cast
    rfl
  simp_rw [hinter]
  rw [Finset.sum_comm]
  have hvertex : ∀ v : V,
      (∑ W : Finset V, (if v ∈ W then (1 : ℝ) else 0)) = (2 ^ Fintype.card V : ℝ) / 2 := by
    intro v
    let toggle : Finset V ≃ Finset V :=
      { toFun := fun W ↦ if v ∈ W then W.erase v else insert v W
        invFun := fun W ↦ if v ∈ W then W.erase v else insert v W
        left_inv := fun W ↦ by
          by_cases hv : v ∈ W
          · simp [hv]
          · simp [hv]
        right_inv := fun W ↦ by
          by_cases hv : v ∈ W
          · simp [hv]
          · simp [hv] }
    let A : Finset (Finset V) := Finset.univ.filter fun W ↦ v ∈ W
    have hdisj : Disjoint A (A.map toggle.toEmbedding) := by
      rw [Finset.disjoint_left]
      intro W hWA hWm
      obtain ⟨U, hUA, rfl⟩ := Finset.mem_map.mp hWm
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hWA hUA
      simp [toggle, hUA] at hWA
    have hunion : A ∪ A.map toggle.toEmbedding = Finset.univ := by
      ext W
      simp only [Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_univ,
        iff_true]
      by_cases hv : v ∈ W
      · exact Or.inl (by simp [A, hv])
      · refine Or.inr ⟨toggle W, ?_, toggle.apply_symm_apply W⟩
        simp [A, toggle, hv]
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_univ,
      Fintype.card_finset, ← two_mul] at hcard
    have hcardR : (2 : ℝ) * (A.card : ℝ) = (2 ^ Fintype.card V : ℝ) := by exact_mod_cast hcard
    rw [← Finset.sum_filter]
    change (∑ _ ∈ A, (1 : ℝ)) = _
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  calc
    ∑ v ∈ I, ∑ W : Finset V, (if v ∈ W then (1 : ℝ) else 0)
      = ∑ _v ∈ I, (2 ^ Fintype.card V : ℝ) / 2 := Finset.sum_congr rfl fun v _ ↦ hvertex v
    _ = (I.card : ℝ) * ((2 ^ Fintype.card V : ℝ) / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (I.card : ℝ) * (2 ^ Fintype.card V : ℝ) / 2 := (mul_div_assoc _ _ _).symm

/-- Lower bound `(1 / 2) * barAlpha G ≤ alphaStarStar G`. -/
theorem half_barAlpha_le_alphaStarStar {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (1 / 2 : ℝ) * barAlpha G ≤ alphaStarStar G := by
  by_cases hV : Nonempty V
  · classical
    obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    have hle : ∀ W : Finset V, (I ∩ W).card ≤ inducedIndepNum G W := fun W ↦
      card_le_inducedIndepNum
        (hI.isIndepSet.mono (Finset.coe_subset.mpr Finset.inter_subset_left))
        Finset.inter_subset_right
    have hsum :
        (∑ W : Finset V, ((I ∩ W).card : ℝ)) ≤ ∑ W : Finset V, (inducedIndepNum G W : ℝ) :=
      Finset.sum_le_sum fun W _ ↦ by exact_mod_cast hle W
    rw [sum_card_inter_finset I, hI.card_eq] at hsum
    rw [barAlpha_def, alphaStarStar_def, ← Finset.sum_div, div_div]
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
    have h2pos : (0 : ℝ) < (2 ^ Fintype.card V : ℝ) := by positivity
    rw [one_div]
    field_simp
    linarith
  · rw [not_nonempty_iff] at hV
    rw [barAlpha_of_isEmpty, mul_zero, alphaStarStar_of_isEmpty]

/-- Universal upper bound `alphaStarStar G ≤ 1 / 2`. -/
theorem alphaStarStar_le_half {V : Type*} [Fintype V] (G : SimpleGraph V) :
    alphaStarStar G ≤ 1 / 2 :=
  SimpleGraph.avgInducedIndepRatio_le_half G

/-- Graph isomorphisms preserve `alphaStarStar`. -/
theorem alphaStarStar_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    alphaStarStar G = alphaStarStar H :=
  SimpleGraph.avgInducedIndepRatio_eq_of_iso e

/-- Disjoint union of `k ≥ 1` copies of `G` preserves `alphaStarStar`. -/
theorem alphaStarStar_disjointUnion_const {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) :
    alphaStarStar (SimpleGraph.disjointUnion fun _ : Fin k ↦ G) = alphaStarStar G :=
  SimpleGraph.avgInducedIndepRatio_disjointUnion_const G hk

private theorem inducedIndepNum_sum {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (S₁ : Finset V) (S₂ : Finset W) :
    inducedIndepNum (G ⊕g H) (S₁.disjSum S₂) =
      inducedIndepNum G S₁ + inducedIndepNum H S₂ := by
  let e : ((G.induce (S₁ : Set V)) ⊕g (H.induce (S₂ : Set W))) ≃g
      ((G ⊕g H).induce ((S₁.disjSum S₂ : Finset (V ⊕ W)) : Set (V ⊕ W))) :=
    { toFun := fun
        | .inl ⟨v, hv⟩ => ⟨.inl v, by simpa using hv⟩
        | .inr ⟨w, hw⟩ => ⟨.inr w, by simpa using hw⟩
      invFun := fun
        | ⟨.inl v, hv⟩ => .inl ⟨v, by simpa using hv⟩
        | ⟨.inr w, hw⟩ => .inr ⟨w, by simpa using hw⟩
      left_inv := by rintro (⟨v, hv⟩ | ⟨w, hw⟩) <;> rfl
      right_inv := by rintro ⟨v | w, h⟩ <;> rfl
      map_rel_iff' := by
        rintro (⟨v₁, _⟩ | ⟨w₁, _⟩) (⟨v₂, _⟩ | ⟨w₂, _⟩) <;> simp }
  simp_rw [inducedIndepNum_eq_indepNum_induce]
  exact (SimpleGraph.indepNum_eq_of_iso e).symm.trans (SimpleGraph.indepNum_sum_eq_add _ _)

/-- Formula for `alphaStarStar` of a binary disjoint sum `G ⊕g H`. -/
theorem alphaStarStar_sum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    ((Fintype.card V + Fintype.card W : ℕ) : ℝ) * alphaStarStar (G ⊕g H) =
      (Fintype.card V : ℝ) * alphaStarStar G + (Fintype.card W : ℝ) * alphaStarStar H := by
  classical
  by_cases hV : IsEmpty V
  · have e : (G ⊕g H) ≃g H :=
      { toFun := fun | .inl v => isEmptyElim v | .inr w => w
        invFun := .inr
        left_inv := fun | .inl v => isEmptyElim v | .inr _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by
          intro x y
          rcases x with v | w <;> rcases y with v' | w'
          · exact isEmptyElim v
          · exact isEmptyElim v
          · exact isEmptyElim v'
          · simp }
    simp [alphaStarStar_eq_of_iso e, Fintype.card_eq_zero]
  by_cases hW : IsEmpty W
  · have e : (G ⊕g H) ≃g G :=
      { toFun := fun | .inl v => v | .inr w => isEmptyElim w
        invFun := .inl
        left_inv := fun | .inl _ => rfl | .inr w => isEmptyElim w
        right_inv := fun _ => rfl
        map_rel_iff' := by
          intro x y
          rcases x with v | w <;> rcases y with v' | w'
          · simp
          · exact isEmptyElim w'
          · exact isEmptyElim w
          · exact isEmptyElim w }
    simp [alphaStarStar_eq_of_iso e, Fintype.card_eq_zero]
  rw [not_isEmpty_iff] at hV hW
  let E : Finset V × Finset W ≃ Finset (V ⊕ W) :=
    { toFun := fun p ↦ p.1.disjSum p.2
      invFun := fun S ↦ (S.toLeft, S.toRight)
      left_inv := fun p ↦ Prod.ext (by ext v; simp) (by ext w; simp)
      right_inv := fun S ↦ by ext (v | w) <;> simp }
  have hsum :
      (∑ S : Finset (V ⊕ W), (inducedIndepNum (G ⊕g H) S : ℝ)) =
        (2 ^ Fintype.card W : ℝ) * (∑ S₁ : Finset V, (inducedIndepNum G S₁ : ℝ)) +
          (2 ^ Fintype.card V : ℝ) * (∑ S₂ : Finset W, (inducedIndepNum H S₂ : ℝ)) := by
    rw [← Equiv.sum_comp E, Fintype.sum_prod_type]
    have hsplit :
        (∑ S₁ : Finset V, ∑ S₂ : Finset W, (inducedIndepNum (G ⊕g H) (E (S₁, S₂)) : ℝ)) =
          ∑ S₁ : Finset V, ∑ S₂ : Finset W,
            ((inducedIndepNum G S₁ : ℝ) + (inducedIndepNum H S₂ : ℝ)) := by
      refine Finset.sum_congr rfl fun S₁ _ ↦ Finset.sum_congr rfl fun S₂ _ ↦ ?_
      change (inducedIndepNum (G ⊕g H) (S₁.disjSum S₂) : ℝ) = _
      rw [inducedIndepNum_sum]
      push_cast
      rfl
    rw [hsplit]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
      nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring
  rw [alphaStarStar_def, alphaStarStar_def, alphaStarStar_def, ← Finset.sum_div,
    ← Finset.sum_div, ← Finset.sum_div, hsum, Fintype.card_sum, div_div, div_div, div_div]
  have hVpos : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have hWpos : (Fintype.card W : ℝ) ≠ 0 := by positivity
  have hVWpos : ((Fintype.card V + Fintype.card W : ℕ) : ℝ) ≠ 0 := by positivity
  have h2V : (2 ^ Fintype.card V : ℝ) ≠ 0 := by positivity
  have h2W : (2 ^ Fintype.card W : ℝ) ≠ 0 := by positivity
  have hpow : (2 ^ (Fintype.card V + Fintype.card W) : ℝ) =
      (2 ^ Fintype.card V : ℝ) * (2 ^ Fintype.card W : ℝ) := by
    rw [pow_add]
  rw [hpow]
  field_simp [hVpos, hWpos, hVWpos, h2V, h2W]

/-- Concrete witness: `alphaStarStar (⊤ : SimpleGraph (Fin 2)) = 3 / 8`. -/
theorem alphaStarStar_top_fin_two :
    alphaStarStar (⊤ : SimpleGraph (Fin 2)) = 3 / 8 := by
  rw [alphaStarStar_def, Fintype.card_fin]
  have hterm : ∀ W : Finset (Fin 2),
      ((inducedIndepNum (⊤ : SimpleGraph (Fin 2)) W : ℝ) / ((2 : ℕ) : ℝ)) =
        if W = ∅ then 0 else 1 / 2 := fun W ↦ by
    rw [inducedIndepNum_top]
    by_cases hW : W.Nonempty
    · simp [hW, Finset.nonempty_iff_ne_empty.mp hW]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hW]
  have hsub : Finset.univ.filter (fun W : Finset (Fin 2) ↦ ¬W = ∅) =
      Finset.univ.erase (∅ : Finset (Fin 2)) := by ext W; simp [Finset.mem_erase]
  have hcard : (Finset.univ.erase (∅ : Finset (Fin 2))).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
    norm_num
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    hsub, hcard, nsmul_eq_mul]
  norm_num

/-- Concrete anti-collapse witness: `alphaStar (⊤ : SimpleGraph (Fin 2)) = 3 / 8`. -/
theorem alphaStar_top_fin_two :
    alphaStar (⊤ : SimpleGraph (Fin 2)) = 3 / 8 := by
  refine le_antisymm ?_ (alphaStarStar_top_fin_two ▸ alphaStarStar_le_alphaStar _)
  rw [alphaStar_def]
  refine csSup_le (alphaStar_set_nonempty _) ?_
  rintro x ⟨r, D, U, hD, hpart, rfl⟩
  obtain ⟨i₀, hi₀, huniq₀⟩ := hpart 0
  obtain ⟨i₁, hi₁, huniq₁⟩ := hpart 1
  have hne_iff : ∀ R : Finset (Fin r), (partUnion U R).Nonempty ↔ i₀ ∈ R ∨ i₁ ∈ R := fun R ↦
    ⟨fun ⟨v, hv⟩ ↦ by
        obtain ⟨j, hjR, hvj⟩ := mem_partUnion_iff.mp hv
        fin_cases v
        · exact Or.inl (huniq₀ j hvj ▸ hjR)
        · exact Or.inr (huniq₁ j hvj ▸ hjR),
      fun h ↦ h.elim (fun h0 ↦ ⟨0, mem_partUnion_iff.mpr ⟨i₀, h0, hi₀⟩⟩)
        (fun h1 ↦ ⟨1, mem_partUnion_iff.mpr ⟨i₁, h1, hi₁⟩⟩)⟩
  have hterm : ∀ R : Finset (Fin r),
      D R * ((inducedIndepNum (⊤ : SimpleGraph (Fin 2)) (partUnion U R) : ℝ) /
          (Fintype.card (Fin 2) : ℝ)) =
        (1 / 2 : ℝ) * (if i₀ ∈ R ∨ i₁ ∈ R then D R else 0) := fun R ↦ by
    rw [inducedIndepNum_top, Fintype.card_fin]
    by_cases hR : i₀ ∈ R ∨ i₁ ∈ R
    · simp [(hne_iff R).mpr hR, hR, mul_comm]
    · have hne : ¬(partUnion U R).Nonempty := fun h ↦ hR ((hne_iff R).mp h)
      simp [hne, hR]
  have hUp : ∀ i : Fin r,
      IsUpperSet ((Finset.univ.filter (i ∈ ·) : Finset (Finset (Fin r))) :
        Set (Finset (Fin r))) :=
    fun i _ _ hle hR ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
      exact hle hR
  let U₀ : Finset (Finset (Fin r)) := Finset.univ.filter (i₀ ∈ ·)
  let U₁ : Finset (Finset (Fin r)) := Finset.univ.filter (i₁ ∈ ·)
  have hcorr := hD.pos_corr (hUp i₀) (hUp i₁)
  rw [hD.marginal_eq_half i₀, hD.marginal_eq_half i₁] at hcorr
  have hunion_eq : Finset.univ.filter (fun R : Finset (Fin r) ↦ i₀ ∈ R ∨ i₁ ∈ R) = U₀ ∪ U₁ := by
    ext R; simp [U₀, U₁]
  have hunion_inter :
      ∑ R ∈ U₀ ∪ U₁, D R + ∑ R ∈ U₀ ∩ U₁, D R = ∑ R ∈ U₀, D R + ∑ R ∈ U₁, D R :=
    Finset.sum_union_inter
  rw [hD.marginal_eq_half i₀, hD.marginal_eq_half i₁] at hunion_inter
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_filter, hunion_eq]
  linarith

/-- Anti-collapse witness:
`alphaStar (⊤ : SimpleGraph (Fin 2)) < barAlpha (⊤ : SimpleGraph (Fin 2))`. -/
theorem alphaStar_top_fin_two_lt_barAlpha :
    alphaStar (⊤ : SimpleGraph (Fin 2)) < barAlpha (⊤ : SimpleGraph (Fin 2)) := by
  have hbar : barAlpha (⊤ : SimpleGraph (Fin 2)) = 1 / 2 := by simp
  rw [alphaStar_top_fin_two, hbar]
  norm_num

end RandomSubgraphParams

section EpsilonAndConjectures

/-- Extremal gap `ε*(α)` (`main.tex:406`). -/
noncomputable def epsStar (α : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)),
    α ≤ barAlpha G ∧ x = barAlpha G - alphaStar G}

/-- Extremal gap `ε**(α)` (`main.tex:407`). -/
noncomputable def epsStarStar (α : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)),
    α ≤ barAlpha G ∧ x = barAlpha G - alphaStarStar G}

/-- Definitional expansion of `epsStar`. -/
theorem epsStar_def (α : ℝ) :
    epsStar α =
      sInf {x : ℝ | ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)),
        α ≤ barAlpha G ∧ x = barAlpha G - alphaStar G} := by rfl

/-- Definitional expansion of `epsStarStar`. -/
theorem epsStarStar_def (α : ℝ) :
    epsStarStar α =
      sInf {x : ℝ | ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)),
        α ≤ barAlpha G ∧ x = barAlpha G - alphaStarStar G} := by rfl

/-- `epsStar α` is nonnegative for all `α`. -/
theorem epsStar_nonneg (α : ℝ) : 0 ≤ epsStar α := by
  rw [epsStar_def]
  refine Real.sInf_nonneg ?_
  rintro x ⟨n, _, G, _, rfl⟩
  exact sub_nonneg.mpr (alphaStar_le_barAlpha G)

/-- `epsStarStar α` is nonnegative for all `α`. -/
theorem epsStarStar_nonneg (α : ℝ) : 0 ≤ epsStarStar α := by
  rw [epsStarStar_def]
  refine Real.sInf_nonneg ?_
  rintro x ⟨n, _, G, _, rfl⟩
  exact sub_nonneg.mpr (alphaStarStar_le_barAlpha G)

private theorem epsStar_set_nonempty {α : ℝ} (hα : α ≤ 1) :
    {x : ℝ | ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)),
      α ≤ barAlpha G ∧ x = barAlpha G - alphaStar G}.Nonempty :=
  ⟨_, 1, inferInstance, (⊥ : SimpleGraph (Fin 1)), by simpa using hα, rfl⟩

private theorem epsStarStar_set_nonempty {α : ℝ} (hα : α ≤ 1) :
    {x : ℝ | ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)),
      α ≤ barAlpha G ∧ x = barAlpha G - alphaStarStar G}.Nonempty :=
  ⟨_, 1, inferInstance, (⊥ : SimpleGraph (Fin 1)), by simpa using hα, rfl⟩

private theorem epsStar_set_bddBelow (α : ℝ) :
    BddBelow {x : ℝ | ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)),
      α ≤ barAlpha G ∧ x = barAlpha G - alphaStar G} :=
  ⟨0, fun _ ⟨_, _, G, _, hx⟩ ↦ hx ▸ sub_nonneg.mpr (alphaStar_le_barAlpha G)⟩

private theorem epsStarStar_set_bddBelow (α : ℝ) :
    BddBelow {x : ℝ | ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)),
      α ≤ barAlpha G ∧ x = barAlpha G - alphaStarStar G} :=
  ⟨0, fun _ ⟨_, _, G, _, hx⟩ ↦ hx ▸ sub_nonneg.mpr (alphaStarStar_le_barAlpha G)⟩

/-- `epsStar` is monotone on `(-∞, 1]`. -/
theorem monotoneOn_epsStar : MonotoneOn epsStar (Set.Iic 1) := by
  intro α₁ _ α₂ hα₂ h₁₂
  rw [epsStar_def, epsStar_def]
  exact csInf_le_csInf (epsStar_set_bddBelow α₁) (epsStar_set_nonempty hα₂)
    fun _ ⟨n, hn, G, hbar, hx⟩ ↦ ⟨n, hn, G, h₁₂.trans hbar, hx⟩

/-- `epsStarStar` is monotone on `(-∞, 1]`. -/
theorem monotoneOn_epsStarStar : MonotoneOn epsStarStar (Set.Iic 1) := by
  intro α₁ _ α₂ hα₂ h₁₂
  rw [epsStarStar_def, epsStarStar_def]
  exact csInf_le_csInf (epsStarStar_set_bddBelow α₁) (epsStarStar_set_nonempty hα₂)
    fun _ ⟨n, hn, G, hbar, hx⟩ ↦ ⟨n, hn, G, h₁₂.trans hbar, hx⟩

/-- Unbundled monotonicity of `epsStar` for `α₁ ≤ α₂ ≤ 1`. -/
theorem epsStar_mono {α₁ α₂ : ℝ} (h₁₂ : α₁ ≤ α₂) (h₂ : α₂ ≤ 1) :
    epsStar α₁ ≤ epsStar α₂ :=
  monotoneOn_epsStar (h₁₂.trans h₂) h₂ h₁₂

/-- Unbundled monotonicity of `epsStarStar` for `α₁ ≤ α₂ ≤ 1`. -/
theorem epsStarStar_mono {α₁ α₂ : ℝ} (h₁₂ : α₁ ≤ α₂) (h₂ : α₂ ≤ 1) :
    epsStarStar α₁ ≤ epsStarStar α₂ :=
  monotoneOn_epsStarStar (h₁₂.trans h₂) h₂ h₁₂

/-- `epsStar α ≤ epsStarStar α` for all `α`. -/
theorem epsStar_le_epsStarStar (α : ℝ) : epsStar α ≤ epsStarStar α := by
  by_cases hα : α ≤ 1
  · rw [epsStar_def, epsStarStar_def]
    refine le_csInf (epsStarStar_set_nonempty hα) ?_
    rintro x ⟨n, hn, G, hbar, rfl⟩
    have hmem : barAlpha G - alphaStar G ∈
        {y : ℝ | ∃ (m : ℕ) (_ : NeZero m) (H : SimpleGraph (Fin m)),
          α ≤ barAlpha H ∧ y = barAlpha H - alphaStar H} := ⟨n, hn, G, hbar, rfl⟩
    exact (csInf_le (epsStar_set_bddBelow α) hmem).trans
      (sub_le_sub_left (alphaStarStar_le_alphaStar G) (barAlpha G))
  · have h1 : ¬ (∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)), α ≤ barAlpha G) := by
      rintro ⟨n, _, G, hbar⟩
      exact hα (hbar.trans (barAlpha_le_one G))
    have he₁ : {x : ℝ | ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)),
        α ≤ barAlpha G ∧ x = barAlpha G - alphaStar G} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨n, hn, G, hbar, _⟩; exact h1 ⟨n, hn, G, hbar⟩
    have he₂ : {x : ℝ | ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)),
        α ≤ barAlpha G ∧ x = barAlpha G - alphaStarStar G} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨n, hn, G, hbar, _⟩; exact h1 ⟨n, hn, G, hbar⟩
    rw [epsStar_def, epsStarStar_def, he₁, he₂]

/-- Universal transfer of `epsStar α` to any finite nonempty graph `G` with
`α ≤ barAlpha G`. -/
theorem epsStar_le_barAlpha_sub_alphaStar {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {α : ℝ} (hα : α ≤ barAlpha G) :
    epsStar α ≤ barAlpha G - alphaStar G := by
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap eV
  let iso : G' ≃g G := SimpleGraph.Iso.comap eV G
  have hne : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  have hbar : barAlpha G' = barAlpha G := barAlpha_eq_of_iso iso
  have hstar : alphaStar G' = alphaStar G := alphaStar_eq_of_iso iso
  rw [← hbar, ← hstar, epsStar_def]
  exact csInf_le (epsStar_set_bddBelow α) ⟨Fintype.card V, hne, G', hbar ▸ hα, rfl⟩

/-- Universal transfer of `epsStarStar α` to any finite nonempty graph `G` with
`α ≤ barAlpha G`. -/
theorem epsStarStar_le_barAlpha_sub_alphaStarStar {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {α : ℝ} (hα : α ≤ barAlpha G) :
    epsStarStar α ≤ barAlpha G - alphaStarStar G := by
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap eV
  let iso : G' ≃g G := SimpleGraph.Iso.comap eV G
  have hne : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  have hbar : barAlpha G' = barAlpha G := barAlpha_eq_of_iso iso
  have hstar : alphaStarStar G' = alphaStarStar G := alphaStarStar_eq_of_iso iso
  rw [← hbar, ← hstar, epsStarStar_def]
  exact csInf_le (epsStarStar_set_bddBelow α) ⟨Fintype.card V, hne, G', hbar ▸ hα, rfl⟩

/-- Upper bound `epsStarStar α ≤ 1 / 8` for `α ≤ 1 / 2`, witnessed by
`⊤ : SimpleGraph (Fin 2)`. -/
theorem epsStarStar_le_one_eighth {α : ℝ} (hα : α ≤ 1 / 2) : epsStarStar α ≤ 1 / 8 := by
  have hbar : barAlpha (⊤ : SimpleGraph (Fin 2)) = 1 / 2 := by simp
  have hle := epsStarStar_le_barAlpha_sub_alphaStarStar (⊤ : SimpleGraph (Fin 2)) (hbar ▸ hα)
  rw [hbar, alphaStarStar_top_fin_two] at hle
  linarith

/-- Upper bound `epsStar α ≤ 1 / 8` for `α ≤ 1 / 2`, witnessed by
`⊤ : SimpleGraph (Fin 2)`. -/
theorem epsStar_le_one_eighth {α : ℝ} (hα : α ≤ 1 / 2) : epsStar α ≤ 1 / 8 := by
  have hbar : barAlpha (⊤ : SimpleGraph (Fin 2)) = 1 / 2 := by simp
  have hle := epsStar_le_barAlpha_sub_alphaStar (⊤ : SimpleGraph (Fin 2)) (hbar ▸ hα)
  rw [hbar, alphaStar_top_fin_two] at hle
  linarith

/-- Conjecture `\ref{randomindset}` (`main.tex:409–411`): `ε*(α) > 0` for all
`α ∈ (0, 1/2)`. -/
def RandomIndSetConjecture : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 → 0 < epsStar α

/-- Definitional expansion of `RandomIndSetConjecture`. -/
theorem randomIndSetConjecture_def :
    RandomIndSetConjecture = (∀ α : ℝ, 0 < α → α < 1 / 2 → 0 < epsStar α) := by rfl

/-- Characterization of `RandomIndSetConjecture`. -/
theorem randomIndSetConjecture_iff :
    RandomIndSetConjecture ↔ ∀ α : ℝ, 0 < α → α < 1 / 2 → 0 < epsStar α := by exact Iff.rfl

/-- Conjecture `\ref{alphastar}` (`main.tex:431–432`): `ε**(α) > 0` for all `α ∈ (0, 1/2)`. -/
def AlphaStarConjecture : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 → 0 < epsStarStar α

/-- Definitional expansion of `AlphaStarConjecture`. -/
theorem alphaStarConjecture_def :
    AlphaStarConjecture = (∀ α : ℝ, 0 < α → α < 1 / 2 → 0 < epsStarStar α) := by rfl

/-- Characterization of `AlphaStarConjecture`. -/
theorem alphaStarConjecture_iff :
    AlphaStarConjecture ↔ ∀ α : ℝ, 0 < α → α < 1 / 2 → 0 < epsStarStar α := by exact Iff.rfl

/-- `RandomIndSetConjecture` implies `AlphaStarConjecture`. -/
theorem randomIndSetConjecture_imp_alphaStarConjecture :
    RandomIndSetConjecture → AlphaStarConjecture := fun h α h0 hhalf ↦
  lt_of_lt_of_le (h α h0 hhalf) (epsStar_le_epsStarStar α)

universe u in
/-- Equivalence of `AlphaStarConjecture` with the explicit monotone-function formulation
in `main.tex:434–438` (`barAlpha G = α → alphaStarStar G ≤ α - f α`). -/
theorem exists_monotone_fn_iff_alphaStarConjecture :
    (∃ f : ℝ → ℝ, MonotoneOn f (Set.Ioo 0 (1 / 2)) ∧
      (∀ α ∈ Set.Ioo 0 (1 / 2), 0 < f α ∧ f α < 1 / 2) ∧
      ∀ (α : ℝ), α ∈ Set.Ioo 0 (1 / 2) →
        ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V),
          barAlpha G = α → alphaStarStar G ≤ α - f α) ↔
      AlphaStarConjecture := by
  constructor
  · rintro ⟨f, hf_mono, hf_range, hf_bound⟩ α h0 hhalf
    have hα_mem : α ∈ Set.Ioo 0 (1 / 2) := ⟨h0, hhalf⟩
    have hq_mem : (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / 2) := ⟨by norm_num, by norm_num⟩
    let c : ℝ := min (f α) (min (1 / 8) (2 * f (1 / 4)))
    have hc_pos : 0 < c :=
      lt_min (hf_range α hα_mem).1
        (lt_min (by norm_num) (by linarith [(hf_range (1 / 4) hq_mem).1]))
    have hα_le1 : α ≤ 1 := by linarith
    refine lt_of_lt_of_le hc_pos ?_
    rw [epsStarStar_def]
    refine le_csInf (epsStarStar_set_nonempty hα_le1) ?_
    rintro x ⟨n, hn, G, hbar, rfl⟩
    have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn.ne
    by_cases hlt : barAlpha G < 1 / 2
    · have hβ_mem : barAlpha G ∈ Set.Ioo 0 (1 / 2) := ⟨lt_of_lt_of_le h0 hbar, hlt⟩
      let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap Equiv.ulift
      let isoG : G' ≃g G := SimpleGraph.Iso.comap Equiv.ulift G
      have hsub := hf_bound (barAlpha G) hβ_mem G' (barAlpha_eq_of_iso isoG)
      rw [alphaStarStar_eq_of_iso isoG] at hsub
      have hfm : f α ≤ f (barAlpha G) := hf_mono hα_mem hβ_mem hbar
      have hc1 : c ≤ f α := min_le_left _ _
      linarith
    · rw [not_lt] at hlt
      by_cases h58 : 5 / 8 ≤ barAlpha G
      · have hc2 : c ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
        have hhalf_ub := alphaStarStar_le_half G
        linarith
      · have hlt58 : barAlpha G < 5 / 8 := lt_of_not_ge h58
        have hc3 : c ≤ 2 * f (1 / 4) := (min_le_right _ _).trans (min_le_right _ _)
        have hgap : ∀ k : ℕ, 5 ≤ k →
            2 * f (1 / 4) - 1 / ((k * n : ℕ) : ℝ) ≤ barAlpha G - alphaStarStar G := by
          intro k hk5
          have hk1 : 1 ≤ k := by omega
          let Gk := SimpleGraph.disjointUnion fun _ : Fin k ↦ G
          let Km := (⊤ : SimpleGraph (Fin (k * n)))
          let H := Gk ⊕g Km
          have hkn_pos : 0 < k * n := Nat.mul_pos (by omega) hn_pos
          have : Nonempty (Fin (k * n)) := ⟨⟨0, hkn_pos⟩⟩
          have : Nonempty (Σ _ : Fin k, Fin n) := ⟨⟨⟨0, by omega⟩, ⟨0, hn_pos⟩⟩⟩
          have hcard_Gk : Fintype.card (Σ _ : Fin k, Fin n) = k * n := by
            simp [Fintype.card_sigma, Fintype.card_fin]
          have hcard_Km : Fintype.card (Fin (k * n)) = k * n := Fintype.card_fin _
          have hH_indep : H.indepNum = k * G.indepNum + 1 := by
            rw [SimpleGraph.indepNum_sum_eq_add, SimpleGraph.indepNum_disjointUnion,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              SimpleGraph.indepNum_top_of_nonempty]
          have hH_card : Fintype.card ((Σ _ : Fin k, Fin n) ⊕ Fin (k * n)) = 2 * (k * n) := by
            rw [Fintype.card_sum, hcard_Gk, hcard_Km, two_mul]
          have hH_bar : barAlpha H = barAlpha G / 2 + 1 / (2 * ((k * n : ℕ) : ℝ)) := by
            rw [barAlpha_def, hH_indep, hH_card, barAlpha_def, Fintype.card_fin]
            push_cast
            have hkR : (k : ℝ) ≠ 0 := by positivity
            have hnR : (n : ℝ) ≠ 0 := by positivity
            field_simp [hkR, hnR]
          have hkn5 : (5 : ℝ) ≤ ((k * n : ℕ) : ℝ) := by
            have : 5 ≤ k * n := by nlinarith
            exact_mod_cast this
          have h14_le : 1 / 4 ≤ barAlpha H := by
            rw [hH_bar]
            have : 0 ≤ 1 / (2 * ((k * n : ℕ) : ℝ)) := by positivity
            linarith
          have h_lt_half : barAlpha H < 1 / 2 := by
            rw [hH_bar]
            have hinv : 1 / (2 * ((k * n : ℕ) : ℝ)) ≤ 1 / 10 := by
              rw [one_div_le_one_div (by positivity) (by norm_num)]
              linarith
            linarith
          have hH_mem : barAlpha H ∈ Set.Ioo 0 (1 / 2) := ⟨by linarith, h_lt_half⟩
          let H' : SimpleGraph (ULift.{u} ((Σ _ : Fin k, Fin n) ⊕ Fin (k * n))) :=
            H.comap Equiv.ulift
          let isoH : H' ≃g H := SimpleGraph.Iso.comap Equiv.ulift H
          have hH_bound := hf_bound (barAlpha H) hH_mem H' (barAlpha_eq_of_iso isoH)
          rw [alphaStarStar_eq_of_iso isoH] at hH_bound
          have hsum_star := alphaStarStar_sum Gk Km
          have hGk_star : alphaStarStar Gk = alphaStarStar G :=
            alphaStarStar_disjointUnion_const G hk1
          have hKm_nonneg : 0 ≤ alphaStarStar Km := alphaStarStar_nonneg Km
          have hstar_half : alphaStarStar G / 2 ≤ alphaStarStar H := by
            have h1 : (2 : ℝ) * ((k * n : ℕ) : ℝ) * alphaStarStar H =
                ((k * n : ℕ) : ℝ) * alphaStarStar G +
                  ((k * n : ℕ) : ℝ) * alphaStarStar Km := by
              have h1' : ((k * n + k * n : ℕ) : ℝ) * alphaStarStar H =
                  ((k * n : ℕ) : ℝ) * alphaStarStar G +
                    ((k * n : ℕ) : ℝ) * alphaStarStar Km := by
                simpa [H, hcard_Gk, hcard_Km, hGk_star] using hsum_star
              push_cast at h1' ⊢
              linarith
            have hknR : (0 : ℝ) < ((k * n : ℕ) : ℝ) := by positivity
            nlinarith
          have hf_q : f (1 / 4) ≤ f (barAlpha H) := hf_mono hq_mem hH_mem h14_le
          have h2mul : (2 : ℝ) * (1 / (2 * ((k * n : ℕ) : ℝ))) = 1 / ((k * n : ℕ) : ℝ) := by
            ring
          linarith [hH_bound, hf_q, hstar_half, hH_bar, h2mul]
        have h2f_le : 2 * f (1 / 4) ≤ barAlpha G - alphaStarStar G := by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨k, hk⟩ := exists_nat_gt (max 5 (1 / ε))
          have hk5 : 5 ≤ k := by
            have : (5 : ℝ) < k := lt_of_le_of_lt (le_max_left _ _) hk
            exact Nat.le_of_lt (by exact_mod_cast this)
          have hkε : 1 / ((k * n : ℕ) : ℝ) < ε := by
            have hk_gt : 1 / ε < k := lt_of_le_of_lt (le_max_right _ _) hk
            have hk_le_kn : (k : ℝ) ≤ ((k * n : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_mul_of_pos_right k hn_pos
            have hinv : 1 / ((k * n : ℕ) : ℝ) ≤ 1 / (k : ℝ) :=
              one_div_le_one_div_of_le (by positivity) hk_le_kn
            have hinv2 : 1 / (k : ℝ) < ε := (div_lt_iff₀ (by positivity)).mpr
              (by nlinarith [div_lt_iff₀ hε |>.mp hk_gt])
            exact hinv.trans_lt hinv2
          linarith [hgap k hk5]
        linarith
  · intro h
    refine ⟨epsStarStar, ?_, ?_, ?_⟩
    · exact monotoneOn_epsStarStar.mono fun α hα ↦ Set.mem_Iic.mpr (by linarith [hα.2])
    · intro α hα
      exact ⟨h α hα.1 hα.2, lt_of_le_of_lt (epsStarStar_le_one_eighth hα.2.le) (by norm_num)⟩
    · intro α _ V _ _ G hbar
      have hle := epsStarStar_le_barAlpha_sub_alphaStarStar G hbar.ge
      rw [hbar] at hle
      linarith

universe u in
/-- Equivalence of `AlphaStarConjecture` with the monotone-function lower-bound formulation
using `α ≤ barAlpha G → alphaStarStar G ≤ barAlpha G - f α`. -/
theorem exists_monotone_fn_ge_iff_alphaStarConjecture :
    (∃ f : ℝ → ℝ, MonotoneOn f (Set.Ioo 0 (1 / 2)) ∧
      (∀ α ∈ Set.Ioo 0 (1 / 2), 0 < f α ∧ f α < 1 / 2) ∧
      ∀ (α : ℝ), α ∈ Set.Ioo 0 (1 / 2) →
        ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V),
          α ≤ barAlpha G → alphaStarStar G ≤ barAlpha G - f α) ↔
      AlphaStarConjecture := by
  constructor
  · rintro ⟨f, _, hf_range, hf_bound⟩ α h0 hhalf
    have hα_mem : α ∈ Set.Ioo 0 (1 / 2) := ⟨h0, hhalf⟩
    refine lt_of_lt_of_le (hf_range α hα_mem).1 ?_
    rw [epsStarStar_def]
    refine le_csInf (epsStarStar_set_nonempty (by linarith)) ?_
    rintro x ⟨n, _, G, hbar, rfl⟩
    let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap Equiv.ulift
    let isoG : G' ≃g G := SimpleGraph.Iso.comap Equiv.ulift G
    have hbar' : α ≤ barAlpha G' := (barAlpha_eq_of_iso isoG).symm ▸ hbar
    have hle := hf_bound α hα_mem G' hbar'
    rw [alphaStarStar_eq_of_iso isoG, barAlpha_eq_of_iso isoG] at hle
    linarith
  · intro h
    refine ⟨epsStarStar,
      monotoneOn_epsStarStar.mono fun α hα ↦ Set.mem_Iic.mpr (by linarith [hα.2]), ?_, ?_⟩
    · intro α hα
      exact ⟨h α hα.1 hα.2, lt_of_le_of_lt (epsStarStar_le_one_eighth hα.2.le) (by norm_num)⟩
    · intro α _ V _ _ G hbar
      linarith [epsStarStar_le_barAlpha_sub_alphaStarStar G hbar]

end EpsilonAndConjectures

end Papers.arxiv_2208_06858
