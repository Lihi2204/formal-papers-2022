module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shin Nishio, Nicolò Lo Piparo, Michael
   Hanks, William John Munro, Kae Nemoto, "Resource Reduction in Multiplexed High-Dimensional
   Quantum Reed-Solomon Codes", arXiv:2206.03712 (v1), https://arxiv.org/abs/2206.03712, DOI:
   https://doi.org/10.1103/PhysRevA.107.032620. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.QuantumReedSolomon

/-!
# Section 4: General `GF(2^m)` Punctured QRS CSS Family and Quantum Singleton Erratum

Formalizes Section 4's punctured binary-extension (`d = 2 ^ m`, `N = 2 ^ m - 1`) Quantum
Reed–Solomon CSS family over `GaloisField 2 m`, the Appendix B unit-rate `[[2^m - 1, 1, 2^{m-1}]]`
family, the general CSS Quantum Singleton Bound, and the Section 4 `[[d - 1, d - 2t, 2t + 1]]_d`
parameter erratum together with its sharp `[[d - 1, (d - 1) - 2t, D ≥ t + 1]]_d` repair from
Nishio, Lo Piparo, Hanks, Munro, and Nemoto, *Resource Reduction in Multiplexed High-Dimensional
Quantum Reed-Solomon Codes* (`arXiv:2206.03712v1`, Phys. Rev. A 107, 032620). All proofs use only
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_03712.gf2mUnitsLocus`: non-zero evaluation locus `(GaloisField 2 m)ˣ →
  GaloisField 2 m` (`gf2mUnitsLocus_def`, `gf2mUnitsLocus_apply`, `gf2mUnitsLocus_injective`).
* `Papers.arxiv_2206_03712.card_gf2m_units`: punctured block length `|(GaloisField 2 m)ˣ| =
  2 ^ m - 1`.
* `Papers.arxiv_2206_03712.grsNodalUnit_units_val`,
  `Papers.arxiv_2206_03712.grsNodalUnit_gf2mUnitsLocus`: barycentric nodal weights on `Fˣ` and
  `(GaloisField 2 m)ˣ`.
* `Papers.arxiv_2206_03712.euclideanDual_reedSolomonCode_gf2mUnitsLocus`,
  `Papers.arxiv_2206_03712.euclideanDual_le_reedSolomonCode_gf2mUnitsLocus`: Euclidean dual and
  CSS self-orthogonality for punctured `GF(2^m)` Reed–Solomon codes.
* `Papers.arxiv_2206_03712.gf2m_punctured_qrs_css_parameters`,
  `Papers.arxiv_2206_03712.gf2m_unitRate_qrs_parameters`: full CSS parameters for the general
  punctured and unit-rate `GF(2^m)` QRS families.
* `Papers.arxiv_2206_03712.css_quantum_singleton_bound`,
  `Papers.arxiv_2206_03712.erratum_sec4_gf2m_parameter_typo`,
  `Papers.arxiv_2206_03712.gf2m_repaired_sec4_qrs_parameters`: CSS Quantum Singleton Bound,
  disproof of Section 4's `[[d - 1, d - 2t, 2t + 1]]_d` formula, and sharp `GF(2^m)` repair.

## Source correspondence

* Section 4 (`main.tex`, line 194) and Appendix B (, `main.tex`, line 257).
-/

namespace Papers.arxiv_2206_03712

open Polynomial TauCeti
open scoped BigOperators

public section GF2mPuncturedQRS

/-- Section-local `Fintype` instance on `GaloisField 2 m`. -/
noncomputable local instance instFintypeGF2m (m : ℕ) : Fintype (GaloisField 2 m) :=
  Fintype.ofFinite (GaloisField 2 m)
/-- Section-local `DecidableEq` instance on `GaloisField 2 m`. -/
noncomputable local instance instDecidableEqGF2m (m : ℕ) : DecidableEq (GaloisField 2 m) :=
  Classical.decEq _

/-- Non-zero evaluation locus `(GaloisField 2 m)ˣ → GaloisField 2 m` (`N = 2 ^ m - 1`). -/
def gf2mUnitsLocus (m : ℕ) : (GaloisField 2 m)ˣ → GaloisField 2 m := Units.val
/-- Defining equation for `gf2mUnitsLocus`. -/
theorem gf2mUnitsLocus_def (m : ℕ) :
    gf2mUnitsLocus m = (Units.val : (GaloisField 2 m)ˣ → GaloisField 2 m) := by rfl
/-- Coordinate evaluation of `gf2mUnitsLocus m` on `u : (GaloisField 2 m)ˣ`. -/
@[simp, grind =]
theorem gf2mUnitsLocus_apply (m : ℕ) (u : (GaloisField 2 m)ˣ) :
    gf2mUnitsLocus m u = (u : GaloisField 2 m) := by rfl
/-- Injectivity of the punctured evaluation locus `gf2mUnitsLocus m`. -/
theorem gf2mUnitsLocus_injective (m : ℕ) : Function.Injective (gf2mUnitsLocus m) := by
  exact Units.val_injective

/-- Punctured block length `|(GaloisField 2 m)ˣ| = 2 ^ m - 1` for `1 ≤ m`. -/
theorem card_gf2m_units {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (GaloisField 2 m)ˣ = 2 ^ m - 1 := by
  rw [Fintype.card_units, Fintype.card_eq_nat_card, GaloisField.card 2 m (by omega)]

/-- On `Units.val : Fˣ → F` over any finite field `F`, `(grsNodalUnit _ u : F) = -(u : F)`. -/
theorem grsNodalUnit_units_val {F : Type*} [Field F] [Fintype F] [DecidableEq F] (u : Fˣ) :
    (grsNodalUnit (Units.val_injective : Function.Injective (Units.val : Fˣ → F)) u : F) =
      -(u : F) := by
  rw [coe_grsNodalUnit Units.val_injective u, Finset.prod_inv_distrib]
  have hbij : (∏ v ∈ Finset.univ.erase u, ((u : F) - (v : F))) =
      ∏ w ∈ Finset.univ.erase u, (w : F) :=
    Finset.prod_bij
      (fun v hv ↦ Units.mk0 ((u : F) - (v : F))
        (sub_ne_zero.mpr (Units.val_injective.ne (Finset.ne_of_mem_erase hv).symm)))
      (fun v _ ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ v.ne_zero (sub_eq_self.mp (congrArg Units.val h)), Finset.mem_univ _⟩)
      (fun v₁ _ v₂ _ h ↦ Units.ext <| by
        have hv : (u : F) - (v₁ : F) = (u : F) - (v₂ : F) := congrArg Units.val h
        calc (v₁ : F) = (u : F) - ((u : F) - (v₁ : F)) := by ring
          _ = (u : F) - ((u : F) - (v₂ : F)) := by rw [hv]
          _ = (v₂ : F) := by ring)
      (fun w hw ↦ ⟨Units.mk0 ((u : F) - (w : F))
        (sub_ne_zero.mpr (Units.val_injective.ne (Finset.ne_of_mem_erase hw).symm)),
        Finset.mem_erase.mpr
          ⟨fun h ↦ w.ne_zero (sub_eq_self.mp (congrArg Units.val h)), Finset.mem_univ _⟩,
        Units.ext (by simp)⟩)
      (fun _ _ ↦ by simp)
  have hprod := congrArg (Units.coeHom F) (FiniteField.prod_univ_units_id_eq_neg_one (K := F))
  simp only [map_prod, Units.coeHom_apply, Units.val_neg, Units.val_one] at hprod
  have hmul : (u : F) * ∏ w ∈ Finset.univ.erase u, (w : F) = -1 := by
    rw [Finset.mul_prod_erase Finset.univ (Units.val : Fˣ → F) (Finset.mem_univ u), hprod]
  rw [hbij]; exact inv_eq_of_mul_eq_one_left (by calc
    -(u : F) * ∏ w ∈ Finset.univ.erase u, (w : F)
        = -((u : F) * ∏ w ∈ Finset.univ.erase u, (w : F)) := by ring
      _ = 1 := by rw [hmul]; ring)

/-- In characteristic `2`, the barycentric nodal weight on `(GaloisField 2 m)ˣ` is `id`. -/
theorem grsNodalUnit_gf2mUnitsLocus (m : ℕ) (u : (GaloisField 2 m)ˣ) :
    grsNodalUnit (gf2mUnitsLocus_injective m) u = u :=
  Units.ext <| (grsNodalUnit_units_val u).trans (CharTwo.neg_eq (u : GaloisField 2 m))

/-- Euclidean dual of `reedSolomonCode (gf2mUnitsLocus m) K` (`1 ≤ m`, `K ≤ 2 ^ m - 1`). -/
theorem euclideanDual_reedSolomonCode_gf2mUnitsLocus {m K : ℕ} (hm : 1 ≤ m) (hK : K ≤ 2 ^ m - 1) :
    Submodule.euclideanDual (reedSolomonCode (gf2mUnitsLocus m) K) =
      grsCode (gf2mUnitsLocus m) id (2 ^ m - 1 - K) := by
  have hcard := card_gf2m_units hm
  rw [euclideanDual_reedSolomonCode (gf2mUnitsLocus_injective m) (hcard.symm ▸ hK), hcard,
    show grsNodalUnit (gf2mUnitsLocus_injective m) = id from
      funext (grsNodalUnit_gf2mUnitsLocus m)]

/-- **CSS Self-Orthogonality for Punctured `GF(2^m)` Reed–Solomon Codes** (`2 ^ m ≤ 2 * K`). -/
theorem euclideanDual_le_reedSolomonCode_gf2mUnitsLocus {m K : ℕ} (hm : 1 ≤ m)
    (hK1 : 2 ^ m ≤ 2 * K) (hK2 : K ≤ 2 ^ m - 1) :
    Submodule.euclideanDual (reedSolomonCode (gf2mUnitsLocus m) K) ≤
      reedSolomonCode (gf2mUnitsLocus m) K := by
  rw [euclideanDual_reedSolomonCode_gf2mUnitsLocus hm hK2]
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  intro x hx; obtain ⟨g, hg, hgx⟩ := mem_grsCode.mp hx
  refine mem_reedSolomonCode.mpr ⟨X * g, ?_, fun u ↦ ?_⟩
  · rw [Polynomial.mem_degreeLT] at hg ⊢
    by_cases hg0 : g = 0
    · rw [hg0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe K
    · rw [Polynomial.degree_eq_natDegree hg0, Nat.cast_lt] at hg
      refine (Polynomial.degree_mul_le X g).trans_lt ?_
      rw [Polynomial.degree_X, Polynomial.degree_eq_natDegree hg0, ← Nat.cast_one,
        ← Nat.cast_add, Nat.cast_lt]; omega
  · rw [Polynomial.eval_mul, Polynomial.eval_X, gf2mUnitsLocus_apply]; exact hgx u

/-- **General Punctured `GF(2^m)` CSS Quantum Reed–Solomon Family**: for `1 ≤ m`, `2 ^ m ≤ 2 * K`,
and `K ≤ 2 ^ m - 1`, `C = reedSolomonCode (gf2mUnitsLocus m) K` satisfies `C⊥ ≤ C`, `dim C = K`,
`dim C⊥ = 2 ^ m - 1 - K`, `dim C - dim C⊥ = 2 * K - (2 ^ m - 1)`, and `d_H(C) = 2 ^ m - K`. -/
theorem gf2m_punctured_qrs_css_parameters {m K : ℕ} (hm : 1 ≤ m) (hK1 : 2 ^ m ≤ 2 * K)
    (hK2 : K ≤ 2 ^ m - 1) :
    let C := reedSolomonCode (gf2mUnitsLocus m) K
    Fintype.card (GaloisField 2 m)ˣ = 2 ^ m - 1 ∧ Submodule.euclideanDual C ≤ C ∧
      (Submodule.euclideanDual C).IsSelfOrthogonal ∧ Module.finrank (GaloisField 2 m) C = K ∧
      Module.finrank (GaloisField 2 m) (Submodule.euclideanDual C) = 2 ^ m - 1 - K ∧
      Module.finrank (GaloisField 2 m) C -
        Module.finrank (GaloisField 2 m) (Submodule.euclideanDual C) = 2 * K - (2 ^ m - 1) ∧
      (C : Set ((GaloisField 2 m)ˣ → GaloisField 2 m)).hammingMinDist = 2 ^ m - K := by
  dsimp only
  have hcard := card_gf2m_units hm
  have hcss := euclideanDual_le_reedSolomonCode_gf2mUnitsLocus hm hK1 hK2
  have hso :
      (Submodule.euclideanDual (reedSolomonCode (gf2mUnitsLocus m) K)).IsSelfOrthogonal := by
    rw [Submodule.isSelfOrthogonal_iff_le, Submodule.euclideanDual_euclideanDual]; exact hcss
  have hdimC := finrank_reedSolomonCode (gf2mUnitsLocus_injective m) (hcard.symm ▸ hK2)
  have hsum := Submodule.finrank_add_finrank_euclideanDual (reedSolomonCode (gf2mUnitsLocus m) K)
  rw [hcard] at hsum
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hdist : (reedSolomonCode (gf2mUnitsLocus m) K :
      Set ((GaloisField 2 m)ˣ → GaloisField 2 m)).hammingMinDist = 2 ^ m - K := by
    rw [hammingMinDist_reedSolomonCode (gf2mUnitsLocus_injective m) (by omega)
      (hcard.symm ▸ hK2), hcard]; omega
  exact ⟨hcard, hcss, hso, hdimC, by omega, by omega, hdist⟩

/-- **Appendix B `[[2^m - 1, 1, 2^{m-1}]]_{2^m}` Unit-Rate QRS Family (`main.tex`, line 257)**:
for `2 ≤ m` and `K = 2 ^ (m - 1)` (`N = 2 ^ m - 1`), `C = reedSolomonCode (gf2mUnitsLocus m) K`
satisfies `C⊥ ≤ C`, `dim C = 2 ^ (m - 1)`, `dim C⊥ = 2 ^ (m - 1) - 1`, `dim C - dim C⊥ = 1`,
`d_H(C) = 2 ^ (m - 1) = (N + 1) / 2`, and `d_H(C⊥) = 2 ^ (m - 1) + 1`. -/
theorem gf2m_unitRate_qrs_parameters {m : ℕ} (hm : 2 ≤ m) :
    let C := reedSolomonCode (gf2mUnitsLocus m) (2 ^ (m - 1))
    Fintype.card (GaloisField 2 m)ˣ = 2 ^ m - 1 ∧ ((2 ^ m - 1) + 1) / 2 = 2 ^ (m - 1) ∧
      Submodule.euclideanDual C ≤ C ∧ (Submodule.euclideanDual C).IsSelfOrthogonal ∧
      Module.finrank (GaloisField 2 m) C = 2 ^ (m - 1) ∧
      Module.finrank (GaloisField 2 m) (Submodule.euclideanDual C) = 2 ^ (m - 1) - 1 ∧
      Module.finrank (GaloisField 2 m) C -
        Module.finrank (GaloisField 2 m) (Submodule.euclideanDual C) = 1 ∧
      (C : Set ((GaloisField 2 m)ˣ → GaloisField 2 m)).hammingMinDist = 2 ^ (m - 1) ∧
      (Submodule.euclideanDual C :
        Set ((GaloisField 2 m)ˣ → GaloisField 2 m)).hammingMinDist = 2 ^ (m - 1) + 1 := by
  dsimp only
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hge2 : 2 ≤ 2 ^ (m - 1) :=
    (show 2 = 2 ^ 1 from rfl) ▸ Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨hcard, hcss, hso, hdimC, hdimDual, hrate, hdistC⟩ :=
    gf2m_punctured_qrs_css_parameters (m := m) (K := 2 ^ (m - 1)) (by omega) (by omega) (by omega)
  have hdistDual : (Submodule.euclideanDual (reedSolomonCode (gf2mUnitsLocus m) (2 ^ (m - 1))) :
      Set ((GaloisField 2 m)ˣ → GaloisField 2 m)).hammingMinDist = 2 ^ (m - 1) + 1 := by
    rw [euclideanDual_reedSolomonCode_gf2mUnitsLocus (by omega) (by omega),
      hammingMinDist_grsCode (gf2mUnitsLocus_injective m) id (by omega)
        (by rw [hcard]; omega), hcard]; omega
  exact ⟨hcard, by omega, hcss, hso, hdimC, by omega, by omega, by omega, hdistDual⟩

/-- **CSS Quantum Singleton Bound**: for any strict CSS code pair `C₂ < C₁` in `ι → F` encoding
`k_Q = dim C₁ - dim C₂ ≥ 1` qudits with CSS distance `D = min d_H(C₁) d_H(C₂⊥)`,
`k_Q + 2 * (D - 1) ≤ |ι|`. -/
theorem css_quantum_singleton_bound {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C₁ C₂ : LinearCode F ι} (hcss : C₂ < C₁) :
    (Module.finrank F C₁ - Module.finrank F C₂) +
      2 * (min (C₁ : Set (ι → F)).hammingMinDist
        (C₂.euclideanDual : Set (ι → F)).hammingMinDist - 1) ≤ Fintype.card ι := by
  have hlt : Module.finrank F C₂ < Module.finrank F C₁ := Submodule.finrank_lt_finrank_of_lt hcss
  have hle : Module.finrank F C₁ ≤ Fintype.card ι := by
    simpa [Module.finrank_pi] using Submodule.finrank_le C₁
  have hdual := Submodule.finrank_add_finrank_euclideanDual C₂
  have hC₁ : C₁ ≠ ⊥ := by rintro rfl; rw [finrank_bot] at hlt; omega
  have hC₂' : C₂.euclideanDual ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdual; omega
  have hs₁ := finrank_add_hammingMinDist_le_card_add_one hC₁
  have hs₂ := finrank_add_hammingMinDist_le_card_add_one hC₂'
  omega

/-- **Section 4 `[[d - 1, d - 2t, 2t + 1]]_d` Parameter Erratum (`main.tex`, line 194)**: over
any finite field `F` (`d = |F|`) on a punctured register `|ι| = d - 1` (`2 * t < d`), no CSS pair
`C₂ ≤ C₁` in `LinearCode F ι` achieves logical dimension `d - 2 * t` and CSS distance
`≥ 2 * t + 1` (`(d - 2 * t) + 2 * (2 * t) = d + 2 * t > d - 1`). -/
theorem erratum_sec4_gf2m_parameter_typo {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {t : ℕ} (hlen : Fintype.card ι = Fintype.card F - 1)
    (ht : 2 * t < Fintype.card F) :
    ¬ ∃ C₁ C₂ : LinearCode F ι, C₂ ≤ C₁ ∧
      Module.finrank F C₁ - Module.finrank F C₂ = Fintype.card F - 2 * t ∧
      2 * t + 1 ≤ min (C₁ : Set (ι → F)).hammingMinDist
        (C₂.euclideanDual : Set (ι → F)).hammingMinDist := by
  rintro ⟨C₁, C₂, hle, hdim, hdist⟩
  have hne : C₂ ≠ C₁ := fun h ↦ by subst h; omega
  have hqsb := css_quantum_singleton_bound (lt_of_le_of_ne hle hne); omega

/-- **Sharp `GF(2^m)` Repair for Section 4 (`main.tex`, line 194 & line 257)**: for `1 ≤ m` and
`2 * t < 2 ^ m`, no CSS pair on `(GaloisField 2 m)ˣ` achieves
`[[2^m - 1, 2^m - 2t, 2t + 1]]_{2^m}`, whereas `C = reedSolomonCode (gf2mUnitsLocus m)
(2 ^ m - 1 - t)` achieves `C⊥ ≤ C`, `dim C - dim C⊥ = (2 ^ m - 1) - 2 * t`, and `d_H(C) = t + 1`. -/
theorem gf2m_repaired_sec4_qrs_parameters {m t : ℕ} (hm : 1 ≤ m) (ht : 2 * t < 2 ^ m) :
    let C := reedSolomonCode (gf2mUnitsLocus m) (2 ^ m - 1 - t)
    (¬ ∃ C₁ C₂ : LinearCode (GaloisField 2 m) (GaloisField 2 m)ˣ, C₂ ≤ C₁ ∧
      Module.finrank (GaloisField 2 m) C₁ - Module.finrank (GaloisField 2 m) C₂ = 2 ^ m - 2 * t ∧
      2 * t + 1 ≤ min (C₁ : Set ((GaloisField 2 m)ˣ → GaloisField 2 m)).hammingMinDist
        (C₂.euclideanDual : Set ((GaloisField 2 m)ˣ → GaloisField 2 m)).hammingMinDist) ∧
      Submodule.euclideanDual C ≤ C ∧
      Module.finrank (GaloisField 2 m) C -
        Module.finrank (GaloisField 2 m) (Submodule.euclideanDual C) = (2 ^ m - 1) - 2 * t ∧
      (C : Set ((GaloisField 2 m)ˣ → GaloisField 2 m)).hammingMinDist = t + 1 := by
  dsimp only
  have hcardF : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 m (by omega)]
  have hno := erratum_sec4_gf2m_parameter_typo (F := GaloisField 2 m) (ι := (GaloisField 2 m)ˣ)
    (Fintype.card_units (GaloisField 2 m)) (hcardF ▸ ht)
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  obtain ⟨_, hcss, _, _, _, hrate, hdist⟩ :=
    gf2m_punctured_qrs_css_parameters hm (K := 2 ^ m - 1 - t) (by omega) (by omega)
  exact ⟨hcardF ▸ hno, hcss, by omega, by omega⟩

end GF2mPuncturedQRS

end Papers.arxiv_2206_03712
