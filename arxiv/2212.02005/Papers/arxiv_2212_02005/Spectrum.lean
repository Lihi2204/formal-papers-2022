module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Lyle Muller, Tung T. Nguyen,
   Nguyễn Duy Tân, "On the Paley graph of a quadratic character", arXiv:2212.02005,
   https://arxiv.org/abs/2212.02005. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import PaperLib.NumberTheory.LegendreSymbol.GaussSum
public import Papers.arxiv_2212_02005.PaleyGraph

import PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Explicit Spectrum, Connectedness, and Bipartiteness of Generalized Paley Graphs

Formalization of Section 3 of Ján Mináč, Lyle Muller, Tung T. Nguyen, and Nguyễn Duy Tân,
"On the Paley graph of a quadratic character" (`arXiv:2212.02005v2`,
`paley_graph_v2.tex`, lines 348–450).

## Mathematical scope

1. **Circulant characteristic polynomial & primitive root-of-unity sums**:
   splitting of `(Matrix.rowCirculant a).charpoly` over `ℂ` into linear factors indexed by
   `j : Fin n`, evaluation of the sum of primitive `d`-th roots of unity as `μ(d)` (Definition 3.1,
   Lemma 3.2), and Hölder's evaluation `(φ(D) / φ(d)) * μ(d)` for `exp(2π i b / D)`.
2. **Gauss sums at `D`-th roots of unity (Definition 3.3, Lemma 3.4)**:
   for any fundamental discriminant `Δ ≠ 1` (`D = |Δ|`), exact evaluation
   `∑_{a=1}^{D-1} χ_Δ(a) ω^a = χ_Δ(b) * Δ^{1/2}` for `ω = exp(2π i b / D)` and every `b : ℤ`
   (yielding Lemma 3.4 (2) when `IsCoprime b D`), vanishing when `ω` is a non-primitive `D`-th
   root of unity (Lemma 3.4 (1)), and explicit real-radical forms `√D` (`Δ > 0`), `i √D` (`Δ < 0`).
3. **Full spectrum multiset of `P_Δ` (Theorem 3.5, `\label{thm:spectrum_Paleygraph}`)**:
   explicit multiset description of the complex adjacency eigenvalues of `paleyDigraph Δ hΔ` for
   every fundamental discriminant `Δ ≠ 1`, and of the real adjacency spectrum
   `(paleyGraph Δ hΔ hΔ1).spectrumMultiset` for `1 < Δ`.
4. **Connectedness & bipartiteness (Corollary 3.6)**:
   proof that `paleyGraph Δ hΔ hΔ1` is connected for every fundamental discriminant `1 < Δ`, and
   characterization `(paleyGraph Δ hΔ hΔ1).IsBipartite ↔ Even Δ` (and `Colorable 2 ↔ Even Δ`).

## Main declarations

- `Papers.arxiv_2212_02005.charpoly_rowCirculant_complex`,
  `Papers.arxiv_2212_02005.roots_charpoly_rowCirculant_complex`
- `Papers.arxiv_2212_02005.sum_pow_units_isPrimitiveRoot`,
  `Papers.arxiv_2212_02005.sum_pow_Icc_coprime_isPrimitiveRoot`,
  `Papers.arxiv_2212_02005.sum_pow_units_exp_div`
- `Papers.arxiv_2212_02005.sum_kroneckerSym_pow_exp_div`,
  `Papers.arxiv_2212_02005.sum_kroneckerSym_pow_of_not_isPrimitiveRoot`
- `Papers.arxiv_2212_02005.paleyCirculantEval`,
  `Papers.arxiv_2212_02005.paleyCirculantEval_of_not_isCoprime`,
  `Papers.arxiv_2212_02005.paleyCirculantEval_of_isCoprime`,
  `Papers.arxiv_2212_02005.paleySpectrumMultisetℂ`,
  `Papers.arxiv_2212_02005.paleySpectrumMultisetℝ`,
  `Papers.arxiv_2212_02005.roots_charpoly_adjMatrix_paleyDigraph_complex`,
  `Papers.arxiv_2212_02005.spectrumMultiset_paleyGraph`,
  `Papers.arxiv_2212_02005.mem_spectrumMultiset_paleyGraph_iff`
- `Papers.arxiv_2212_02005.paleyGraph_connected`,
  `Papers.arxiv_2212_02005.paleyGraph_isBipartite_iff_even`,
  `Papers.arxiv_2212_02005.paleyGraph_colorable_two_iff_even`

## Source correspondence

- `paley_graph_v2.tex` (Section 3, lines 348–450):
  - Circulant diagonalization (lines 349–351): `charpoly_rowCirculant_complex`,
    `roots_charpoly_rowCirculant_complex`.
  - Definition 3.1 (lines 352–359) & Lemma 3.2 (lines 367–372): `sum_pow_units_isPrimitiveRoot`,
    `sum_pow_Icc_coprime_isPrimitiveRoot`.
  - Definition 3.3 (lines 374–377) & Lemma 3.4 (lines 388–398): `sum_kroneckerSym_pow_exp_div`,
    `sum_kroneckerSym_pow_of_not_isPrimitiveRoot`.
  - Theorem 3.5 (lines 421–431):
    `roots_charpoly_adjMatrix_paleyDigraph_complex`, `spectrumMultiset_paleyGraph`,
    `mem_spectrumMultiset_paleyGraph_iff`.
  - Corollary 3.6 (lines 435–449): `paleyGraph_isBipartite_iff_even`,
    `paleyGraph_colorable_two_iff_even`.
-/

@[expose] public section

namespace Papers.arxiv_2212_02005

open Finset SimpleGraph TauCeti TauCeti.Multiquadratic
open scoped ArithmeticFunction.Moebius BigOperators Matrix Polynomial

private lemma moebius_bounds (n : ℕ) : -1 ≤ μ n ∧ μ n ≤ 1 := by
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors n) with h | h <;> simp [h]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    norm_num

private lemma sum_zmod_val_eq_sum_range (D : ℕ) [NeZero D] (f : ℕ → ℂ) :
    ∑ x : ZMod D, f x.val = ∑ a ∈ Finset.range D, f a := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_bij (s := Finset.univ) (t := Finset.univ)
    (fun (x : ZMod D) _ ↦ (⟨x.val, x.val_lt⟩ : Fin D))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ ZMod.val_injective D (congrArg Fin.val h))
    (fun j _ ↦ ⟨(j.val : ZMod D), Finset.mem_univ _, Fin.ext (ZMod.val_natCast_of_lt j.isLt)⟩)
    (fun _ _ ↦ rfl)

private lemma multiset_map_sum {α β : Type*} {ι : Type*} (s : Finset ι) (m : ι → Multiset α)
    (f : α → β) :
    (∑ i ∈ s, m i).map f = ∑ i ∈ s, (m i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.map_add, ih]

private lemma multiset_count_sum {α : Type*} [DecidableEq α] {ι : Type*} (s : Finset ι)
    (m : ι → Multiset α) (x : α) :
    Multiset.count x (∑ i ∈ s, m i) = ∑ i ∈ s, Multiset.count x (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.count_add, ih]

section CirculantSpectrumComplex

/-- Over `ℂ`, the characteristic polynomial of a row-circulant matrix `Matrix.rowCirculant a`
splits into linear factors indexed by `j : Fin n` via any primitive `n`-th root of unity `ζ`. -/
theorem charpoly_rowCirculant_complex {n : ℕ} [NeZero n] (a : Fin n → ℂ) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (Matrix.rowCirculant a).charpoly =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C ((Matrix.circulantPoly a).eval (ζ ^ (j : ℕ)))) := by
  let b : Fin n → ℂ[X] := fun j ↦
    if j = 0 then Polynomial.X - Polynomial.C (a 0) else -Polynomial.C (a j)
  have hmat : Matrix.charmatrix (Matrix.rowCirculant a) = Matrix.rowCirculant b := by
    ext i j
    simp only [Matrix.charmatrix_apply, Matrix.rowCirculant_apply, b]
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
      simp [hij, hji]
  have hζC : IsPrimitiveRoot (Polynomial.C ζ : ℂ[X]) n :=
    hζ.map_of_injective Polynomial.C_injective
  have heval : ∀ j : Fin n,
      (Matrix.circulantPoly b).eval ((Polynomial.C ζ : ℂ[X]) ^ (j : ℕ)) =
        Polynomial.X - Polynomial.C ((Matrix.circulantPoly a).eval (ζ ^ (j : ℕ))) := by
    intro j
    rw [Matrix.eval_circulantPoly, Matrix.eval_circulantPoly]
    have hsplit_b :
        ∑ k : Fin n, b k * ((Polynomial.C ζ : ℂ[X]) ^ (j : ℕ)) ^ (k : ℕ) =
          Polynomial.X -
            ∑ k : Fin n, Polynomial.C (a k) * ((Polynomial.C ζ : ℂ[X]) ^ (j : ℕ)) ^ (k : ℕ) := by
      have h0 : (0 : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ 0
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
      have hterm0 : b 0 * ((Polynomial.C ζ : ℂ[X]) ^ (j : ℕ)) ^ ((0 : Fin n) : ℕ) =
          Polynomial.X - Polynomial.C (a 0) := by
        simp [b]
      have hterm0_a : Polynomial.C (a 0) * ((Polynomial.C ζ : ℂ[X]) ^ (j : ℕ)) ^ ((0 : Fin n) : ℕ) =
          Polynomial.C (a 0) := by
        simp
      have hrest :
          ∑ k ∈ Finset.univ.erase (0 : Fin n),
              b k * ((Polynomial.C ζ : ℂ[X]) ^ (j : ℕ)) ^ (k : ℕ) =
            -∑ k ∈ Finset.univ.erase (0 : Fin n),
              Polynomial.C (a k) * ((Polynomial.C ζ : ℂ[X]) ^ (j : ℕ)) ^ (k : ℕ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        simp [b, hk0]
      rw [hterm0, hterm0_a, hrest]
      ring
    rw [hsplit_b]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [map_mul, map_pow]
  rw [Matrix.charpoly, hmat, Matrix.det_rowCirculant_eq_prod_eval hζC b]
  exact Finset.prod_congr rfl fun j _ ↦ heval j

/-- Over `ℂ`, the multiset of roots of `(Matrix.rowCirculant a).charpoly` is the image of
`Finset.univ : Finset (Fin n)` under `j ↦ (Matrix.circulantPoly a).eval (ζ ^ j)`. -/
theorem roots_charpoly_rowCirculant_complex {n : ℕ} [NeZero n] (a : Fin n → ℂ) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (Matrix.rowCirculant a).charpoly.roots =
      Finset.univ.val.map fun j : Fin n ↦ (Matrix.circulantPoly a).eval (ζ ^ (j : ℕ)) := by
  rw [charpoly_rowCirculant_complex a hζ, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _

end CirculantSpectrumComplex

section RootOfUnitySums

/-- **Lemma 3.2 (unit form)**: for any positive integer `d` and any primitive `d`-th root of unity
`ω : ℂ`, the sum of `ω ^ u.val` over `u ∈ (ZMod d)ˣ` equals `μ(d)`. -/
theorem sum_pow_units_isPrimitiveRoot {d : ℕ} [NeZero d] {ω : ℂ} (hω : IsPrimitiveRoot ω d) :
    ∑ u : (ZMod d)ˣ, ω ^ (u.val.val) = (μ d : ℂ) := by
  have hd_pos : 0 < d := NeZero.pos d
  have hζ := Complex.isPrimitiveRoot_exp d (NeZero.ne d)
  obtain ⟨k, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hω.pow_eq_one
  have hcop : Nat.Coprime k d := (hζ.pow_iff_coprime hd_pos k).mp hω
  let u₀ : (ZMod d)ˣ := ZMod.unitOfCoprime k hcop
  have hu₀_val : (u₀ : ZMod d) = (k : ZMod d) := ZMod.coe_unitOfCoprime k hcop
  have hterm : ∀ u : (ZMod d)ˣ,
      (Complex.exp (2 * Real.pi * Complex.I / d) ^ k) ^ (u.val.val) =
        ZMod.stdAddChar ((u₀ * u : (ZMod d)ˣ) : ZMod d) := by
    intro u
    have hcoe : (((u₀ * u : (ZMod d)ˣ) : ZMod d)) = (((k * u.val.val : ℕ) : ℤ) : ZMod d) := by
      simp [Units.val_mul, hu₀_val]
    rw [hcoe, ZMod.stdAddChar_coe, ← pow_mul, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hterm]
  change (∑ u : (ZMod d)ˣ, ZMod.stdAddChar ((Equiv.mulLeft u₀ u : (ZMod d)ˣ) : ZMod d)) =
    (μ d : ℂ)
  rw [Equiv.sum_comp (Equiv.mulLeft u₀) (fun v : (ZMod d)ˣ ↦ ZMod.stdAddChar (v : ZMod d))]
  have h1mul :
      (∑ i : (ZMod d)ˣ, ZMod.stdAddChar (i : ZMod d)) =
        ∑ i : (ZMod d)ˣ, ZMod.stdAddChar (((1 : ℤ) : ZMod d) * (i : ZMod d)) :=
    Finset.sum_congr rfl fun i _ ↦ by simp
  rw [h1mul, ← ZMod.ramanujanSum_eq_sum_units, Int.cast_one, ZMod.ramanujanSum_one]

/-- **Lemma 3.2 (`Icc 1 d` form)**: for any positive integer `d` and any primitive `d`-th root of
unity `ω : ℂ`, `∑_{1 ≤ i ≤ d, gcd(i, d) = 1} ω ^ i = μ(d)`. -/
theorem sum_pow_Icc_coprime_isPrimitiveRoot {d : ℕ} [NeZero d] {ω : ℂ} (hω : IsPrimitiveRoot ω d) :
    ∑ i ∈ (Finset.Icc 1 d).filter (Nat.Coprime · d), ω ^ i = (μ d : ℂ) := by
  have hd_pos : 0 < d := NeZero.pos d
  rw [← sum_pow_units_isPrimitiveRoot hω]
  refine Finset.sum_bij (fun i hi ↦ ZMod.unitOfCoprime i (Finset.mem_filter.mp hi).2)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hi₁).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hi₂).1
      have hval : (i₁ : ZMod d) = (i₂ : ZMod d) := by
        simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val h
      rcases eq_or_lt_of_le h1.2 with hi1_eq | hlt1 <;>
        rcases eq_or_lt_of_le h2.2 with hi2_eq | hlt2
      · exact hi1_eq.trans hi2_eq.symm
      · rw [hi1_eq, ZMod.natCast_self] at hval
        have hv := congrArg ZMod.val hval
        rw [ZMod.val_zero, ZMod.val_natCast_of_lt hlt2] at hv
        omega
      · rw [hi2_eq, ZMod.natCast_self] at hval
        have hv := congrArg ZMod.val hval
        rw [ZMod.val_zero, ZMod.val_natCast_of_lt hlt1] at hv
        omega
      · have hv := congrArg ZMod.val hval
        rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv)
    (fun u _ ↦ by
      rcases eq_or_ne u.val.val 0 with hz | hnz
      · refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, le_rfl⟩, ?_⟩, ?_⟩
        · have hu1 := ZMod.val_coe_unit_coprime u
          rw [hz] at hu1
          simpa [Nat.Coprime] using hu1
        · apply Units.ext
          rw [ZMod.coe_unitOfCoprime, ZMod.natCast_self]
          exact ZMod.val_injective d (by simpa [ZMod.val_zero] using hz.symm)
      · refine ⟨u.val.val, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hnz, u.val.val_lt.le⟩,
              ZMod.val_coe_unit_coprime u⟩, ?_⟩
        · apply Units.ext; simp [ZMod.coe_unitOfCoprime])
    (fun i hi ↦ by
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
      have hcoe : ((ZMod.unitOfCoprime i (Finset.mem_filter.mp hi).2 : (ZMod d)ˣ) : ZMod d) =
          (i : ZMod d) := ZMod.coe_unitOfCoprime i _
      rw [hcoe]
      rcases eq_or_lt_of_le h1.2 with hi_eq | hlt
      · rw [hi_eq, ZMod.natCast_self, ZMod.val_zero, pow_zero, hω.pow_eq_one]
      · rw [ZMod.val_natCast_of_lt hlt])

/-- Evaluation of the coprime root-of-unity sum at `exp(2π i b / D)`: for `d = D / gcd(b, D)`,
`∑_{u ∈ (ZMod D)ˣ} exp(2π i b u / D) = μ(d) * (φ(D) / φ(d))`. -/
theorem sum_pow_units_exp_div (D : ℕ) [NeZero D] (b : ℤ) :
    let d := D / Int.gcd b D
    ∑ u : (ZMod D)ˣ,
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (u.val.val : ℂ) / (D : ℂ)) =
      (μ d : ℂ) * ((D.totient : ℂ) / (d.totient : ℂ)) := by
  intro d
  have hterm : ∀ u : (ZMod D)ˣ,
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (u.val.val : ℂ) / (D : ℂ)) =
        ZMod.stdAddChar ((b : ZMod D) * (u : ZMod D)) := by
    intro u
    have hcoe : ((b : ZMod D) * (u : ZMod D)) = ((b * (u.val.val : ℤ) : ℤ) : ZMod D) := by
      simp
    rw [hcoe, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [← ZMod.ramanujanSum_eq_sum_units, ZMod.ramanujanSum_intCast_eq_holder]
  have hd_dvd : d ∣ D := Nat.div_dvd_of_dvd
    (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right b D))
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (NeZero.pos D)
  have hphi_dvd : d.totient ∣ D.totient := Nat.totient_dvd_of_dvd hd_dvd
  have hphi_ne : (d.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd_pos).ne'
  rw [Nat.cast_div hphi_dvd hphi_ne]

end RootOfUnitySums

section GaussSumAtRootsOfUnity

/-- General shifted character sum of `kroneckerSym Δ` against `exp(2π i b a / D)` over
`a ∈ Finset.range D`, valid for every fundamental discriminant `Δ` and every integer `b`. -/
theorem sum_range_kroneckerSym_mul_exp {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (b : ℤ) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    ∑ a ∈ Finset.range Δ.natAbs,
        (kroneckerSym Δ a : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (a : ℂ) / (Δ.natAbs : ℂ)) =
      (kroneckerSym Δ b : ℂ) * (Δ : ℂ) ^ (1 / 2 : ℂ) := by
  intro _
  set D := Δ.natAbs
  have hG := TauCeti.sum_kroneckerSym_mul_stdAddChar_mul_of_isFundamentalDiscr hΔ b
  rw [← sum_zmod_val_eq_sum_range D, ← hG]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  have hcoe : ((b : ZMod D) * x) = ((b * (x.val : ℤ) : ℤ) : ZMod D) := by
    simp
  rw [hcoe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- **Definition 3.3 / Lemma 3.4 (2)**: for any fundamental discriminant `Δ ≠ 1` (`D = |Δ|`) and
any integer `b`, with `ω = exp(2π i b / D)`, `∑_{a=1}^{D-1} χ_Δ(a) ω^a = χ_Δ(b) * Δ^{1/2}`
(yielding Lemma 3.4 (2) in particular when `IsCoprime b D`). -/
theorem sum_kroneckerSym_pow_exp_div {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (h1 : Δ ≠ 1) (b : ℤ) :
    let ω := Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (Δ.natAbs : ℂ))
    ∑ a ∈ Finset.Icc 1 (Δ.natAbs - 1), (kroneckerSym Δ a : ℂ) * ω ^ a =
      (kroneckerSym Δ b : ℂ) * (Δ : ℂ) ^ (1 / 2 : ℂ) := by
  intro ω
  have : NeZero Δ.natAbs := hΔ.neZero_natAbs
  set D := Δ.natAbs
  have hD_pos : 0 < D := NeZero.pos D
  have hm1 : Δ ≠ -1 := by have := hΔ.emod_four_eq_zero_or_one; omega
  have hrange := sum_range_kroneckerSym_mul_exp hΔ b
  have hk0 : kroneckerSym Δ 0 = 0 := by
    rw [kroneckerSym_zero_right]; split_ifs with h1' <;> omega
  rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico hD_pos, zero_add,
    Finset.sum_insert (by simp), Nat.cast_zero, hk0, Int.cast_zero, zero_mul, zero_add,
    show Finset.Ico 1 D = Finset.Icc 1 (D - 1) by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega] at hrange
  rw [← hrange]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1; dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; ring

/-- **Lemma 3.4 (1)**: if `ω : ℂ` is a non-primitive `D`-th root of unity (`ω ^ D = 1` and
`¬ IsPrimitiveRoot ω D`) for a fundamental discriminant `Δ ≠ 1` (`D = |Δ|`), then
`∑_{a=1}^{D-1} χ_Δ(a) ω^a = 0`. -/
theorem sum_kroneckerSym_pow_of_not_isPrimitiveRoot {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (h1 : Δ ≠ 1) {ω : ℂ} (hω : ω ^ Δ.natAbs = 1) (hnot : ¬ IsPrimitiveRoot ω Δ.natAbs) :
    ∑ a ∈ Finset.Icc 1 (Δ.natAbs - 1), (kroneckerSym Δ a : ℂ) * ω ^ a = 0 := by
  have : NeZero Δ.natAbs := hΔ.neZero_natAbs
  set D := Δ.natAbs
  have hD_pos : 0 < D := NeZero.pos D
  have hζ := Complex.isPrimitiveRoot_exp D (NeZero.ne D)
  obtain ⟨k, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hω
  have hnot_cop : ¬ Nat.Coprime k D := fun hcop ↦
    hnot ((hζ.pow_iff_coprime hD_pos k).mpr hcop)
  have hkr_zero : kroneckerSym Δ k = 0 := by
    rw [kroneckerSym_eq_zero_iff]
    intro hg
    exact hnot_cop (Nat.coprime_iff_gcd_eq_one.mpr (Nat.gcd_comm k D ▸ hg))
  have hω_eq : Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ k =
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) : ℂ) / (D : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hω_eq, sum_kroneckerSym_pow_exp_div hΔ h1 k, hkr_zero, Int.cast_zero, zero_mul]

/-- For a positive fundamental discriminant `1 < Δ`,
`(Δ : ℂ) ^ (1 / 2 : ℂ) = Real.sqrt Δ.natAbs`. -/
theorem cpow_half_of_one_lt {Δ : ℤ} (hΔ1 : 1 < Δ) :
    (Δ : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Δ.natAbs : ℂ) := by
  have hDn : (Δ : ℂ) = ((Δ.natAbs : ℝ) : ℂ) := by
    have hZ : (Δ : ℝ) = (Δ.natAbs : ℝ) := by
      rw [← Int.cast_natCast]
      exact congrArg Int.cast (Int.natAbs_of_nonneg (by omega : 0 ≤ Δ)).symm
    exact congrArg Complex.ofReal hZ
  rw [hDn, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (Nat.cast_nonneg _), Real.sqrt_eq_rpow]

/-- For a negative fundamental discriminant `Δ < 0`,
`(Δ : ℂ) ^ (1 / 2 : ℂ) = Complex.I * Real.sqrt Δ.natAbs`. -/
theorem cpow_half_of_neg {Δ : ℤ} (hneg : Δ < 0) :
    (Δ : ℂ) ^ (1 / 2 : ℂ) = Complex.I * (Real.sqrt Δ.natAbs : ℂ) := by
  have hpos : (0 : ℝ) < Δ.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hneg.ne)
  have hDn : (Δ : ℂ) = ((Δ.natAbs : ℝ) : ℂ) * (-1 : ℂ) := by
    have hZ : (Δ : ℝ) = -(Δ.natAbs : ℝ) := by
      exact_mod_cast (show Δ = -(Δ.natAbs : ℤ) by omega)
    calc (Δ : ℂ) = ((Δ : ℝ) : ℂ) := rfl
      _ = ((-(Δ.natAbs : ℝ) : ℝ) : ℂ) := congrArg Complex.ofReal hZ
      _ = ((Δ.natAbs : ℝ) : ℂ) * (-1 : ℂ) := by push_cast; ring
  have hne : ((Δ.natAbs : ℝ) : ℂ) * (-1 : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') (by norm_num)
  rw [hDn, Complex.cpow_def_of_ne_zero hne, Complex.log_ofReal_mul hpos (by norm_num),
    Complex.log_neg_one, add_mul, Complex.exp_add,
    show ((Real.log Δ.natAbs : ℝ) : ℂ) * (1 / 2 : ℂ) =
      ((Real.log Δ.natAbs * (1 / 2) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hpos, ← Real.sqrt_eq_rpow,
    show (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]
  ring

end GaussSumAtRootsOfUnity

section SpectrumMultiset

/-- The circulant eigenvalue `λ(ζ_D^b)` of `P_Δ` attached to frequency `b : ℤ`. -/
noncomputable def paleyCirculantEval (Δ : ℤ) (b : ℤ) : ℂ :=
  (1 / 2 : ℂ) * ∑ a ∈ Finset.range Δ.natAbs,
    (kroneckerSym Δ a : ℂ) * ((kroneckerSym Δ a : ℂ) + 1) *
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (a : ℂ) / (Δ.natAbs : ℂ))

/-- Formula for `paleyCirculantEval Δ b` in terms of `d = D / gcd(b, D)`:
`λ(ζ_D^b) = (1 / 2) * (χ_Δ(b) * Δ^{1/2} + μ(d) * (φ(D) / φ(d)))`. -/
theorem paleyCirculantEval_eq {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (b : ℤ) :
    let D := Δ.natAbs
    let d := D / Int.gcd b D
    paleyCirculantEval Δ b =
      (1 / 2 : ℂ) * ((kroneckerSym Δ b : ℂ) * (Δ : ℂ) ^ (1 / 2 : ℂ) +
        (μ d : ℂ) * ((D.totient : ℂ) / (d.totient : ℂ))) := by
  intro D d
  have : NeZero D := hΔ.neZero_natAbs
  have hsplit :
      ∑ a ∈ Finset.range D,
          (kroneckerSym Δ a : ℂ) * ((kroneckerSym Δ a : ℂ) + 1) *
            Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (a : ℂ) / (D : ℂ)) =
        (∑ a ∈ Finset.range D,
            (kroneckerSym Δ a : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (a : ℂ) / (D : ℂ))) +
          ∑ a ∈ Finset.range D,
            (kroneckerSym Δ a : ℂ) ^ 2 *
              Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (a : ℂ) / (D : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hsq_sum :
      ∑ a ∈ Finset.range D,
          (kroneckerSym Δ a : ℂ) ^ 2 *
            Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (a : ℂ) / (D : ℂ)) =
        (μ d : ℂ) * ((D.totient : ℂ) / (d.totient : ℂ)) := by
    rw [← sum_zmod_val_eq_sum_range D]
    have hpt : ∀ x : ZMod D,
        (kroneckerSym Δ x.val : ℂ) ^ 2 *
            Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (x.val : ℂ) / (D : ℂ)) =
          if IsUnit x then
            Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (x.val : ℂ) / (D : ℂ))
          else 0 := by
      intro x
      have hchar : (kroneckerSym Δ x.val : ℂ) =
          (fundamentalDiscriminantChar Δ hΔ x : ℂ) := by
        have hx : ((x.val : ℕ) : ZMod D) = x := ZMod.natCast_zmod_val x
        have h1 := congrArg (fun n : ℤ ↦ (n : ℂ))
          (fundamentalDiscriminantChar_intCast hΔ (x.val : ℤ))
        simpa [hx] using h1.symm
      rw [hchar]
      by_cases hx : IsUnit x
      · rw [ite_eq_left hx]
        rcases fundamentalDiscriminantChar_isQuadratic hΔ x with h0 | h1 | hm1
        · exact absurd (isUnit_zero_iff.mp (h0 ▸ hx.map _)) zero_ne_one
        · change fundamentalDiscriminantChar Δ hΔ x = 1 at h1; simp [h1]
        · change fundamentalDiscriminantChar Δ hΔ x = -1 at hm1; simp [hm1]
      · rw [ite_eq_right hx, MulChar.map_nonunit _ hx]; simp
    simp_rw [hpt]
    rw [← Finset.sum_filter, ← sum_pow_units_exp_div D b]
    refine Finset.sum_bij (fun x hx ↦ (Finset.mem_filter.mp hx).2.unit)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by simpa using congrArg Units.val h)
      (fun u _ ↦ ⟨(u : ZMod D), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩,
        by simp⟩)
      (fun _ _ ↦ rfl)
  rw [paleyCirculantEval, hsplit, sum_range_kroneckerSym_mul_exp hΔ b, hsq_sum]

/-- **Case 1 of Section 3**: if `b : ℤ` is not coprime to `D = |Δ|`, then with `d = D / gcd(b, D)`,
`paleyCirculantEval Δ b = (1 / 2) * (φ(D) / φ(d)) * μ(d)`. -/
theorem paleyCirculantEval_of_not_isCoprime {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) {b : ℤ}
    (hnot : ¬ IsCoprime b Δ.natAbs) :
    let D := Δ.natAbs
    let d := D / Int.gcd b D
    paleyCirculantEval Δ b = (1 / 2 : ℂ) * ((D.totient : ℂ) / (d.totient : ℂ)) * (μ d : ℂ) := by
  intro D d
  have hkr : kroneckerSym Δ b = 0 := by
    rw [kroneckerSym_eq_zero_iff]
    intro hg
    apply hnot
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast,
      Nat.gcd_comm]
    simpa [Int.gcd_def, D] using hg
  rw [paleyCirculantEval_eq hΔ b, hkr]
  simp only [Int.cast_zero, zero_mul, zero_add]
  ring

/-- **Case 2 of Section 3**: if `b : ℤ` is coprime to `D = |Δ|`, then
`paleyCirculantEval Δ b = (1 / 2) * (χ_Δ(b) * Δ^{1/2} + μ(D))`. -/
theorem paleyCirculantEval_of_isCoprime {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) {b : ℤ}
    (hb : IsCoprime b Δ.natAbs) :
    paleyCirculantEval Δ b =
      (1 / 2 : ℂ) * ((kroneckerSym Δ b : ℂ) * (Δ : ℂ) ^ (1 / 2 : ℂ) + (μ Δ.natAbs : ℂ)) := by
  have : NeZero Δ.natAbs := hΔ.neZero_natAbs
  have hgcd : Int.gcd b Δ.natAbs = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
    have hnat : Nat.Coprime b.natAbs Δ.natAbs := by
      have h0 := Int.isCoprime_iff_nat_coprime.mp hb
      rwa [Int.natAbs_natCast] at h0
    exact Nat.coprime_iff_gcd_eq_one.mp hnat
  have hd : Δ.natAbs / Int.gcd b Δ.natAbs = Δ.natAbs := by
    rw [hgcd, Nat.div_one]
  have hphi_ne : (Δ.natAbs.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos _)).ne'
  rw [paleyCirculantEval_eq hΔ b, hd, div_self hphi_ne, mul_one]

/-- The explicit complex spectrum multiset of `P_Δ` from Theorem 3.5
(`\label{thm:spectrum_Paleygraph}`). -/
noncomputable def paleySpectrumMultisetℂ (Δ : ℤ) : Multiset ℂ :=
  let D := Δ.natAbs
  (∑ d ∈ D.divisors.erase D,
      Multiset.replicate d.totient
        ((1 / 2 : ℂ) * ((D.totient : ℂ) / (d.totient : ℂ)) * (μ d : ℂ))) +
    Multiset.replicate (D.totient / 2)
      ((1 / 2 : ℂ) * ((Δ : ℂ) ^ (1 / 2 : ℂ) + (μ D : ℂ))) +
    Multiset.replicate (D.totient / 2)
      ((1 / 2 : ℂ) * (-(Δ : ℂ) ^ (1 / 2 : ℂ) + (μ D : ℂ)))

/-- The explicit real spectrum multiset of `P_Δ` for `1 < Δ` from Theorem 3.5
(`\label{thm:spectrum_Paleygraph}`). -/
noncomputable def paleySpectrumMultisetℝ (Δ : ℤ) : Multiset ℝ :=
  let D := Δ.natAbs
  (∑ d ∈ D.divisors.erase D,
      Multiset.replicate d.totient
        ((1 / 2 : ℝ) * ((D.totient : ℝ) / (d.totient : ℝ)) * (μ d : ℝ))) +
    Multiset.replicate (D.totient / 2)
      ((1 / 2 : ℝ) * (Real.sqrt D + (μ D : ℝ))) +
    Multiset.replicate (D.totient / 2)
      ((1 / 2 : ℝ) * (-Real.sqrt D + (μ D : ℝ)))

private lemma card_filter_gcd_eq_div {D d : ℕ} (hD : 0 < D) (hd : d ∣ D) :
    #{j : Fin D | D / Nat.gcd (j : ℕ) D = d} = d.totient := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hD
  let q := D / d
  have hqd : q * d = D := Nat.div_mul_cancel hd
  have hq_pos : 0 < q := by
    by_contra h0
    simp only [not_lt, Nat.le_zero] at h0
    rw [h0, zero_mul] at hqd
    omega
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun j _ ↦ (j : ℕ) / q)
    (fun j hj ↦ ?_)
    (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
    (fun r hr ↦ ?_)
  · have hdiv : D / Nat.gcd (j : ℕ) D = d := (Finset.mem_filter.mp hj).2
    have hgcd_dvd : Nat.gcd (j : ℕ) D ∣ D := Nat.gcd_dvd_right _ _
    have hgcd_eq : Nat.gcd (j : ℕ) D = q := by
      have h1 : D / (D / Nat.gcd (j : ℕ) D) = Nat.gcd (j : ℕ) D :=
        Nat.div_div_self hgcd_dvd hD.ne'
      rw [hdiv] at h1
      exact h1.symm
    have hq_dvd_j : q ∣ (j : ℕ) := hgcd_eq ▸ Nat.gcd_dvd_left _ _
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hq_pos, mul_comm, hqd]
      exact j.isLt
    · have hcop : Nat.Coprime ((j : ℕ) / q) (D / q) := by
        rw [Nat.Coprime, ← hgcd_eq]
        exact Nat.coprime_div_gcd_div_gcd (hgcd_eq ▸ hq_pos)
      have hDq : D / q = d := by rw [← hqd, Nat.mul_div_cancel_left _ hq_pos]
      rwa [hDq, Nat.coprime_comm] at hcop
  · have hdiv1 : D / Nat.gcd (j₁ : ℕ) D = d := (Finset.mem_filter.mp hj₁).2
    have hdiv2 : D / Nat.gcd (j₂ : ℕ) D = d := (Finset.mem_filter.mp hj₂).2
    have hgcd1 : Nat.gcd (j₁ : ℕ) D = q := by
      have h1 := Nat.div_div_self (Nat.gcd_dvd_right (j₁ : ℕ) D) hD.ne'
      rw [hdiv1] at h1
      exact h1.symm
    have hgcd2 : Nat.gcd (j₂ : ℕ) D = q := by
      have h1 := Nat.div_div_self (Nat.gcd_dvd_right (j₂ : ℕ) D) hD.ne'
      rw [hdiv2] at h1
      exact h1.symm
    have hq1 : q ∣ (j₁ : ℕ) := hgcd1 ▸ Nat.gcd_dvd_left _ _
    have hq2 : q ∣ (j₂ : ℕ) := hgcd2 ▸ Nat.gcd_dvd_left _ _
    apply Fin.ext
    calc (j₁ : ℕ) = q * ((j₁ : ℕ) / q) := (Nat.mul_div_cancel' hq1).symm
      _ = q * ((j₂ : ℕ) / q) := by rw [h]
      _ = (j₂ : ℕ) := Nat.mul_div_cancel' hq2
  · rw [Finset.mem_filter, Finset.mem_range] at hr
    have hlt : q * r < D := by
      rw [← hqd]
      exact Nat.mul_lt_mul_of_pos_left hr.1 hq_pos
    refine ⟨⟨q * r, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Nat.mul_div_cancel_left r hq_pos⟩
    have hgcd : Nat.gcd (q * r) D = q := by
      rw [← hqd, Nat.gcd_mul_left, hr.2.symm.gcd_eq_one, mul_one]
    rw [hgcd, ← hqd, Nat.mul_div_cancel_left _ hq_pos]

private lemma card_units_kronecker_eq_one_and_neg_one {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (h1 : Δ ≠ 1) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    #{u : (ZMod Δ.natAbs)ˣ | kroneckerSym Δ (u.val.val) = 1} = Δ.natAbs.totient / 2 ∧
      #{u : (ZMod Δ.natAbs)ˣ | kroneckerSym Δ (u.val.val) = -1} = Δ.natAbs.totient / 2 := by
  intro _
  let χ := fundamentalDiscriminantChar Δ hΔ
  have hval : ∀ u : (ZMod Δ.natAbs)ˣ, kroneckerSym Δ (u.val.val) = χ (u : ZMod Δ.natAbs) := by
    intro u
    have h1 := fundamentalDiscriminantChar_intCast hΔ (u.val.val : ℤ)
    simpa [ZMod.natCast_zmod_val] using h1.symm
  have hdisj : Disjoint
      (Finset.univ.filter fun u : (ZMod Δ.natAbs)ˣ ↦ χ (u : ZMod Δ.natAbs) = 1)
      (Finset.univ.filter fun u : (ZMod Δ.natAbs)ˣ ↦ χ (u : ZMod Δ.natAbs) = -1) := by
    rw [Finset.disjoint_filter]
    intro u _ hpos hneg
    omega
  have hunion :
      (Finset.univ.filter fun u : (ZMod Δ.natAbs)ˣ ↦ χ (u : ZMod Δ.natAbs) = 1) ∪
        (Finset.univ.filter fun u : (ZMod Δ.natAbs)ˣ ↦ χ (u : ZMod Δ.natAbs) = -1) =
        Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases fundamentalDiscriminantChar_isQuadratic hΔ (u : ZMod Δ.natAbs) with h0 | hpos | hneg
    · exact absurd (isUnit_zero_iff.mp (h0 ▸ u.isUnit.map χ)) zero_ne_one
    · exact Or.inl hpos
    · exact Or.inr hneg
  have hcard_sum :
      #{u : (ZMod Δ.natAbs)ˣ | χ (u : ZMod Δ.natAbs) = 1} +
        #{u : (ZMod Δ.natAbs)ˣ | χ (u : ZMod Δ.natAbs) = -1} = Δ.natAbs.totient := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      ZMod.card_units_eq_totient]
  have hsum_zero : ∑ u : (ZMod Δ.natAbs)ˣ, χ (u : ZMod Δ.natAbs) = 0 := by
    have h0 := sum_fundamentalDiscriminantChar_int_eq_zero hΔ h1
    dsimp only at h0
    change ∑ a : ZMod Δ.natAbs, χ a = 0 at h0
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ IsUnit] at h0
    have hnonunit : ∑ x ∈ Finset.univ.filter (¬ IsUnit ·), χ x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ MulChar.map_nonunit χ (Finset.mem_filter.mp hx).2
    rw [hnonunit, add_zero] at h0
    rw [← h0]
    refine Finset.sum_bij
      (fun (u : (ZMod Δ.natAbs)ˣ) _ ↦ (u : ZMod Δ.natAbs))
      (fun (u : (ZMod Δ.natAbs)ˣ) _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
      (fun _ _ _ _ h ↦ Units.ext h)
      (fun (x : ZMod Δ.natAbs) hx ↦ ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsum_diff :
      ((#{u : (ZMod Δ.natAbs)ˣ | χ (u : ZMod Δ.natAbs) = 1} : ℕ) : ℤ) -
        ((#{u : (ZMod Δ.natAbs)ˣ | χ (u : ZMod Δ.natAbs) = -1} : ℕ) : ℤ) = 0 := by
    rw [← hunion, Finset.sum_union hdisj] at hsum_zero
    have h1s :
        ∑ u ∈ Finset.univ.filter (fun u : (ZMod Δ.natAbs)ˣ ↦ χ (u : ZMod Δ.natAbs) = 1),
          χ (u : ZMod Δ.natAbs) =
        (#{u : (ZMod Δ.natAbs)ˣ | χ (u : ZMod Δ.natAbs) = 1} : ℤ) := by
      rw [Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2]
      simp
    have hm1s :
        ∑ u ∈ Finset.univ.filter (fun u : (ZMod Δ.natAbs)ˣ ↦ χ (u : ZMod Δ.natAbs) = -1),
          χ (u : ZMod Δ.natAbs) =
        -(#{u : (ZMod Δ.natAbs)ˣ | χ (u : ZMod Δ.natAbs) = -1} : ℤ) := by
      rw [Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2]
      simp
    rw [h1s, hm1s] at hsum_zero
    linarith
  have heven := even_totient_natAbs_of_isFundamentalDiscr_of_ne_one hΔ h1
  obtain ⟨t, ht⟩ := even_iff_two_dvd.mp heven
  simp_rw [hval]
  omega

private lemma isCoprime_natCast_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    IsCoprime (a : ℤ) (b : ℤ) := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  rwa [Int.natAbs_natCast, Int.natAbs_natCast]

private lemma card_filter_eq_of_eqOn {α β : Type*} [DecidableEq β]
    (S : Finset α) (g : α → β) (c : β) (hg : ∀ j ∈ S, g j = c) (x : β) :
    #(Finset.filter (fun j ↦ x = g j) S) = if x = c then #S else 0 := by
  by_cases hx : x = c
  · rw [ite_eq_left hx]
    have hfeq : Finset.filter (fun j ↦ x = g j) S = S := by
      ext j; simp only [Finset.mem_filter]
      exact ⟨And.left, fun h ↦ ⟨h, hx.trans (hg j h).symm⟩⟩
    rw [hfeq]
  · rw [ite_eq_right hx, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj heq; exact hx (heq.trans (hg j hj))

private lemma card_filter_coprime_kronecker_eq {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (h1 : Δ ≠ 1) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    #{j : Fin Δ.natAbs | Nat.Coprime (j : ℕ) Δ.natAbs ∧ kroneckerSym Δ (j : ℕ) = ε} =
      Δ.natAbs.totient / 2 := by
  intro _
  have hcards := card_units_kronecker_eq_one_and_neg_one hΔ h1
  have hunit_card : #{u : (ZMod Δ.natAbs)ˣ | kroneckerSym Δ (u.val.val) = ε} =
      Δ.natAbs.totient / 2 := by
    rcases hε with rfl | rfl
    · exact hcards.1
    · exact hcards.2
  rw [← hunit_card]
  refine Finset.card_bij
    (fun j hj ↦ ZMod.unitOfCoprime (j : ℕ) (Finset.mem_filter.mp hj).2.1)
    (fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hv : ((ZMod.unitOfCoprime (j : ℕ) hj.2.1 : (ZMod Δ.natAbs)ˣ) : ZMod Δ.natAbs).val =
          (j : ℕ) := by
        rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt j.isLt]
      rw [hv]; exact hj.2.2)
    (fun j₁ _ j₂ _ h ↦ by
      have hv := congrArg (fun u : (ZMod Δ.natAbs)ˣ ↦ (u : ZMod Δ.natAbs).val) h
      simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt j₁.isLt,
        ZMod.val_natCast_of_lt j₂.isLt] at hv
      exact Fin.ext hv)
    (fun u hu ↦ by
      have hk := (Finset.mem_filter.mp hu).2
      have hcop := ZMod.val_coe_unit_coprime u
      refine ⟨⟨u.val.val, u.val.val_lt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcop, hk⟩, ?_⟩
      ext; simp [ZMod.coe_unitOfCoprime])

private lemma multiset_map_paleyCirculantEval_eq {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (h1 : Δ ≠ 1) :
    (Finset.univ.val.map fun j : Fin Δ.natAbs ↦ paleyCirculantEval Δ (j : ℕ)) =
      paleySpectrumMultisetℂ Δ := by
  have : NeZero Δ.natAbs := hΔ.neZero_natAbs
  have hD_pos : 0 < Δ.natAbs := NeZero.pos Δ.natAbs
  set f : Fin Δ.natAbs → ℂ := fun j ↦ paleyCirculantEval Δ (j : ℕ)
  set U := Finset.univ.filter fun j : Fin Δ.natAbs ↦ Nat.Coprime (j : ℕ) Δ.natAbs
  set U_pos := Finset.univ.filter fun j : Fin Δ.natAbs ↦
    Nat.Coprime (j : ℕ) Δ.natAbs ∧ kroneckerSym Δ (j : ℕ) = 1
  set U_neg := Finset.univ.filter fun j : Fin Δ.natAbs ↦
    Nat.Coprime (j : ℕ) Δ.natAbs ∧ kroneckerSym Δ (j : ℕ) = -1
  have hU_split : U = U_pos ∪ U_neg := by
    ext j
    simp only [U, U_pos, U_neg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hcop ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hu : IsUnit ((j : ℕ) : ZMod Δ.natAbs) :=
      (ZMod.isUnit_iff_coprime (j : ℕ) Δ.natAbs).mpr hcop
    have hchar : (fundamentalDiscriminantChar Δ hΔ ((j : ℕ) : ZMod Δ.natAbs) : ℤ) =
        kroneckerSym Δ (j : ℕ) := by
      simpa using fundamentalDiscriminantChar_intCast hΔ (j : ℤ)
    rcases fundamentalDiscriminantChar_isQuadratic hΔ ((j : ℕ) : ZMod Δ.natAbs) with
      h0 | hpos | hneg
    · exact absurd (isUnit_zero_iff.mp (h0 ▸ hu.map _)) zero_ne_one
    · exact Or.inl ⟨hcop, by rw [← hchar]; exact hpos⟩
    · exact Or.inr ⟨hcop, by rw [← hchar]; exact hneg⟩
  have hU_disj : Disjoint U_pos U_neg := by
    rw [Finset.disjoint_filter]; intro j _ hpos hneg; omega
  have hsub_all :
      (Finset.univ : Finset (Fin Δ.natAbs)) =
        (Δ.natAbs.divisors.erase Δ.natAbs).biUnion
            (fun d ↦ Finset.univ.filter fun j : Fin Δ.natAbs ↦
              Δ.natAbs / Nat.gcd (j : ℕ) Δ.natAbs = d) ∪ U := by
    ext j
    simp only [U, Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase,
      Nat.mem_divisors, Finset.mem_filter, true_and]
    refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    set d := Δ.natAbs / Nat.gcd (j : ℕ) Δ.natAbs
    have hg_dvd : Nat.gcd (j : ℕ) Δ.natAbs ∣ Δ.natAbs := Nat.gcd_dvd_right _ _
    have hd_dvd : d ∣ Δ.natAbs := Nat.div_dvd_of_dvd hg_dvd
    rcases eq_or_ne d Δ.natAbs with hdD | hdne
    · right
      have h1' : Δ.natAbs / d = Nat.gcd (j : ℕ) Δ.natAbs :=
        Nat.div_div_self hg_dvd hD_pos.ne'
      rw [hdD, Nat.div_self hD_pos] at h1'
      exact Nat.coprime_iff_gcd_eq_one.mpr h1'.symm
    · left
      exact ⟨d, ⟨hdne, hd_dvd, hD_pos.ne'⟩, rfl⟩
  have hdisj_union : Disjoint
      ((Δ.natAbs.divisors.erase Δ.natAbs).biUnion
        (fun d ↦ Finset.univ.filter fun j : Fin Δ.natAbs ↦
          Δ.natAbs / Nat.gcd (j : ℕ) Δ.natAbs = d))
      U := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    obtain ⟨d, hd, hjd⟩ := Finset.mem_biUnion.mp hj1
    have hcop := (Finset.mem_filter.mp hj2).2
    have hdiv := (Finset.mem_filter.mp hjd).2
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop, Nat.div_one] at hdiv
    exact (Finset.mem_erase.mp hd).1 hdiv.symm
  have hdisj_bi : Set.PairwiseDisjoint (Δ.natAbs.divisors.erase Δ.natAbs : Set ℕ)
      (fun d ↦ Finset.univ.filter fun j : Fin Δ.natAbs ↦
        Δ.natAbs / Nat.gcd (j : ℕ) Δ.natAbs = d) := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_filter]
    intro j _ h1' h2'
    exact hne (h1'.symm.trans h2')
  have hval_d : ∀ d ∈ Δ.natAbs.divisors.erase Δ.natAbs,
      ∀ j ∈ Finset.univ.filter
        (fun j : Fin Δ.natAbs ↦ Δ.natAbs / Nat.gcd (j : ℕ) Δ.natAbs = d),
        f j = (1 / 2 : ℂ) * ((Δ.natAbs.totient : ℂ) / (d.totient : ℂ)) * (μ d : ℂ) := by
    intro d hd j hj
    have hd_lt : d < Δ.natAbs := lt_of_le_of_ne
      (Nat.le_of_dvd hD_pos (Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hd).2))
      (Finset.mem_erase.mp hd).1
    have hj_div := (Finset.mem_filter.mp hj).2
    have hnot_cop : ¬ IsCoprime ((j : ℕ) : ℤ) (Δ.natAbs : ℤ) := by
      intro hcop
      have hg1 : Nat.gcd (j : ℕ) Δ.natAbs = 1 :=
        Nat.coprime_iff_gcd_eq_one.mp (Int.isCoprime_iff_nat_coprime.mp hcop)
      rw [hg1, Nat.div_one] at hj_div
      omega
    have hev := paleyCirculantEval_of_not_isCoprime hΔ hnot_cop
    dsimp only at hev
    have hgcd_eq : Int.gcd ((j : ℕ) : ℤ) (Δ.natAbs : ℤ) = Nat.gcd (j : ℕ) Δ.natAbs := by
      rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Int.natAbs_natCast]
    rw [hgcd_eq, hj_div] at hev
    exact hev
  have hval_pos : ∀ j ∈ U_pos,
      f j = (1 / 2 : ℂ) * ((Δ : ℂ) ^ (1 / 2 : ℂ) + (μ Δ.natAbs : ℂ)) := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have hcop := isCoprime_natCast_of_coprime hj'.1
    dsimp only [f]
    rw [paleyCirculantEval_of_isCoprime hΔ hcop, hj'.2]
    simp
  have hval_neg : ∀ j ∈ U_neg,
      f j = (1 / 2 : ℂ) * (-(Δ : ℂ) ^ (1 / 2 : ℂ) + (μ Δ.natAbs : ℂ)) := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have hcop := isCoprime_natCast_of_coprime hj'.1
    dsimp only [f]
    rw [paleyCirculantEval_of_isCoprime hΔ hcop, hj'.2]
    simp
  refine Multiset.ext.mpr fun x ↦ ?_
  rw [Multiset.count_map]
  have hfilter_eq : (Finset.univ.val.filter fun j : Fin Δ.natAbs ↦ x = f j) =
      (Finset.univ.filter fun j : Fin Δ.natAbs ↦ x = f j).val := rfl
  rw [hfilter_eq, ← Finset.card_def]
  conv_lhs => rw [hsub_all]
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hdisj_union), Finset.filter_biUnion,
    Finset.card_biUnion (fun d₁ hd₁ d₂ hd₂ hne ↦
      Finset.disjoint_filter_filter (hdisj_bi hd₁ hd₂ hne)),
    hU_split, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hU_disj), ← add_assoc]
  have hsum_d :
      (∑ d ∈ Δ.natAbs.divisors.erase Δ.natAbs,
        #(Finset.filter (fun j : Fin Δ.natAbs ↦ x = f j)
          (Finset.univ.filter fun j : Fin Δ.natAbs ↦
            Δ.natAbs / Nat.gcd (j : ℕ) Δ.natAbs = d))) =
      ∑ d ∈ Δ.natAbs.divisors.erase Δ.natAbs,
        if x = (1 / 2 : ℂ) * ((Δ.natAbs.totient : ℂ) / (d.totient : ℂ)) * (μ d : ℂ)
          then d.totient else 0 := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [card_filter_eq_of_eqOn _ f
        ((1 / 2 : ℂ) * ((Δ.natAbs.totient : ℂ) / (d.totient : ℂ)) * (μ d : ℂ))
        (hval_d d hd) x,
      card_filter_gcd_eq_div hD_pos (Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hd).2)]
  rw [hsum_d,
    card_filter_eq_of_eqOn U_pos f
      ((1 / 2 : ℂ) * ((Δ : ℂ) ^ (1 / 2 : ℂ) + (μ Δ.natAbs : ℂ))) hval_pos x,
    card_filter_eq_of_eqOn U_neg f
      ((1 / 2 : ℂ) * (-(Δ : ℂ) ^ (1 / 2 : ℂ) + (μ Δ.natAbs : ℂ))) hval_neg x,
    card_filter_coprime_kronecker_eq hΔ h1 (Or.inl rfl),
    card_filter_coprime_kronecker_eq hΔ h1 (Or.inr rfl),
    paleySpectrumMultisetℂ, Multiset.count_add, Multiset.count_add,
    multiset_count_sum, Multiset.count_replicate, Multiset.count_replicate]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Multiset.count_replicate]
      congr 1
      exact propext eq_comm
    · congr 1
      exact propext eq_comm
  · congr 1
    exact propext eq_comm

private lemma val_finEquiv_eq (n : ℕ) [NeZero n] (k : Fin n) :
    (ZMod.finEquiv n k).val = (k : ℕ) := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => rfl

/-- **Theorem 3.5 (`\label{thm:spectrum_Paleygraph}`, complex digraph form)**:
for every fundamental discriminant `Δ ≠ 1`, the multiset of complex eigenvalues of the adjacency
matrix of `paleyDigraph Δ hΔ` equals `paleySpectrumMultisetℂ Δ`. -/
theorem roots_charpoly_adjMatrix_paleyDigraph_complex {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (h1 : Δ ≠ 1) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    ((paleyDigraph Δ hΔ).adjMatrix ℂ).charpoly.roots = paleySpectrumMultisetℂ Δ := by
  intro _
  let a : Fin Δ.natAbs → ℂ := fun j ↦
    (1 / 2 : ℂ) * (fundamentalDiscriminantChar Δ hΔ (ZMod.finEquiv Δ.natAbs j) : ℂ) *
      ((fundamentalDiscriminantChar Δ hΔ (ZMod.finEquiv Δ.natAbs j) : ℂ) + 1)
  have hchar : ((paleyDigraph Δ hΔ).adjMatrix ℂ).charpoly = (Matrix.rowCirculant a).charpoly := by
    rw [← adjMatrix_paleyDigraph_reindex_complex hΔ, Matrix.charpoly_reindex]
  have hζ := Complex.isPrimitiveRoot_exp Δ.natAbs (NeZero.ne Δ.natAbs)
  have heval_eq : ∀ j : Fin Δ.natAbs,
      (Matrix.circulantPoly a).eval
          ((Complex.exp (2 * Real.pi * Complex.I / Δ.natAbs)) ^ (j : ℕ)) =
        paleyCirculantEval Δ (j : ℕ) := by
    intro j
    rw [Matrix.eval_circulantPoly, paleyCirculantEval, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hzk : ZMod.finEquiv Δ.natAbs k = ((k : ℕ) : ZMod Δ.natAbs) :=
      ZMod.val_injective Δ.natAbs
        ((val_finEquiv_eq Δ.natAbs k).trans (ZMod.val_natCast_of_lt k.isLt).symm)
    have hk_char : (fundamentalDiscriminantChar Δ hΔ (ZMod.finEquiv Δ.natAbs k) : ℂ) =
        (kroneckerSym Δ (k : ℕ) : ℂ) := by
      rw [hzk]
      exact_mod_cast fundamentalDiscriminantChar_intCast hΔ (k : ℤ)
    have hexp_eq :
        Complex.exp ((k : ℕ) * ((j : ℕ) * (2 * Real.pi * Complex.I / Δ.natAbs))) =
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℕ) : ℤ) : ℂ) * ((k : ℕ) : ℂ) /
            (Δ.natAbs : ℂ)) := by
      congr 1; push_cast; ring
    dsimp only [a]
    rw [hk_char, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, hexp_eq]
    ring
  rw [hchar, roots_charpoly_rowCirculant_complex a hζ]
  simp_rw [heval_eq]
  exact multiset_map_paleyCirculantEval_eq hΔ h1

/-- **Theorem 3.5 (`\label{thm:spectrum_Paleygraph}`, real spectrum multiset form)**:
for every positive fundamental discriminant `1 < Δ`, `(paleyGraph Δ hΔ hΔ1).spectrumMultiset`
equals `paleySpectrumMultisetℝ Δ`. -/
theorem spectrumMultiset_paleyGraph {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    (paleyGraph Δ hΔ hΔ1).spectrumMultiset = paleySpectrumMultisetℝ Δ := by
  intro _
  set G := paleyGraph Δ hΔ hΔ1
  have hmatC : (G.adjMatrix ℝ).map Complex.ofRealHom = (paleyDigraph Δ hΔ).adjMatrix ℂ := by
    ext u v
    simp only [Matrix.map_apply, adjMatrix_apply, Digraph.adjMatrix_apply, G, paleyGraph_adj,
      paleyDigraph_adj]
    split_ifs <;> simp
  have hcharC : (G.adjMatrix ℝ).charpoly.map Complex.ofRealHom =
      ((paleyDigraph Δ hΔ).adjMatrix ℂ).charpoly := by
    rw [← Matrix.charpoly_map, hmatC]
  have hroots_map :
      G.spectrumMultiset.map Complex.ofReal =
        ((paleyDigraph Δ hΔ).adjMatrix ℂ).charpoly.roots := by
    rw [SimpleGraph.spectrumMultiset_def, ← hcharC,
      (G.isHermitian_adjMatrix_real.splits_charpoly).roots_map Complex.ofRealHom]
    rfl
  have hpaley_map :
      (paleySpectrumMultisetℝ Δ).map Complex.ofReal = paleySpectrumMultisetℂ Δ := by
    simp only [paleySpectrumMultisetℝ, paleySpectrumMultisetℂ, Multiset.map_add,
      multiset_map_sum, Multiset.map_replicate, cpow_half_of_one_lt hΔ1,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_neg,
      Complex.ofReal_intCast, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat]
  exact Multiset.map_injective Complex.ofReal_injective
    (hroots_map.trans ((roots_charpoly_adjMatrix_paleyDigraph_complex hΔ hΔ1.ne').trans
      hpaley_map.symm))

/-- Membership characterization of `(paleyGraph Δ hΔ hΔ1).spectrumMultiset` for `1 < Δ`. -/
theorem mem_spectrumMultiset_paleyGraph_iff {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ)
    (θ : ℝ) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    θ ∈ (paleyGraph Δ hΔ hΔ1).spectrumMultiset ↔
      (∃ d ∈ Δ.natAbs.divisors.erase Δ.natAbs,
        θ = (1 / 2 : ℝ) * ((Δ.natAbs.totient : ℝ) / (d.totient : ℝ)) * (μ d : ℝ)) ∨
      θ = (1 / 2 : ℝ) * (Real.sqrt Δ.natAbs + (μ Δ.natAbs : ℝ)) ∨
      θ = (1 / 2 : ℝ) * (-Real.sqrt Δ.natAbs + (μ Δ.natAbs : ℝ)) := by
  intro _
  have h5 := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  have h4dvd := four_dvd_totient_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  have htot_pos : 0 < Δ.natAbs.totient := Nat.totient_pos.mpr (by omega)
  have hhalf_ne : Δ.natAbs.totient / 2 ≠ 0 := by omega
  rw [spectrumMultiset_paleyGraph hΔ hΔ1, paleySpectrumMultisetℝ]
  simp only [Multiset.mem_add, Multiset.mem_sum, Multiset.mem_replicate, ne_eq, hhalf_ne,
    not_false_eq_true, true_and]
  constructor
  · rintro ((⟨d, hd, hdtot, hθ⟩ | hθ) | hθ)
    · exact Or.inl ⟨d, hd, hθ⟩
    · exact Or.inr (Or.inl hθ)
    · exact Or.inr (Or.inr hθ)
  · rintro (⟨d, hd, hθ⟩ | hθ | hθ)
    · have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hd).2
      exact Or.inl (Or.inl ⟨d, hd, (Nat.totient_pos.mpr hd_pos).ne', hθ⟩)
    · exact Or.inl (Or.inr hθ)
    · exact Or.inr hθ

end SpectrumMultiset

section ConnectednessAndBipartiteness

private lemma sqrt_add_moebius_lt_totient_of_isFundamentalDiscr {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (hΔ1 : 1 < Δ) :
    Real.sqrt Δ.natAbs + (μ Δ.natAbs : ℝ) < (Δ.natAbs.totient : ℝ) := by
  set D := Δ.natAbs
  have h5 : 5 ≤ D := by
    have := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
    omega
  have hmu_le : (μ D : ℝ) ≤ 1 := by exact_mod_cast (moebius_bounds D).2
  by_cases hD8 : D = 8
  · rw [hD8]
    have hphi8 : ((8 : ℕ).totient : ℝ) = 4 := by norm_num [show Nat.totient 8 = 4 by decide]
    have hsq8 : Real.sqrt (8 : ℕ) < 3 := by
      rw [Nat.cast_ofNat, Real.sqrt_lt' (by norm_num)]; norm_num
    have hmu8 : (μ 8 : ℝ) ≤ 1 := by exact_mod_cast (moebius_bounds 8).2
    linarith
  by_cases hD12 : D = 12
  · rw [hD12]
    have hphi12 : ((12 : ℕ).totient : ℝ) = 4 := by norm_num [show Nat.totient 12 = 4 by decide]
    have hsq12 : Real.sqrt (12 : ℕ) < 4 := by
      rw [Nat.cast_ofNat, Real.sqrt_lt' (by norm_num)]; norm_num
    have hmu12 : (μ 12 : ℝ) = 0 := by norm_num [show μ 12 = 0 by decide]
    linarith
  by_cases hD24 : D = 24
  · rw [hD24]
    have hphi24 : ((24 : ℕ).totient : ℝ) = 8 := by norm_num [show Nat.totient 24 = 8 by decide]
    have hsq24 : Real.sqrt (24 : ℕ) < 5 := by
      rw [Nat.cast_ofNat, Real.sqrt_lt' (by norm_num)]; norm_num
    have hmu24 : (μ 24 : ℝ) = 0 := by norm_num [show μ 24 = 0 by decide]
    linarith
  by_cases hprime : D.Prime
  · have hphi : (D.totient : ℝ) = (D : ℝ) - 1 := by
      rw [Nat.totient_prime hprime, Nat.cast_sub hprime.one_lt.le, Nat.cast_one]
    have hD_ge : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast h5
    have hsq_lt : Real.sqrt (D : ℝ) < (D : ℝ) - 2 := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    linarith
  · obtain ⟨a, k, hk_odd, hD_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : D ≠ 0)
    have ha_le : a ≤ 3 := by
      by_contra! ha
      have h16 : (16 : ℤ) ∣ Δ := by
        have h16D : 16 ∣ D := hD_eq ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 ha) k
        have hcast : ((16 : ℕ) : ℤ) ∣ (D : ℤ) := Int.natCast_dvd_natCast.mpr h16D
        have hDΔ : (D : ℤ) = Δ := Int.natAbs_of_nonneg (by omega)
        simpa [hDΔ] using hcast
      rcases Int.isFundamentalDiscr_iff_squarefree.mp hΔ with ⟨hmod, _⟩ | ⟨h4, hsf, _⟩
      · omega
      · obtain ⟨m, hm⟩ : (4 : ℤ) ∣ Δ := Int.dvd_of_emod_eq_zero h4
        have h4m : (4 : ℤ) ∣ m := by
          obtain ⟨r, hr⟩ := h16
          exact ⟨r, by omega⟩
        obtain ⟨r, rfl⟩ := h4m
        have hm_eq : Δ / 4 = 4 * r := by rw [hm]; omega
        rw [hm_eq] at hsf
        exact absurd (hsf 2 ⟨r, by ring⟩) (by norm_num [Int.isUnit_iff])
    have ha_ne1 : a ≠ 1 := by
      rintro rfl
      have hmod2 : D % 4 = 2 := by
        obtain ⟨r, rfl⟩ := hk_odd
        omega
      have hmodΔ := hΔ.emod_four_eq_zero_or_one
      have hDΔ : (D : ℤ) = Δ := Int.natAbs_of_nonneg (by omega)
      omega
    have hk_sf : Squarefree k := by
      have hk_dvd : k ∣ D := hD_eq ▸ dvd_mul_left k _
      rcases Int.isFundamentalDiscr_iff_squarefree.mp hΔ with ⟨_, hsf⟩ | ⟨h4, hsf, _⟩
      · exact (Int.squarefree_natAbs.mpr hsf).squarefree_of_dvd hk_dvd
      · obtain ⟨m, hm⟩ : (4 : ℤ) ∣ Δ := Int.dvd_of_emod_eq_zero h4
        have hm_eq : Δ / 4 = m := by rw [hm]; omega
        rw [hm_eq] at hsf
        have hD4 : D = 4 * m.natAbs := by
          dsimp only [D]
          rw [hm, Int.natAbs_mul]
          norm_num
        have hk_m : k ∣ m.natAbs := by
          have hk_4m : k ∣ 4 * m.natAbs := hD4 ▸ hk_dvd
          exact (Nat.Coprime.symm
            (Nat.coprime_two_left.mpr hk_odd |>.pow_left 2)).dvd_of_dvd_mul_left hk_4m
        exact (Int.squarefree_natAbs.mpr hsf).squarefree_of_dvd hk_m
    have hk_ne1 : k ≠ 1 := by
      rintro rfl
      rw [mul_one] at hD_eq
      interval_cases a <;> omega
    have hk_ne3 : k ≠ 3 := by
      rintro rfl
      interval_cases a <;> omega
    have hex_p5 : ∃ p ∈ k.primeFactors, 5 ≤ p := by
      by_contra! hall
      have hsub : k.primeFactors ⊆ {3} := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpo := hk_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        have hlt5 := hall p hp
        obtain ⟨r, rfl⟩ := hpo
        have := hpp.two_le
        simp only [Finset.mem_singleton]
        omega
      have hprod := Nat.prod_primeFactors_of_squarefree hk_sf
      have hdvd3 : k ∣ 3 := by
        rw [← hprod]
        simpa using Finset.prod_dvd_prod_of_subset _ _ id hsub
      have := Nat.le_of_dvd (by decide) hdvd3
      obtain ⟨r, rfl⟩ := hk_odd
      omega
    obtain ⟨p₀, hp₀, hp₀_ge5⟩ := hex_p5
    have h3_le_tot_sq : 3 * D ≤ D.totient ^ 2 := by
      have hcop_2k : Nat.Coprime (2 ^ a) k := (Nat.coprime_two_left.mpr hk_odd).pow_left a
      have h2_sq : 2 ^ a ≤ (2 ^ a).totient ^ 2 := by
        interval_cases a <;> first | omega | decide
      have hk_sq : 3 * k ≤ k.totient ^ 2 := by
        have hprod : ∏ p ∈ k.primeFactors, p = k := Nat.prod_primeFactors_of_squarefree hk_sf
        have htot : ∏ p ∈ k.primeFactors, (p - 1) = k.totient := by
          have hmul := Nat.totient_mul_prod_primeFactors k
          rw [hprod, mul_comm k.totient k] at hmul
          exact (Nat.eq_of_mul_eq_mul_left hk_odd.pos hmul).symm
        conv_lhs => rw [← hprod]
        conv_rhs => rw [← htot]
        rw [← Finset.prod_pow, ← Finset.mul_prod_erase _ _ hp₀,
          ← Finset.mul_prod_erase _ _ hp₀]
        have hp₀_ineq : 3 * p₀ ≤ (p₀ - 1) ^ 2 := by
          have h1 : p₀ - 1 + 1 = p₀ := Nat.sub_add_cancel (by omega)
          nlinarith
        have hrest_le :
            ∏ p ∈ k.primeFactors.erase p₀, p ≤
              ∏ p ∈ k.primeFactors.erase p₀, (p - 1) ^ 2 := by
          refine Finset.prod_le_prod fun p hp ↦ ?_
          have hp_mem := (Finset.mem_erase.mp hp).2
          have hpp := Nat.prime_of_mem_primeFactors hp_mem
          have hpo := hk_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp_mem)
          obtain ⟨r, rfl⟩ := hpo
          have hsub : 2 * r + 1 - 1 = 2 * r := Nat.add_sub_cancel (2 * r) 1
          have hr1 : 1 ≤ r := by have := hpp.two_le; omega
          have hsq4 : 2 * r + 1 ≤ 4 * r ^ 2 := by nlinarith
          have hsq2 : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
          rw [hsub, hsq2]
          exact hsq4
        calc 3 * (p₀ * ∏ p ∈ k.primeFactors.erase p₀, p)
            = (3 * p₀) * ∏ p ∈ k.primeFactors.erase p₀, p := by ring
          _ ≤ (p₀ - 1) ^ 2 * ∏ p ∈ k.primeFactors.erase p₀, (p - 1) ^ 2 :=
              Nat.mul_le_mul hp₀_ineq hrest_le
      rw [hD_eq, Nat.totient_mul hcop_2k, mul_pow]
      have hmul_le : 2 ^ a * (3 * k) ≤ (2 ^ a).totient ^ 2 * k.totient ^ 2 :=
        Nat.mul_le_mul h2_sq hk_sq
      linarith
    have hD_ge15 : 15 ≤ D := by
      by_cases ha0 : a = 0
      · subst ha0
        simp only [pow_zero, one_mul] at hD_eq
        have hcomp_k : ¬ k.Prime := by rwa [← hD_eq]
        obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hk_ne1
        obtain ⟨r, hr⟩ := hq_dvd
        have hq_odd : Odd q := hk_odd.of_dvd_nat ⟨r, hr⟩
        have hr_odd : Odd r := hk_odd.of_dvd_nat ⟨q, by rw [hr, mul_comm]⟩
        have hr_ne1 : r ≠ 1 := fun h1 ↦ hcomp_k (by rwa [hr, h1, mul_one])
        have hqr_ne : q ≠ r := by
          rintro rfl
          have hsf_k : Squarefree (q * q) := hr ▸ hk_sf
          have hu := hsf_k q ⟨1, by ring⟩
          rw [Nat.isUnit_iff] at hu
          omega
        have hq3 : 3 ≤ q := by obtain ⟨t, rfl⟩ := hq_odd; have := hq_prime.two_le; omega
        have hr3 : 3 ≤ r := by obtain ⟨t, rfl⟩ := hr_odd; omega
        have hqr15 : 15 ≤ q * r := by
          obtain ⟨tq, rfl⟩ := hq_odd
          obtain ⟨tr, rfl⟩ := hr_odd
          have hsum : 3 ≤ tq + tr := by omega
          nlinarith
        omega
      · have h4_le : 4 ≤ 2 ^ a := by interval_cases a <;> omega
        have hp₀_le_k : p₀ ≤ k := Nat.le_of_dvd hk_odd.pos (Nat.dvd_of_mem_primeFactors hp₀)
        nlinarith
    have hD_real : (15 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge15
    have h3D_real : 3 * (D : ℝ) ≤ (D.totient : ℝ) ^ 2 := by exact_mod_cast h3_le_tot_sq
    have hsq_lt : Real.sqrt (D : ℝ) + 1 < (D.totient : ℝ) := by
      have htot_nonneg : (0 : ℝ) ≤ (D.totient : ℝ) := Nat.cast_nonneg _
      have hlhs_nonneg : 0 ≤ Real.sqrt (D : ℝ) + 1 := by positivity
      refine (sq_lt_sq₀ hlhs_nonneg htot_nonneg).mp ?_
      have hsq2 : (Real.sqrt (D : ℝ) + 1) ^ 2 = (D : ℝ) + 2 * Real.sqrt (D : ℝ) + 1 := by
        rw [add_sq, Real.sq_sqrt (by linarith)]; ring
      have h2sq : 2 * Real.sqrt (D : ℝ) < (D : ℝ) := by
        refine (sq_lt_sq₀ (by positivity) (by linarith)).mp ?_
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        nlinarith
      linarith
    linarith

private lemma not_isSquare_natAbs_of_isFundamentalDiscr_of_one_lt {Δ : ℤ}
    (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    ¬ ∃ m : ℕ, Δ.natAbs = m ^ 2 := by
  rintro ⟨m, hm⟩
  have h5 := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hΔ with ⟨_, hsf⟩ | ⟨h4, hsf, _⟩
  · have hsq : Squarefree (m ^ 2) := hm ▸ Int.squarefree_natAbs.mpr hsf
    have hu : IsUnit m := hsq m (by simp [sq])
    rw [Nat.isUnit_iff] at hu
    subst hu
    omega
  · obtain ⟨k, hk⟩ : (4 : ℤ) ∣ Δ := Int.dvd_of_emod_eq_zero h4
    have hm_eq : Δ / 4 = k := by rw [hk]; omega
    rw [hm_eq] at hsf
    have h4m : 4 ∣ m ^ 2 := by
      rw [← hm]
      exact Int.natCast_dvd_natCast.mp (by simpa using h4)
    have h2m2 : 2 ∣ m ^ 2 := dvd_trans (by decide : 2 ∣ 4) h4m
    have h2m : 2 ∣ m := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2m2
    obtain ⟨r, rfl⟩ := h2m
    have hk_abs : k.natAbs = r ^ 2 := by
      have hD4 : Δ.natAbs = 4 * k.natAbs := by rw [hk, Int.natAbs_mul]; norm_num
      have hD_eq : (2 * r) ^ 2 = 4 * k.natAbs := by rw [← hm, hD4]
      nlinarith
    have hsq : Squarefree (r ^ 2) := hk_abs ▸ Int.squarefree_natAbs.mpr hsf
    have hu : IsUnit r := hsq r (by simp [sq])
    rw [Nat.isUnit_iff] at hu
    subst hu
    omega

/-- For every positive fundamental discriminant `1 < Δ`, `paleyGraph Δ hΔ hΔ1` is connected. -/
theorem paleyGraph_connected {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    (paleyGraph Δ hΔ hΔ1).Connected := by
  let : NeZero Δ.natAbs := hΔ.neZero_natAbs
  set G := paleyGraph Δ hΔ hΔ1
  let : DecidableRel G.Adj := instDecidableRelPaleyGraphAdj Δ hΔ hΔ1
  set r : ℕ := Δ.natAbs.totient / 2
  have h5 := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  have h4dvd := four_dvd_totient_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  have htot_pos : 0 < Δ.natAbs.totient := Nat.totient_pos.mpr (by omega)
  have h2r : 2 * r = Δ.natAbs.totient :=
    two_mul_totient_div_two_of_isFundamentalDiscr_of_ne_one hΔ hΔ1.ne'
  have hr_pos : 0 < r := by
    obtain ⟨t, ht⟩ := h4dvd
    dsimp only [r] at h2r ⊢
    omega
  have hreg : G.IsRegularOfDegree r := isRegularOfDegree_paleyGraph hΔ hΔ1
  have hmult : G.eigenvalueMultiplicity (r : ℝ) = 1 := by
    rw [SimpleGraph.eigenvalueMultiplicity_def, spectrumMultiset_paleyGraph hΔ hΔ1,
      paleySpectrumMultisetℝ]
    simp only [Multiset.count_add, multiset_count_sum, Multiset.count_replicate]
    have h1_mem : 1 ∈ Δ.natAbs.divisors.erase Δ.natAbs :=
      Finset.mem_erase.mpr ⟨by omega, Nat.one_mem_divisors.mpr (by omega)⟩
    have hsum_div :
        (∑ d ∈ Δ.natAbs.divisors.erase Δ.natAbs,
            if (r : ℝ) = (1 / 2 : ℝ) * ((Δ.natAbs.totient : ℝ) / (d.totient : ℝ)) * (μ d : ℝ)
              then d.totient else 0) = 1 := by
      rw [Finset.sum_eq_single 1]
      · have hval1 : (r : ℝ) = (1 / 2 : ℝ) *
            ((Δ.natAbs.totient : ℝ) / ((1 : ℕ).totient : ℝ)) * (μ 1 : ℝ) := by
          have h2rR : (2 : ℝ) * (r : ℝ) = (Δ.natAbs.totient : ℝ) := by exact_mod_cast h2r
          simp only [Nat.totient_one, Nat.cast_one, div_one, ArithmeticFunction.moebius_apply_one,
            Int.cast_one, mul_one]
          linarith
        simp [hval1]
      · intro d hd hd1
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hd).2
        have hd_ge2 : 2 ≤ d := by omega
        have hmu_le : (μ d : ℝ) ≤ 1 := by exact_mod_cast (moebius_bounds d).2
        have hne : (r : ℝ) ≠
            (1 / 2 : ℝ) * ((Δ.natAbs.totient : ℝ) / (d.totient : ℝ)) * (μ d : ℝ) := by
          have h2rR : (2 : ℝ) * (r : ℝ) = (Δ.natAbs.totient : ℝ) := by exact_mod_cast h2r
          have hphi_pos : (0 : ℝ) < (Δ.natAbs.totient : ℝ) := Nat.cast_pos.mpr htot_pos
          rcases eq_or_lt_of_le hd_ge2 with rfl | hd3
          · simp only [Nat.totient_two, ArithmeticFunction.moebius_apply_prime
              Nat.prime_two, Int.cast_neg, Int.cast_one]
            linarith
          · have hdtot_ge2 : (2 : ℝ) ≤ (d.totient : ℝ) := by
              have hev := Nat.totient_even (by omega : 2 < d)
              have hdtot_pos := Nat.totient_pos.mpr hd_pos
              obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hev
              exact_mod_cast (by omega : 2 ≤ d.totient)
            have hdiv_le : (Δ.natAbs.totient : ℝ) / (d.totient : ℝ) ≤
                (Δ.natAbs.totient : ℝ) / 2 :=
              div_le_div_of_nonneg_left hphi_pos.le (by norm_num) hdtot_ge2
            have hdiv_nonneg : 0 ≤ (Δ.natAbs.totient : ℝ) / (d.totient : ℝ) := by positivity
            nlinarith
        simp only [one_div] at hne
        simp [hne]
      · intro hnot; exact absurd h1_mem hnot
    have hsq_lt := sqrt_add_moebius_lt_totient_of_isFundamentalDiscr hΔ hΔ1
    have h2rR : (2 : ℝ) * (r : ℝ) = (Δ.natAbs.totient : ℝ) := by exact_mod_cast h2r
    have hne_pos : (r : ℝ) ≠ (1 / 2 : ℝ) * (Real.sqrt Δ.natAbs + (μ Δ.natAbs : ℝ)) := by
      linarith
    have hne_neg : (r : ℝ) ≠ (1 / 2 : ℝ) * (-Real.sqrt Δ.natAbs + (μ Δ.natAbs : ℝ)) := by
      have hsq_nonneg : 0 ≤ Real.sqrt Δ.natAbs := Real.sqrt_nonneg _
      linarith
    have hsum_div' :
        (∑ d ∈ Δ.natAbs.divisors.erase Δ.natAbs,
            if (1 / 2 : ℝ) * ((Δ.natAbs.totient : ℝ) / (d.totient : ℝ)) * (μ d : ℝ) = (r : ℝ)
              then d.totient else 0) = 1 := by
      simpa only [eq_comm] using hsum_div
    rw [hsum_div']
    have hDabs : (Δ.natAbs : ℝ) = |(Δ : ℝ)| := by
      have hΔR : (0 : ℝ) < (Δ : ℝ) := Int.cast_pos.mpr (by omega)
      have hnat : (Δ.natAbs : ℤ) = Δ := Int.natAbs_of_nonneg (by omega : 0 ≤ Δ)
      rw [abs_of_pos hΔR, ← Int.cast_natCast, hnat]
    rw [hDabs] at hne_pos hne_neg
    simp only [one_div] at hne_pos hne_neg
    simp [hne_pos.symm, hne_neg.symm]
  by_contra hnot_conn
  obtain ⟨S, hSne, hSn, hcut⟩ :=
    SimpleGraph.exists_edgeCutCount_eq_zero_of_not_connected G hnot_conn
  have hno_cross : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v := by
    intro u hu v hv hadj
    have hpos : 0 < G.edgeCutCount S := by
      rw [G.edgeCutCount_eq_card_filter]
      exact Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv, hadj⟩⟩
    omega
  let f₁ : ZMod Δ.natAbs → ℝ := fun v ↦ if v ∈ S then 1 else 0
  let f₂ : ZMod Δ.natAbs → ℝ := fun v ↦ if v ∈ Sᶜ then 1 else 0
  have hf₁_eig : f₁ ∈ G.eigenspace (r : ℝ) := by
    rw [G.mem_eigenspace_iff_sum_neighborFinset]
    intro a
    by_cases ha : a ∈ S
    · have hsub : G.neighborFinset a ⊆ S := by
        intro b hb
        by_contra hbS
        exact hno_cross a ha b hbS ((G.mem_neighborFinset a b).mp hb)
      have hsum : ∑ b ∈ G.neighborFinset a, f₁ b = (G.neighborFinset a).card := by
        rw [Finset.sum_congr rfl fun b hb ↦ ite_eq_left (hsub hb), Finset.sum_const, nsmul_eq_mul,
          mul_one]
      rw [hsum, G.card_neighborFinset_eq_degree, hreg.degree_eq a]
      simp [f₁, ha]
    · have hdisj : Disjoint (G.neighborFinset a) S := by
        rw [Finset.disjoint_left]
        intro b hb hbS
        exact hno_cross b hbS a ha (((G.mem_neighborFinset a b).mp hb).symm)
      have hsum : ∑ b ∈ G.neighborFinset a, f₁ b = 0 :=
        Finset.sum_eq_zero fun b hb ↦ ite_eq_right (Finset.disjoint_left.mp hdisj hb)
      simp [f₁, ha, hsum]
  have hf₂_eig : f₂ ∈ G.eigenspace (r : ℝ) := by
    rw [G.mem_eigenspace_iff_sum_neighborFinset]
    intro a
    by_cases ha : a ∈ Sᶜ
    · have haS : a ∉ S := Finset.mem_compl.mp ha
      have hsub : G.neighborFinset a ⊆ Sᶜ := by
        intro b hb
        rw [Finset.mem_compl]
        intro hbS
        exact hno_cross b hbS a haS (((G.mem_neighborFinset a b).mp hb).symm)
      have hsum : ∑ b ∈ G.neighborFinset a, f₂ b = (G.neighborFinset a).card := by
        rw [Finset.sum_congr rfl fun b hb ↦ ite_eq_left (hsub hb), Finset.sum_const, nsmul_eq_mul,
          mul_one]
      rw [hsum, G.card_neighborFinset_eq_degree, hreg.degree_eq a]
      simp [f₂, haS]
    · have haS : a ∈ S := not_not.mp (Finset.mem_compl.not.mp ha)
      have hdisj : Disjoint (G.neighborFinset a) Sᶜ := by
        rw [Finset.disjoint_left]
        intro b hb hbSc
        exact hno_cross a haS b (Finset.mem_compl.mp hbSc) ((G.mem_neighborFinset a b).mp hb)
      have hsum : ∑ b ∈ G.neighborFinset a, f₂ b = 0 :=
        Finset.sum_eq_zero fun b hb ↦ ite_eq_right (Finset.disjoint_left.mp hdisj hb)
      change (∑ b ∈ G.neighborFinset a, f₂ b) = (r : ℝ) * f₂ a
      rw [hsum]
      simp [f₂, haS]
  obtain ⟨u, hu⟩ := hSne
  obtain ⟨v, hv⟩ : ∃ v : ZMod Δ.natAbs, v ∉ S := by
    by_contra h; push Not at h; exact hSn (Finset.eq_univ_iff_forall.mpr h)
  have hlin : LinearIndependent ℝ ![ (⟨f₁, hf₁_eig⟩ : G.eigenspace (r : ℝ)), ⟨f₂, hf₂_eig⟩ ] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg_eq : g 0 • f₁ + g 1 • f₂ = 0 := by
      simpa [Fin.sum_univ_two] using congrArg Subtype.val hg
    have hgu := congrFun hg_eq u
    have hgv := congrFun hg_eq v
    simp [f₁, f₂, hu, hv] at hgu hgv
    intro i; fin_cases i <;> simp [hgu, hgv]
  have hfinrank : 2 ≤ Module.finrank ℝ (G.eigenspace (r : ℝ)) := by
    have hcard := hlin.fintype_card_le_finrank
    simpa using hcard
  rw [G.finrank_eigenspace_eq_eigenvalueMultiplicity (r : ℝ), hmult] at hfinrank
  omega

/-- **Corollary 3.6**: for every positive fundamental discriminant `1 < Δ`,
`paleyGraph Δ hΔ hΔ1` is bipartite if and only if `Δ` is even. -/
theorem paleyGraph_isBipartite_iff_even {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    (paleyGraph Δ hΔ hΔ1).IsBipartite ↔ Even Δ := by
  let : NeZero Δ.natAbs := hΔ.neZero_natAbs
  set G := paleyGraph Δ hΔ hΔ1
  let : DecidableRel G.Adj := instDecidableRelPaleyGraphAdj Δ hΔ hΔ1
  set r : ℕ := Δ.natAbs.totient / 2
  have h5 := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  have h4dvd := four_dvd_totient_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  have htot_pos : 0 < Δ.natAbs.totient := Nat.totient_pos.mpr (by omega)
  have h2r : 2 * r = Δ.natAbs.totient :=
    two_mul_totient_div_two_of_isFundamentalDiscr_of_ne_one hΔ hΔ1.ne'
  have hreg : G.IsRegularOfDegree r := isRegularOfDegree_paleyGraph hΔ hΔ1
  constructor
  · intro hbip
    have hneg_mem : -(r : ℝ) ∈ G.spectrumMultiset := by
      have h0_eig : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (r : ℝ) := by
        rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero]
        have hnn : ∀ i j : ZMod Δ.natAbs, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
          simp only [adjMatrix_apply]; split_ifs <;> norm_num
        have hAv : G.adjMatrix ℝ *ᵥ (1 : ZMod Δ.natAbs → ℝ) =
            (r : ℝ) • (1 : ZMod Δ.natAbs → ℝ) := by
          ext v; simpa [Pi.one_def] using
            G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
        exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) hAv
      rw [G.spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map]
      refine ⟨Fin.rev ⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), ?_⟩
      rw [hbip.adjEigenvalues_rev, h0_eig]
    rcases (mem_spectrumMultiset_paleyGraph_iff hΔ hΔ1 (-(r : ℝ))).mp hneg_mem with
      ⟨d, hd, heq⟩ | heq | heq
    · have hd_dvd : d ∣ Δ.natAbs := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hd).2
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have h2rR : (2 : ℝ) * (r : ℝ) = (Δ.natAbs.totient : ℝ) := by exact_mod_cast h2r
      have hphi_pos : (0 : ℝ) < (Δ.natAbs.totient : ℝ) := Nat.cast_pos.mpr htot_pos
      have hdtot_pos : (0 : ℝ) < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd_pos)
      have hdtot_ne : (d.totient : ℝ) ≠ 0 := hdtot_pos.ne'
      have hmu_eq : (μ d : ℝ) = -(d.totient : ℝ) := by
        field_simp [hdtot_ne] at heq
        nlinarith
      have hmu_int : μ d = -(d.totient : ℤ) := by exact_mod_cast hmu_eq
      have hmu_ge : (-1 : ℤ) ≤ μ d := (moebius_bounds d).1
      have hd_tot1 : d.totient = 1 := by
        have hdt_pos : 0 < d.totient := Nat.totient_pos.mpr hd_pos
        omega
      have hd_eq2 : d = 2 := by
        have hd_le2 : d ≤ 2 := by
          by_contra! hgt2
          have hev := Nat.totient_even hgt2
          obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hev
          omega
        rcases eq_or_lt_of_le hd_le2 with rfl | hlt2
        · rfl
        · have hd1 : d = 1 := by omega
          subst hd1
          simp at hmu_int
      have h2D : 2 ∣ Δ.natAbs := hd_eq2 ▸ hd_dvd
      have hD_eq : (Δ.natAbs : ℤ) = Δ := Int.natAbs_of_nonneg (by omega)
      rw [even_iff_two_dvd, ← hD_eq]
      exact Int.natCast_dvd_natCast.mpr h2D
    · exfalso
      have hsq_lt := sqrt_add_moebius_lt_totient_of_isFundamentalDiscr hΔ hΔ1
      have h2rR : (2 : ℝ) * (r : ℝ) = (Δ.natAbs.totient : ℝ) := by exact_mod_cast h2r
      have hmu_ge : (-1 : ℝ) ≤ (μ Δ.natAbs : ℝ) := by exact_mod_cast (moebius_bounds Δ.natAbs).1
      have hsq_nonneg : 0 ≤ Real.sqrt Δ.natAbs := Real.sqrt_nonneg _
      have htot_ge4 : (4 : ℝ) ≤ (Δ.natAbs.totient : ℝ) := by
        have : 4 ≤ Δ.natAbs.totient := by obtain ⟨t, ht⟩ := h4dvd; omega
        exact_mod_cast this
      linarith
    · exfalso
      have h2rR : (2 : ℝ) * (r : ℝ) = (Δ.natAbs.totient : ℝ) := by exact_mod_cast h2r
      have hmu_ge : (-1 : ℝ) ≤ (μ Δ.natAbs : ℝ) := by exact_mod_cast (moebius_bounds Δ.natAbs).1
      have htot_ge4 : (4 : ℝ) ≤ (Δ.natAbs.totient : ℝ) := by
        have : 4 ≤ Δ.natAbs.totient := by obtain ⟨t, ht⟩ := h4dvd; omega
        exact_mod_cast this
      have hsq_eq : Real.sqrt Δ.natAbs = (Δ.natAbs.totient : ℝ) + (μ Δ.natAbs : ℝ) := by
        linarith
      have hsq_nonneg : 0 ≤ (Δ.natAbs.totient : ℝ) + (μ Δ.natAbs : ℝ) := by linarith
      have hk_int : 0 ≤ (Δ.natAbs.totient : ℤ) + μ Δ.natAbs := by
        have hcast : ((0 : ℤ) : ℝ) ≤ (((Δ.natAbs.totient : ℤ) + μ Δ.natAbs : ℤ) : ℝ) := by
          push_cast; exact hsq_nonneg
        exact Int.cast_le.mp hcast
      obtain ⟨m, hm_eq⟩ := Int.eq_ofNat_of_zero_le hk_int
      have hsq_m : Real.sqrt Δ.natAbs = (m : ℝ) := by
        rw [hsq_eq]
        have : (((Δ.natAbs.totient : ℤ) + μ Δ.natAbs : ℤ) : ℝ) = ((m : ℤ) : ℝ) :=
          congrArg Int.cast hm_eq
        push_cast at this
        exact this
      have hD_sq : Δ.natAbs = m ^ 2 := by
        have h1 : (Δ.natAbs : ℝ) = ((m ^ 2 : ℕ) : ℝ) := by
          calc (Δ.natAbs : ℝ) = Real.sqrt Δ.natAbs ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
            _ = (m : ℝ) ^ 2 := by rw [hsq_m]
            _ = ((m ^ 2 : ℕ) : ℝ) := by push_cast; ring
        exact Nat.cast_injective h1
      exact not_isSquare_natAbs_of_isFundamentalDiscr_of_one_lt hΔ hΔ1 ⟨m, hD_sq⟩
  · intro hev
    have h2_dvd_Δ : (2 : ℤ) ∣ Δ := even_iff_two_dvd.mp hev
    have h2_dvd_D : 2 ∣ Δ.natAbs := Int.natCast_dvd_natCast.mp (by simpa using h2_dvd_Δ)
    refine ⟨SimpleGraph.Coloring.mk
      (fun v : ZMod Δ.natAbs ↦ (ZMod.castHom h2_dvd_D (ZMod 2) v)) ?_⟩
    intro u v hadj
    rw [paleyGraph_adj] at hadj
    intro heq
    have hsub_zero : ZMod.castHom h2_dvd_D (ZMod 2) (v - u) = 0 := by
      rw [map_sub, heq, sub_self]
    have hnot_unit : ¬ IsUnit (v - u) := by
      intro hu
      have hu2 : IsUnit (ZMod.castHom h2_dvd_D (ZMod 2) (v - u)) := hu.map _
      rw [hsub_zero] at hu2
      exact zero_ne_one (isUnit_zero_iff.mp hu2)
    rw [MulChar.map_nonunit _ hnot_unit] at hadj
    exact zero_ne_one hadj

/-- **Corollary 3.6 (`Colorable 2` form)**: for every positive fundamental discriminant `1 < Δ`,
`paleyGraph Δ hΔ hΔ1` is `2`-colorable if and only if `Δ` is even. -/
theorem paleyGraph_colorable_two_iff_even {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    (paleyGraph Δ hΔ hΔ1).Colorable 2 ↔ Even Δ :=
  paleyGraph_isBipartite_iff_even hΔ hΔ1

end ConnectednessAndBipartiteness

end Papers.arxiv_2212_02005
