module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Sprung, "La matrice de logarithme
   en termes de chiffres $p$-adiques (The logarithm matrix in terms of $p$-adic digits)",
   arXiv:2211.08334, https://arxiv.org/abs/2211.08334. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08334.Defs
public import Papers.arxiv_2211_08334.DistributionMatrix
public import Papers.arxiv_2211_08334.Evaluation
public import Papers.arxiv_2211_08334.GrowthUniqueness
public import Papers.arxiv_2211_08334.LaurentConstants

import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Papers.arxiv_2211_08334.AmiceBounds
import Papers.arxiv_2211_08334.ChromaticProducts

/-!
# The Logarithm Distribution Matrix $\mu_{a_p}$ in Terms of $p$-adic Digits

This module establishes the main results of Florian Sprung's `arXiv:2211.08334` (Sections 1, 2, 4,
and 5):
- ordinary first-column evaluation at $p^k$-th roots of unity (Lemma `\label{evaluation}`) and
  scalar extension invariance of $\mathcal{Log}_{a_p}(1 + T)$ over $\mathbb{Q}_p$;
- Proposition `\label{Proposition}`: root-of-unity sum $\sum_{\zeta \in \mu_{p^n}} \zeta^{-b}
  \mathcal{Log}_{a_p}(\zeta) = p^n Y_0 \cdots Y_{n-1} R_n$ (supersingular and ordinary);
- the logarithm distribution matrix $\mu_{a_p}$ (`logDistributionMatrix`) and its first column
  `logDistributionCol0`, their Amice--Mahler transforms, scalar extensions, and $o(\log_p)$ growth;
- the Main Theorem (`distributions.tex`, Sections 1 and 4): run-length chromatic formula for
  $\mu_{a_p}(b + p^n \mathbb{Z}_p)$, $o(\log_p)$ uniqueness, and Observations 1 and 2 at
  $a_p = 0$.

## Source correspondence

- Section 1 (`arXiv:2211.08334`, p. 1–2, `Théorème` and Observations 1–2).
- Section 2 (`arXiv:2211.08334`, p. 2, Lemma `\label{evaluation}`).
- Section 4 (`arXiv:2211.08334`, p. 3–4, `Théorème` and Proposition `\label{Proposition}`).
-/

public section

open Filter Polynomial Matrix
open scoped Topology

namespace Papers.arxiv_2211_08334

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by revert i; decide

/-! ### Ordinary root-of-unity evaluation and scalar extension invariance -/

section OrdinaryAndScalarExtension

/-- A ring homomorphism preserves Hecke root pairs. -/
theorem IsHeckeRootPair.map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a_p ε α β : R} {n : ℕ} (h : IsHeckeRootPair a_p ε n α β) :
    IsHeckeRootPair (φ a_p) (φ ε) n (φ α) (φ β) := by
  rw [isHeckeRootPair_iff] at h ⊢
  exact ⟨by rw [← map_add, h.1], by rw [← map_mul, h.2, map_mul, map_natCast]⟩

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K]

/-- Ordinary first-column evaluation (Lemma `\label{evaluation}`): when $\|a_p\| = 1$,
$\|\varepsilon\| = 1$, and $\|\beta\| \le \|\alpha\|$, evaluating column 0 of
$\mathcal{Log}_{a_p}(1 + T)$ at $T = \zeta - 1$ for $\zeta^{p^k} = 1$ in a complete extension
$A / K$ yields column 0 of $\mathcal{Log}_{a_p}^{(k)}(\zeta)$. -/
theorem evalAt_logMatrix_col0_ordinary_of_pow_eq_one
    {A : Type*} [NormedField A] [CompleteSpace A] [NormedAlgebra K A]
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ = 1)
    (hβα : ‖β‖ ≤ ‖α‖) {k : ℕ} {ζ : A} (hζ : ζ ^ (p ^ k) = 1) (i : Fin 2) :
    (logMatrix a_p ε α β p i 0).evalAt (ζ - 1) =
      (logMatrixApprox a_p ε α β p k i 0).eval₂ (algebraMap K A) ζ := by
  obtain ⟨hα, _⟩ := norm_roots_of_ordinary h hε ha hβα
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  exact evalAt_logMatrix_col0_of_pow_eq_one h ha.le hε
    (hα.symm ▸ inv_lt_one_of_one_lt₀ hp1) hζ i

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem map_algebraMap_rootMatrix {L : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L]
    [NormedAlgebra K L] {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β)
    (hε : ‖ε‖ = 1) (n : ℕ) :
    (rootMatrix a_p ε α β p n).map (algebraMap K L) =
      rootMatrix (algebraMap K L a_p) (algebraMap K L ε)
        (algebraMap K L α) (algebraMap K L β) p n := by
  have hL := h.map (algebraMap K L)
  have hεL : ‖algebraMap K L ε‖ = 1 := by rw [norm_algebraMap', hε]
  refine Matrix.ext fun i j ↦ ?_
  rcases fin2_cases i with rfl | rfl
  · rw [Matrix.map_apply, rootMatrix_entry_zero h hε, rootMatrix_entry_zero hL hεL]
    rcases fin2_cases j with rfl | rfl <;> simp
  · rw [Matrix.map_apply, rootMatrix_entry_one h hε, rootMatrix_entry_one hL hεL]
    rcases fin2_cases j with rfl | rfl <;> simp

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem map_algebraMap_logMatrixApprox {L : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L]
    [NormedAlgebra K L] {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β)
    (hε : ‖ε‖ = 1) (n : ℕ) :
    (logMatrixApprox a_p ε α β p n).map (Polynomial.map (algebraMap K L)) =
      logMatrixApprox (algebraMap K L a_p) (algebraMap K L ε)
        (algebraMap K L α) (algebraMap K L β) p n := by
  let φ : K[X] →+* L[X] := Polynomial.mapRingHom (algebraMap K L)
  change φ.mapMatrix (logMatrixApprox a_p ε α β p n) = _
  rw [logMatrixApprox_def, logMatrixApprox_def, map_mul, map_list_prod, List.map_map]
  congr 1
  · congr 1
    refine List.map_congr_left fun k _ ↦ Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [φ, RingHom.mapMatrix_apply, Polynomial.map_cyclotomic]
  · refine Matrix.ext fun i j ↦ ?_
    have hR := congrFun (congrFun (map_algebraMap_rootMatrix (L := L) h hε n) i) j
    rw [Matrix.map_apply] at hR
    simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_C]
    rw [hR]

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem map_algebraMap_logMatrixApproxOneAdd {L : Type*} [NormedField L]
    [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L] {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (n : ℕ) (i j : Fin 2) :
    (logMatrixApproxOneAdd a_p ε α β p n i j).map (algebraMap K L) =
      logMatrixApproxOneAdd (algebraMap K L a_p) (algebraMap K L ε)
        (algebraMap K L α) (algebraMap K L β) p n i j := by
  rw [logMatrixApproxOneAdd_apply, logMatrixApproxOneAdd_apply, Polynomial.map_comp]
  have hij := congrFun (congrFun (map_algebraMap_logMatrixApprox (L := L) h hε n) i) j
  simp only [Matrix.map_apply] at hij
  rw [hij]
  simp

private theorem map_algebraMap_logMatrix_col {L : Type*} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (i j : Fin 2) (hlam : (p : ℝ)⁻¹ < ‖![α, β] j‖) :
    (logMatrix a_p ε α β p i j).map (algebraMap K L) =
      logMatrix (algebraMap K L a_p) (algebraMap K L ε)
        (algebraMap K L α) (algebraMap K L β) p i j := by
  have hL := h.map (algebraMap K L)
  have haL : ‖algebraMap K L a_p‖ ≤ 1 := by rwa [norm_algebraMap']
  have hεL : ‖algebraMap K L ε‖ = 1 := by rw [norm_algebraMap', hε]
  have hlamL : (p : ℝ)⁻¹ < ‖![algebraMap K L α, algebraMap K L β] j‖ := by
    rcases fin2_cases j with rfl | rfl <;> simpa [norm_algebraMap'] using hlam
  ext m
  rw [PowerSeries.coeff_map]
  have htK : Tendsto
      (fun n ↦ algebraMap K L ((logMatrixApproxOneAdd a_p ε α β p n i j).coeff m))
      atTop (𝓝 (algebraMap K L ((logMatrix a_p ε α β p i j).coeff m))) := by
    refine ((continuous_algebraMap K L).tendsto _).comp ?_
    rcases fin2_cases j with rfl | rfl
    · exact tendsto_coeff_logMatrixApproxOneAdd_col0 h ha hε hlam i m
    · exact tendsto_coeff_logMatrixApproxOneAdd_col1 h ha hε hlam i m
  have htL : Tendsto
      (fun n ↦ (logMatrixApproxOneAdd (algebraMap K L a_p) (algebraMap K L ε)
        (algebraMap K L α) (algebraMap K L β) p n i j).coeff m)
      atTop (𝓝 ((logMatrix (algebraMap K L a_p) (algebraMap K L ε)
        (algebraMap K L α) (algebraMap K L β) p i j).coeff m)) := by
    rcases fin2_cases j with rfl | rfl
    · exact tendsto_coeff_logMatrixApproxOneAdd_col0 hL haL hεL hlamL i m
    · exact tendsto_coeff_logMatrixApproxOneAdd_col1 hL haL hεL hlamL i m
  have heq : (fun n ↦ algebraMap K L ((logMatrixApproxOneAdd a_p ε α β p n i j).coeff m)) =
      fun n ↦ (logMatrixApproxOneAdd (algebraMap K L a_p) (algebraMap K L ε)
        (algebraMap K L α) (algebraMap K L β) p n i j).coeff m := by
    ext n
    rw [← Polynomial.coeff_map, map_algebraMap_logMatrixApproxOneAdd h hε n i j]
  exact tendsto_nhds_unique (heq ▸ htK) htL

/-- Scalar extension invariance for the first column of `logMatrix` when $p^{-1} < \|\alpha\|$. -/
theorem map_algebraMap_logMatrix_col0 {L : Type*} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (hα : (p : ℝ)⁻¹ < ‖α‖) (i : Fin 2) :
    (logMatrix a_p ε α β p i 0).map (algebraMap K L) =
      logMatrix (algebraMap K L a_p) (algebraMap K L ε)
        (algebraMap K L α) (algebraMap K L β) p i 0 :=
  map_algebraMap_logMatrix_col h ha hε i 0 hα

/-- **Scalar extension invariance of `logMatrix` (supersingular case):** when $\|a_p\| < 1$ and
$\|\varepsilon\| = 1$, every entry of `logMatrix` commutes with `PowerSeries.map (algebraMap K L)`
for any complete ultrametric normed field extension $L / K$ over $\mathbb{Q}_p$. -/
theorem map_algebraMap_logMatrix_supersingular {L : Type*} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ < 1)
    (i j : Fin 2) :
    (logMatrix a_p ε α β p i j).map (algebraMap K L) =
      logMatrix (algebraMap K L a_p) (algebraMap K L ε)
        (algebraMap K L α) (algebraMap K L β) p i j := by
  obtain ⟨_, _, hα, hβ⟩ := norm_roots_of_supersingular h hε ha
  rcases fin2_cases j with rfl | rfl
  · exact map_algebraMap_logMatrix_col h ha.le hε i 0 hα
  · exact map_algebraMap_logMatrix_col h ha.le hε i 1 hβ

end OrdinaryAndScalarExtension

/-! ### Proposition `\label{Proposition}` (`distributions.tex:146-152`) -/

section PropositionSum

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K]

/-- First-column version of Proposition `\label{Proposition}` whenever $p^{-1} < \|\alpha\|$ and
$K$ contains a primitive $p^n$-th root of unity. -/
theorem sum_rootsOfUnity_logMatrix_col0_eq
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (hα : (p : ℝ)⁻¹ < ‖α‖) (b : ℤ_[p]) (n : ℕ)
    (hζ₀ : ∃ ζ₀ : K, IsPrimitiveRoot ζ₀ (p ^ n)) (i : Fin 2) :
    ∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : K),
        ζ ^ (-((PadicInt.toZModPow n b).val : ℤ)) *
          (logMatrix a_p ε α β p i 0).evalAt (ζ - 1) =
      (p : K) ^ n *
        (((padicDigitsList b n).map (chromaticMatrix a_p ε)).prod *
          rootMatrix a_p ε α β p n) i 0 := by
  have hpos : 0 < p ^ n := pow_pos hp.out.pos n
  rw [Finset.sum_congr rfl fun ζ hζS ↦ by
    rw [evalAt_logMatrix_col0_of_pow_eq_one_self h ha hε hα
      ((Polynomial.mem_nthRootsFinset hpos 1).mp hζS) i]]
  have hmat := congrFun
    (congrFun (sum_rootsOfUnity_logMatrixApprox_padicInt a_p ε α β b n hζ₀) i) 0
  simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] using hmat

/-- Ordinary first-column version of Proposition `\label{Proposition}`. -/
theorem sum_rootsOfUnity_logMatrix_ordinary_col0_eq
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ = 1)
    (hβα : ‖β‖ ≤ ‖α‖) (b : ℤ_[p]) (n : ℕ)
    (hζ₀ : ∃ ζ₀ : K, IsPrimitiveRoot ζ₀ (p ^ n)) (i : Fin 2) :
    ∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : K),
        ζ ^ (-((PadicInt.toZModPow n b).val : ℤ)) *
          (logMatrix a_p ε α β p i 0).evalAt (ζ - 1) =
      (p : K) ^ n *
        (((padicDigitsList b n).map (chromaticMatrix a_p ε)).prod *
          rootMatrix a_p ε α β p n) i 0 := by
  obtain ⟨hα, _⟩ := norm_roots_of_ordinary h hε ha hβα
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  exact sum_rootsOfUnity_logMatrix_col0_eq h ha.le hε
    (hα.symm ▸ inv_lt_one_of_one_lt₀ hp1) b n hζ₀ i

/-- **Proposition `\label{Proposition}` (supersingular case, $b \in \mathbb{Z}_p$):**
$\sum_{\zeta \in \mu_{p^n}} \zeta^{-b} \mathcal{Log}_{a_p}(\zeta) = p^n Y_0 \cdots Y_{n-1} R_n$
whenever $K$ contains a primitive $p^n$-th root of unity. -/
theorem sum_rootsOfUnity_logMatrix_eq
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ < 1)
    (b : ℤ_[p]) (n : ℕ) (hζ₀ : ∃ ζ₀ : K, IsPrimitiveRoot ζ₀ (p ^ n)) :
    ∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : K),
        ζ ^ (-((PadicInt.toZModPow n b).val : ℤ)) •
          ((logMatrix a_p ε α β p).map fun F ↦ F.evalAt (ζ - 1)) =
      (p : K) ^ n •
        (((padicDigitsList b n).map (chromaticMatrix a_p ε)).prod *
          rootMatrix a_p ε α β p n) := by
  have hpos : 0 < p ^ n := pow_pos hp.out.pos n
  rw [Finset.sum_congr rfl fun ζ hζS ↦ by
    rw [evalAt_logMatrix_of_pow_eq_one_self h hε ha
      ((Polynomial.mem_nthRootsFinset hpos 1).mp hζS)]]
  exact sum_rootsOfUnity_logMatrixApprox_padicInt a_p ε α β b n hζ₀

/-- **Proposition `\label{Proposition}` for $b < p^n$ (`natDigitsList p b n`).** -/
theorem sum_rootsOfUnity_logMatrix_nat_eq
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ < 1)
    {b n : ℕ} (hb : b < p ^ n) (hζ₀ : ∃ ζ₀ : K, IsPrimitiveRoot ζ₀ (p ^ n)) :
    ∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : K),
        ζ ^ (-(b : ℤ)) • ((logMatrix a_p ε α β p).map fun F ↦ F.evalAt (ζ - 1)) =
      (p : K) ^ n •
        (((natDigitsList p b n).map (chromaticMatrix a_p ε)).prod *
          rootMatrix a_p ε α β p n) := by
  have hpos : 0 < p ^ n := pow_pos hp.out.pos n
  rw [Finset.sum_congr rfl fun ζ hζS ↦ by
    rw [evalAt_logMatrix_of_pow_eq_one_self h hε ha
      ((Polynomial.mem_nthRootsFinset hpos 1).mp hζS)]]
  exact sum_rootsOfUnity_logMatrixApprox a_p ε α β hb hζ₀

omit K in
/-- Specialization of `sum_rootsOfUnity_logMatrix_eq` to $\mathbb{C}_p$. -/
theorem sum_rootsOfUnity_logMatrix_padicComplex_eq
    {a_p ε α β : ℂ_[p]} (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ < 1)
    (b : ℤ_[p]) (n : ℕ) :
    ∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : ℂ_[p]),
        ζ ^ (-((PadicInt.toZModPow n b).val : ℤ)) •
          ((logMatrix a_p ε α β p).map fun F ↦ F.evalAt (ζ - 1)) =
      (p : ℂ_[p]) ^ n •
        (((padicDigitsList b n).map (chromaticMatrix a_p ε)).prod *
          rootMatrix a_p ε α β p n) := by
  have : NeZero ((p ^ n : ℕ) : ℂ_[p]) := ⟨by exact_mod_cast pow_ne_zero n hp.out.ne_zero⟩
  have : HasEnoughRootsOfUnity ℂ_[p] (p ^ n) := IsSepClosed.hasEnoughRootsOfUnity ℂ_[p] (p ^ n)
  exact sum_rootsOfUnity_logMatrix_eq h hε ha b n
    (HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] (p ^ n))

end PropositionSum

/-! ### The logarithm distribution matrix $\mu_{a_p}$ -/

section LogDistributionMatrix

section Defs

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The logarithm distribution matrix $\mu_{a_p}$ whose entrywise Amice--Mahler transform is
$\mathcal{Log}_{a_p}(1 + T)$. -/
noncomputable def logDistributionMatrix (a_p ε α β : K) (p : ℕ) [Fact p.Prime]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [NormedAlgebra ℚ_[p] K] :
    DistributionMatrix p K 2 :=
  Matrix.of fun i j ↦
    TauCeti.LocallyAnalyticDistribution.ofOnOpenDisc p (onOpenDisc_logMatrix a_p ε α β p i j)

/-- Unfolding lemma for `logDistributionMatrix`. -/
theorem logDistributionMatrix_def (a_p ε α β : K) (p : ℕ) [Fact p.Prime]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [NormedAlgebra ℚ_[p] K] :
    logDistributionMatrix a_p ε α β p =
      Matrix.of fun i j ↦
        TauCeti.LocallyAnalyticDistribution.ofOnOpenDisc p
          (onOpenDisc_logMatrix a_p ε α β p i j) := by
  rfl

/-- Entrywise formula for `logDistributionMatrix`. -/
@[simp]
theorem logDistributionMatrix_apply (a_p ε α β : K) (p : ℕ) [Fact p.Prime]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [NormedAlgebra ℚ_[p] K] (i j : Fin 2) :
    logDistributionMatrix a_p ε α β p i j =
      TauCeti.LocallyAnalyticDistribution.ofOnOpenDisc p
        (onOpenDisc_logMatrix a_p ε α β p i j) := by
  rfl

/-- The first column of `logDistributionMatrix`, used in both supersingular and ordinary cases. -/
noncomputable def logDistributionCol0 (a_p ε α β : K) (p : ℕ) [Fact p.Prime]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [NormedAlgebra ℚ_[p] K] (i : Fin 2) :
    TauCeti.LocallyAnalyticDistribution p K :=
  logDistributionMatrix a_p ε α β p i 0

/-- Unfolding lemma for `logDistributionCol0`. -/
theorem logDistributionCol0_def (a_p ε α β : K) (p : ℕ) [Fact p.Prime]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [NormedAlgebra ℚ_[p] K] (i : Fin 2) :
    logDistributionCol0 a_p ε α β p i = logDistributionMatrix a_p ε α β p i 0 := by
  rfl

/-- The entrywise Amice--Mahler transform of `logDistributionMatrix` is `logMatrix`. -/
@[simp]
theorem matrixAmiceTransform_logDistributionMatrix (a_p ε α β : K) (p : ℕ) [Fact p.Prime]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [NormedAlgebra ℚ_[p] K] :
    matrixAmiceTransform (logDistributionMatrix a_p ε α β p) = logMatrix a_p ε α β p := by
  ext i j
  simp

/-- The Amice--Mahler transform of `logDistributionCol0` is the first column of `logMatrix`. -/
@[simp]
theorem amiceTransform_logDistributionCol0 (a_p ε α β : K) (p : ℕ) [Fact p.Prime]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [NormedAlgebra ℚ_[p] K] (i : Fin 2) :
    TauCeti.LocallyAnalyticDistribution.amiceTransform (logDistributionCol0 a_p ε α β p i) =
      logMatrix a_p ε α β p i 0 := by
  rw [logDistributionCol0_def, logDistributionMatrix_apply,
    TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc]

end Defs

section DistributionProperties

variable {p : ℕ} [hp : Fact p.Prime]
  {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K]

/-- Scalar extension of `logDistributionCol0` along $L / K$ when $p^{-1} < \|\alpha\|$. -/
theorem extendDistribution_logDistributionCol0
    (L : Type*) [NontriviallyNormedField L] [Algebra ℤ_[p] L] [IsBoundedSMul ℤ_[p] L]
    [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (hα : (p : ℝ)⁻¹ < ‖α‖) (i : Fin 2) :
    extendDistribution L (logDistributionCol0 a_p ε α β p i) =
      logDistributionCol0 (algebraMap K L a_p) (algebraMap K L ε)
        (algebraMap K L α) (algebraMap K L β) p i := by
  apply TauCeti.LocallyAnalyticDistribution.amiceTransform_injective
  rw [amiceTransform_extendDistribution, amiceTransform_logDistributionCol0,
    amiceTransform_logDistributionCol0]
  exact map_algebraMap_logMatrix_col0 h ha hε hα i

/-- Scalar extension of `logDistributionMatrix` along $L / K$ in the supersingular case. -/
theorem matrixExtendDistribution_logDistributionMatrix
    (L : Type*) [NontriviallyNormedField L] [Algebra ℤ_[p] L] [IsBoundedSMul ℤ_[p] L]
    [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ < 1) :
    matrixExtendDistribution L (logDistributionMatrix a_p ε α β p) =
      logDistributionMatrix (algebraMap K L a_p) (algebraMap K L ε)
        (algebraMap K L α) (algebraMap K L β) p := by
  apply matrixAmiceTransform_injective
  rw [matrixAmiceTransform_matrixExtendDistribution, matrixAmiceTransform_logDistributionMatrix,
    matrixAmiceTransform_logDistributionMatrix]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.map_apply]
  exact map_algebraMap_logMatrix_supersingular (L := L) h hε ha i j

/-- In the supersingular case $\|a_p\| < 1$, every entry of `logDistributionMatrix` has growth order
$o(\log_p)$. -/
theorem isLittleOLogP_logDistributionMatrix {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ < 1) (i j : Fin 2) :
    IsLittleOLogP (logDistributionMatrix a_p ε α β p i j) := by
  rw [isLittleOLogP_iff_tendsto_gaussNorm, logDistributionMatrix_apply,
    TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc]
  exact tendsto_gaussNorm_logMatrix_div_prime_pow_supersingular h hε ha i j

/-- Whenever $p^{-1} < \|\alpha\|$, every entry of `logDistributionCol0` is $o(\log_p)$. -/
theorem isLittleOLogP_logDistributionCol0 {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (hα : (p : ℝ)⁻¹ < ‖α‖) (i : Fin 2) :
    IsLittleOLogP (logDistributionCol0 a_p ε α β p i) := by
  rw [isLittleOLogP_iff_tendsto_gaussNorm, amiceTransform_logDistributionCol0]
  exact tendsto_gaussNorm_logMatrix_div_prime_pow_col0 h ha hε hα i

/-- In the ordinary case $\|a_p\| = 1$, both entries of `logDistributionCol0` are $o(\log_p)$. -/
theorem isLittleOLogP_logDistributionCol0_ordinary {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ = 1) (hβα : ‖β‖ ≤ ‖α‖)
    (i : Fin 2) :
    IsLittleOLogP (logDistributionCol0 a_p ε α β p i) := by
  rw [isLittleOLogP_iff_tendsto_gaussNorm, amiceTransform_logDistributionCol0]
  exact tendsto_gaussNorm_logMatrix_div_prime_pow_ordinary_col0 h hε ha hβα i

end DistributionProperties

end LogDistributionMatrix

/-! ### Main Theorem (`distributions.tex`, Sections 1 and 4) -/

section MainTheorem

private theorem map_ringHom_chromaticMatrix {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (a_p ε : R) (d : ℕ) :
    (chromaticMatrix a_p ε d).map φ = chromaticMatrix (φ a_p) (φ ε) d := by
  by_cases hd : d = 0
  · subst hd
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hd]

variable {p : ℕ} [hp : Fact p.Prime]
  {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K]

omit [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K] in
private theorem map_algebraMap_chromatic_mul_rootMatrix {L : Type*}
    [NormedField L] [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (b : ℤ_[p]) (n : ℕ) :
    (((padicDigitsList b n).map (chromaticMatrix a_p ε)).prod *
        rootMatrix a_p ε α β p n).map (algebraMap K L) =
      ((padicDigitsList b n).map
        (chromaticMatrix (algebraMap K L a_p) (algebraMap K L ε))).prod *
        rootMatrix (algebraMap K L a_p) (algebraMap K L ε)
          (algebraMap K L α) (algebraMap K L β) p n := by
  change (algebraMap K L).mapMatrix
      (((padicDigitsList b n).map (chromaticMatrix a_p ε)).prod * rootMatrix a_p ε α β p n) = _
  rw [map_mul, map_list_prod, List.map_map]
  congr 1
  · congr 1
    exact List.map_congr_left fun d _ ↦ map_ringHom_chromaticMatrix (algebraMap K L) a_p ε d
  · exact map_algebraMap_rootMatrix (L := L) h hε n

private theorem matrixEvalBall_logDistributionMatrix_of_hasRoots
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ < 1)
    (b : ℤ_[p]) (n : ℕ) (hζ₀ : ∃ ζ₀ : K, IsPrimitiveRoot ζ₀ (p ^ n)) :
    matrixEvalBall (logDistributionMatrix a_p ε α β p) b n =
      ((padicDigitsList b n).map (chromaticMatrix a_p ε)).prod *
        rootMatrix a_p ε α β p n := by
  obtain ⟨ζ₀, hζ₀'⟩ := hζ₀
  have hp0 : (p : K) ^ n ≠ 0 := by
    have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ_[p] K).injective
    exact pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [matrixEvalBall_eq_inv_pow_mul_sum_evalAt_amiceTransform _ b hζ₀',
    matrixAmiceTransform_logDistributionMatrix]
  have hpow : ∀ ζ : K, (ζ⁻¹) ^ (PadicInt.toZModPow n b).val =
      ζ ^ (-((PadicInt.toZModPow n b).val : ℤ)) := fun ζ ↦ by
    rw [_root_.zpow_neg, zpow_natCast, inv_pow]
  simp_rw [hpow]
  rw [sum_rootsOfUnity_logMatrix_eq h hε ha b n ⟨ζ₀, hζ₀'⟩, smul_smul, inv_mul_cancel₀ hp0,
    one_smul]

/-- **Main Theorem (chromatic product form, supersingular case):** for any $b \in \mathbb{Z}_p$
and $n \in \mathbb{N}$, when $\|a_p\| < 1$ and $\|\varepsilon\| = 1$,
$\mu_{a_p}(b + p^n \mathbb{Z}_p) = Y_0 Y_1 \cdots Y_{n-1} R_n$. -/
theorem matrixEvalBall_logDistributionMatrix_chromatic
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ < 1)
    (b : ℤ_[p]) (n : ℕ) :
    matrixEvalBall (logDistributionMatrix a_p ε α β p) b n =
      ((padicDigitsList b n).map (chromaticMatrix a_p ε)).prod *
        rootMatrix a_p ε α β p n := by
  let E := CyclotomicField (p ^ n) K
  have hcharK : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ_[p] K).injective
  have hfin : FiniteDimensional K E := IsCyclotomicExtension.finiteDimensional {p ^ n} K E
  let _ : NontriviallyNormedField E := spectralNorm.nontriviallyNormedField K E
  let _ : NormedAlgebra K E := spectralNorm.normedAlgebra K E
  let _ : IsUltrametricDist E := ⟨fun x y z ↦ by
    change spectralNorm K E (x - z) ≤
      max (spectralNorm K E (x - y)) (spectralNorm K E (y - z))
    rw [show x - z = (x - y) + (y - z) by ring]
    exact isNonarchimedean_spectralNorm _ _⟩
  let _ : CompleteSpace E := spectralNorm.completeSpace K E
  let _ : NormedAlgebra ℚ_[p] E :=
    { (inferInstance : Algebra ℚ_[p] E) with
      norm_smul_le := fun r x ↦ by
        rw [← IsScalarTower.algebraMap_smul K r x]
        exact (norm_smul_le (algebraMap ℚ_[p] K r) x).trans_eq (by rw [norm_algebraMap']) }
  let _ : IsBoundedSMul ℤ_[p] E := IsBoundedSMul.of_norm_smul_le fun r x ↦ by
    rw [← IsScalarTower.algebraMap_smul K r x]
    refine (norm_smul_le (algebraMap ℤ_[p] K r) x).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
    rw [Algebra.algebraMap_eq_smul_one]
    simpa using norm_smul_le r (1 : K)
  have hprim : ∃ ζ₀ : E, IsPrimitiveRoot ζ₀ (p ^ n) :=
    @IsCyclotomicExtension.exists_isPrimitiveRoot {p ^ n} K E _ _ _ _
      (p ^ n) rfl (pow_pos hp.out.pos n).ne'
  have hE := h.map (algebraMap K E)
  have hεE : ‖algebraMap K E ε‖ = 1 := by rw [norm_algebraMap', hε]
  have haE : ‖algebraMap K E a_p‖ < 1 := by rwa [norm_algebraMap']
  have hmap := matrixEvalBall_logDistributionMatrix_of_hasRoots hE hεE haE b n hprim
  rw [← matrixExtendDistribution_logDistributionMatrix E h hε ha,
    matrixEvalBall_matrixExtendDistribution,
    ← map_algebraMap_chromatic_mul_rootMatrix (L := E) h hε b n] at hmap
  exact Matrix.map_injective (algebraMap K E).injective hmap

/-- **Main Theorem (`distributions.tex`, Section 4, `Théorème`):** in the supersingular case
$\|a_p\| < 1$, $\|\varepsilon\| = 1$, for every $b \in \mathbb{Z}_p$ and $n \in \mathbb{N}$,
$$\mu_{a_p}(b + p^n \mathbb{Z}_p) = Y^{m_1} Z Y^{m_2} Z \cdots Z Y^{m_l} R_n,$$
where $[m_1, \dots, m_l] = \mathrm{zeroRunLengths}(b_0, \dots, b_{n-1})$. -/
theorem matrixEvalBall_logDistributionMatrix
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ < 1)
    (b : ℤ_[p]) (n : ℕ) :
    matrixEvalBall (logDistributionMatrix a_p ε α β p) b n =
      runLengthMatrixProduct a_p ε (zeroRunLengths (padicDigitsList b n)) *
        rootMatrix a_p ε α β p n := by
  rw [matrixEvalBall_logDistributionMatrix_chromatic h hε ha b n,
    prod_chromaticMatrix_eq_runLengthMatrixProduct]

/-- Specialization of `matrixEvalBall_logDistributionMatrix` to $K = \mathbb{C}_p$. -/
theorem matrixEvalBall_logDistributionMatrix_padicComplex
    {a_p ε α β : ℂ_[p]} (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ < 1)
    (b : ℤ_[p]) (n : ℕ) :
    matrixEvalBall (logDistributionMatrix a_p ε α β p) b n =
      runLengthMatrixProduct a_p ε (zeroRunLengths (padicDigitsList b n)) *
        rootMatrix a_p ε α β p n :=
  matrixEvalBall_logDistributionMatrix h hε ha b n

/-- Specialization of `matrixEvalBall_logDistributionMatrix` to $\varepsilon = 1$
(`distributions.tex`, Section 1, `Théorème`). -/
theorem matrixEvalBall_logDistributionMatrix_one
    {a_p α β : K} (h : IsHeckeRootPair a_p (1 : K) p α β) (ha : ‖a_p‖ < 1)
    (b : ℤ_[p]) (n : ℕ) :
    matrixEvalBall (logDistributionMatrix a_p 1 α β p) b n =
      runLengthMatrixProduct a_p 1 (zeroRunLengths (padicDigitsList b n)) *
        rootMatrix a_p 1 α β p n :=
  matrixEvalBall_logDistributionMatrix h norm_one ha b n

private theorem evalBall_logDistributionCol0_of_hasRoots
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (hα : (p : ℝ)⁻¹ < ‖α‖) (i : Fin 2) (b : ℤ_[p]) (n : ℕ)
    (hζ₀ : ∃ ζ₀ : K, IsPrimitiveRoot ζ₀ (p ^ n)) :
    evalBall (logDistributionCol0 a_p ε α β p i) b n =
      (runLengthMatrixProduct a_p ε (zeroRunLengths (padicDigitsList b n)) *
        rootMatrix a_p ε α β p n) i 0 := by
  obtain ⟨ζ₀, hζ₀'⟩ := hζ₀
  have hp0 : (p : K) ^ n ≠ 0 := by
    have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ_[p] K).injective
    exact pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [evalBall_eq_inv_pow_mul_sum_evalAt_amiceTransform _ b hζ₀',
    amiceTransform_logDistributionCol0]
  have hpow : ∀ ζ : K, (ζ⁻¹) ^ (PadicInt.toZModPow n b).val =
      ζ ^ (-((PadicInt.toZModPow n b).val : ℤ)) := fun ζ ↦ by
    rw [_root_.zpow_neg, zpow_natCast, inv_pow]
  simp_rw [hpow]
  rw [sum_rootsOfUnity_logMatrix_col0_eq h ha hε hα b n ⟨ζ₀, hζ₀'⟩ i, ← mul_assoc,
    inv_mul_cancel₀ hp0, one_mul, prod_chromaticMatrix_eq_runLengthMatrixProduct]

/-- **Main Theorem (ordinary first-column ball evaluation):** when $\|a_p\| = 1$,
$\|\varepsilon\| = 1$, and $\|\beta\| \le \|\alpha\|$, for every $b \in \mathbb{Z}_p$,
$n \in \mathbb{N}$, and $i \in \{0, 1\}$,
$\mu_{a_p, i, 0}(b + p^n \mathbb{Z}_p) = (Y^{m_1} Z \cdots Y^{m_l} R_n)_{i, 0}$. -/
theorem evalBall_logDistributionCol0_ordinary
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ = 1)
    (hβα : ‖β‖ ≤ ‖α‖) (i : Fin 2) (b : ℤ_[p]) (n : ℕ) :
    evalBall (logDistributionCol0 a_p ε α β p i) b n =
      (runLengthMatrixProduct a_p ε (zeroRunLengths (padicDigitsList b n)) *
        rootMatrix a_p ε α β p n) i 0 := by
  obtain ⟨hα, _⟩ := norm_roots_of_ordinary h hε ha hβα
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hα_gt : (p : ℝ)⁻¹ < ‖α‖ := hα.symm ▸ inv_lt_one_of_one_lt₀ hp1
  let E := CyclotomicField (p ^ n) K
  have hcharK : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ_[p] K).injective
  have hfin : FiniteDimensional K E := IsCyclotomicExtension.finiteDimensional {p ^ n} K E
  let _ : NontriviallyNormedField E := spectralNorm.nontriviallyNormedField K E
  let _ : NormedAlgebra K E := spectralNorm.normedAlgebra K E
  let _ : IsUltrametricDist E := ⟨fun x y z ↦ by
    change spectralNorm K E (x - z) ≤
      max (spectralNorm K E (x - y)) (spectralNorm K E (y - z))
    rw [show x - z = (x - y) + (y - z) by ring]
    exact isNonarchimedean_spectralNorm _ _⟩
  let _ : CompleteSpace E := spectralNorm.completeSpace K E
  let _ : NormedAlgebra ℚ_[p] E :=
    { (inferInstance : Algebra ℚ_[p] E) with
      norm_smul_le := fun r x ↦ by
        rw [← IsScalarTower.algebraMap_smul K r x]
        exact (norm_smul_le (algebraMap ℚ_[p] K r) x).trans_eq (by rw [norm_algebraMap']) }
  let _ : IsBoundedSMul ℤ_[p] E := IsBoundedSMul.of_norm_smul_le fun r x ↦ by
    rw [← IsScalarTower.algebraMap_smul K r x]
    refine (norm_smul_le (algebraMap ℤ_[p] K r) x).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
    rw [Algebra.algebraMap_eq_smul_one]
    simpa using norm_smul_le r (1 : K)
  have hprim : ∃ ζ₀ : E, IsPrimitiveRoot ζ₀ (p ^ n) :=
    @IsCyclotomicExtension.exists_isPrimitiveRoot {p ^ n} K E _ _ _ _
      (p ^ n) rfl (pow_pos hp.out.pos n).ne'
  have hE := h.map (algebraMap K E)
  have haE : ‖algebraMap K E a_p‖ ≤ 1 := by rw [norm_algebraMap']; exact ha.le
  have hεE : ‖algebraMap K E ε‖ = 1 := by rw [norm_algebraMap', hε]
  have hαE : (p : ℝ)⁻¹ < ‖algebraMap K E α‖ := by rwa [norm_algebraMap']
  have hE_eq := evalBall_logDistributionCol0_of_hasRoots hE haE hεE hαE i b n hprim
  rw [← extendDistribution_logDistributionCol0 E h ha.le hε hα_gt i,
    evalBall_extendDistribution, ← prod_chromaticMatrix_eq_runLengthMatrixProduct,
    ← map_algebraMap_chromatic_mul_rootMatrix (L := E) h hε b n, Matrix.map_apply] at hE_eq
  rw [← prod_chromaticMatrix_eq_runLengthMatrixProduct]
  exact (algebraMap K E).injective hE_eq

/-- **Uniqueness of $\mu_{a_p}$ (supersingular case):** any $o(\log_p)$ distribution matrix whose
ball evaluations match the chromatic run-length formula equals `logDistributionMatrix`. -/
theorem eq_logDistributionMatrix_of_isLittleOLogP_of_forall_evalBall_eq
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ < 1)
    {μ : DistributionMatrix p K 2}
    (hμ_growth : ∀ i j : Fin 2, IsLittleOLogP (μ i j))
    (hμ_ball : ∀ (n : ℕ) (b : ℤ_[p]),
      matrixEvalBall μ b n =
        runLengthMatrixProduct a_p ε (zeroRunLengths (padicDigitsList b n)) *
          rootMatrix a_p ε α β p n) :
    μ = logDistributionMatrix a_p ε α β p := by
  refine Matrix.ext fun i j ↦ ?_
  refine eq_of_isLittleOLogP_of_forall_evalBall_eq (hμ_growth i j)
    (isLittleOLogP_logDistributionMatrix h hε ha i j) fun n b ↦ ?_
  have h1 := congrFun (congrFun (hμ_ball n b) i) j
  have h2 := congrFun (congrFun (matrixEvalBall_logDistributionMatrix h hε ha b n) i) j
  simp only [matrixEvalBall_apply] at h1 h2
  exact h1.trans h2.symm

/-- **Uniqueness of the first column of $\mu_{a_p}$ (ordinary case):** any $o(\log_p)$
distribution whose ball evaluations match column 0 entry $i$ equals `logDistributionCol0`. -/
theorem eq_logDistributionCol0_of_isLittleOLogP_of_forall_evalBall_eq
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ = 1)
    (hβα : ‖β‖ ≤ ‖α‖) (i : Fin 2)
    {μ : TauCeti.LocallyAnalyticDistribution p K}
    (hμ_growth : IsLittleOLogP μ)
    (hμ_ball : ∀ (n : ℕ) (b : ℤ_[p]),
      evalBall μ b n =
        (runLengthMatrixProduct a_p ε (zeroRunLengths (padicDigitsList b n)) *
          rootMatrix a_p ε α β p n) i 0) :
    μ = logDistributionCol0 a_p ε α β p i :=
  eq_of_isLittleOLogP_of_forall_evalBall_eq hμ_growth
    (isLittleOLogP_logDistributionCol0_ordinary h hε ha hβα i)
    fun n b ↦ (hμ_ball n b).trans (evalBall_logDistributionCol0_ordinary h hε ha hβα i b n).symm

end MainTheorem

/-! ### Observations 1 and 2 on $\mu_{a_p}(b + p^n \mathbb{Z}_p)$ (`distributions.tex:69-73`) -/

section Observations

variable {p : ℕ} [hp : Fact p.Prime]
  {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K]

/-- **Observation 1 (`distributions.tex:71`):** if the first $n$ base-$p$ digits of $b$ contain
two consecutive nonzero digits, then $\mu_{a_p}(b + p^n \mathbb{Z}_p) = 0$. -/
theorem matrixEvalBall_logDistributionMatrix_eq_zero_of_consecutive_nonzero
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ < 1)
    {b : ℤ_[p]} {n : ℕ}
    (hconsec : ∃ i, ∃ _ : i + 1 < n, padicDigit b i ≠ 0 ∧ padicDigit b (i + 1) ≠ 0) :
    matrixEvalBall (logDistributionMatrix a_p ε α β p) b n = 0 := by
  rw [matrixEvalBall_logDistributionMatrix_chromatic h hε ha b n]
  obtain ⟨i, hi, h1, h2⟩ := hconsec
  have hprod : ((padicDigitsList b n).map (chromaticMatrix a_p ε)).prod = 0 := by
    refine prod_chromaticMatrix_eq_zero_of_consecutive_nonzero a_p ε
      ⟨i, (padicDigitsList_length b n).symm ▸ hi, ?_, ?_⟩
    · rw [padicDigitsList_getElem b n i ((padicDigitsList_length b n).symm ▸ (by omega))]
      exact h1
    · rw [padicDigitsList_getElem b n (i + 1) ((padicDigitsList_length b n).symm ▸ hi)]
      exact h2
  rw [hprod, Matrix.zero_mul]

/-- **Observation 1 (ordinary first column, `distributions.tex:71`):** when $\|a_p\| = 1$,
$\|\varepsilon\| = 1$, and $\|\beta\| \le \|\alpha\|$, if the first $n$ base-$p$ digits of $b$
contain two consecutive nonzero digits, then $\mu_{a_p, r, 0}(b + p^n \mathbb{Z}_p) = 0$. -/
theorem evalBall_logDistributionCol0_ordinary_eq_zero_of_consecutive_nonzero
    {a_p ε α β : K} (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ = 1)
    (hβα : ‖β‖ ≤ ‖α‖) (r : Fin 2) {b : ℤ_[p]} {n : ℕ}
    (hconsec : ∃ i, ∃ _ : i + 1 < n, padicDigit b i ≠ 0 ∧ padicDigit b (i + 1) ≠ 0) :
    evalBall (logDistributionCol0 a_p ε α β p r) b n = 0 := by
  rw [evalBall_logDistributionCol0_ordinary h hε ha hβα r b n,
    ← prod_chromaticMatrix_eq_runLengthMatrixProduct]
  obtain ⟨i, hi, h1, h2⟩ := hconsec
  have hprod : ((padicDigitsList b n).map (chromaticMatrix a_p ε)).prod = 0 := by
    refine prod_chromaticMatrix_eq_zero_of_consecutive_nonzero a_p ε
      ⟨i, (padicDigitsList_length b n).symm ▸ hi, ?_, ?_⟩
    · rw [padicDigitsList_getElem b n i ((padicDigitsList_length b n).symm ▸ (by omega))]
      exact h1
    · rw [padicDigitsList_getElem b n (i + 1) ((padicDigitsList_length b n).symm ▸ hi)]
      exact h2
  rw [hprod, Matrix.zero_mul, Matrix.zero_apply]

/-- **Observation 2 (even interior zero gap at $a_p = 0$, `distributions.tex:72`):** when
$a_p = 0$, if any interior zero-run length between two nonzero digits of $(b_0, \dots, b_{n-1})$
is even, then $\mu_0(b + p^n \mathbb{Z}_p) = 0$. -/
theorem matrixEvalBall_logDistributionMatrix_of_ap_zero_eq_zero_of_even_gap
    {ε α β : K} (h : IsHeckeRootPair (0 : K) ε p α β) (hε : ‖ε‖ = 1)
    {b : ℤ_[p]} {n : ℕ}
    (hgap : ∃ m ∈ (zeroRunLengths (padicDigitsList b n)).tail.dropLast, Even m) :
    matrixEvalBall (logDistributionMatrix (0 : K) ε α β p) b n = 0 := by
  rw [matrixEvalBall_logDistributionMatrix_chromatic h hε (by simp) b n,
    prod_chromaticMatrix_eq_zero_of_ap_zero_of_even_gap ε hgap, Matrix.zero_mul]

/-- **Observation 2 (signed rank-one form for odd runs at $a_p = 0$, `distributions.tex:72`):**
when $a_p = 0$, $\varepsilon^2 = 1$, and all non-initial zero runs in $(b_0, \dots, b_{n-1})$ are
odd, $\mu_0(b + p^n \mathbb{Z}_p)$ equals $\begin{pmatrix} 0 & \pm 1 \\ 0 & 0 \end{pmatrix} R_n$
or $\begin{pmatrix} 0 & 0 \\ 0 & \pm 1 \end{pmatrix} R_n$. -/
theorem matrixEvalBall_logDistributionMatrix_of_ap_zero_of_odd_runs
    {ε α β : K} (h : IsHeckeRootPair (0 : K) ε p α β) (hε : ε ^ 2 = 1)
    {b : ℤ_[p]} {n : ℕ} {m₁ : ℕ} {ms : List ℕ}
    (hruns : zeroRunLengths (padicDigitsList b n) = m₁ :: ms) (hms : ms ≠ [])
    (hodd : ∀ m ∈ ms, Odd m) :
    ∃ s : K, (s = 1 ∨ s = -1) ∧
      (matrixEvalBall (logDistributionMatrix (0 : K) ε α β p) b n =
          Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then s else 0) *
            rootMatrix (0 : K) ε α β p n ∨
        matrixEvalBall (logDistributionMatrix (0 : K) ε α β p) b n =
          Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then s else 0) *
            rootMatrix (0 : K) ε α β p n) := by
  have hε_norm : ‖ε‖ = 1 := by
    have hsq : ‖ε‖ ^ 2 = 1 := by rw [← norm_pow, hε, norm_one]
    nlinarith [norm_nonneg ε]
  rw [matrixEvalBall_logDistributionMatrix_chromatic h hε_norm (by simp) b n]
  obtain ⟨s, hs, hor⟩ := prod_chromaticMatrix_of_ap_zero_of_odd_runs hε hruns hms hodd
  refine ⟨s, hs, ?_⟩
  rcases hor with h01 | h11
  · left; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [h01]
  · right; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [h11]

/-- **Observation 2 (parity characterization at $a_p = 0$, `distributions.tex:72`):** when
$a_p = 0$ and $\|\varepsilon\| = 1$, $\mu_0(b + p^n \mathbb{Z}_p) \neq 0$ if and only if either all
odd-indexed digits $b_i$ ($i < n$) vanish or all even-indexed digits $b_i$ ($i < n$) vanish. -/
theorem matrixEvalBall_logDistributionMatrix_of_ap_zero_ne_zero_iff
    {ε α β : K} (h : IsHeckeRootPair (0 : K) ε p α β) (hε : ‖ε‖ = 1)
    (b : ℤ_[p]) (n : ℕ) :
    matrixEvalBall (logDistributionMatrix (0 : K) ε α β p) b n ≠ 0 ↔
      (∀ i < n, Odd i → padicDigit b i = 0) ∨
        (∀ i < n, Even i → padicDigit b i = 0) := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ_[p] K).injective
  have hεp : ε * (p : K) ≠ 0 := mul_prime_ne_zero (p := p) hε
  rw [matrixEvalBall_logDistributionMatrix_chromatic h hε (by simp) b n,
    h.prod_chromaticMatrix_mul_rootMatrix_of_ap_zero_ne_zero_iff n hεp (padicDigitsList b n)]
  simp only [padicDigitsList_length]
  refine or_congr
    ⟨fun H i hi ho ↦ (padicDigitsList_getElem b n i ((padicDigitsList_length b n).symm ▸ hi)) ▸
      H i hi ho,
     fun H i hi ho ↦ by
      rw [padicDigitsList_getElem b n i ((padicDigitsList_length b n).symm ▸ hi)]
      exact H i hi ho⟩
    ⟨fun H i hi he ↦ (padicDigitsList_getElem b n i ((padicDigitsList_length b n).symm ▸ hi)) ▸
      H i hi he,
     fun H i hi he ↦ by
      rw [padicDigitsList_getElem b n i ((padicDigitsList_length b n).symm ▸ hi)]
      exact H i hi he⟩

end Observations

end Papers.arxiv_2211_08334

end
