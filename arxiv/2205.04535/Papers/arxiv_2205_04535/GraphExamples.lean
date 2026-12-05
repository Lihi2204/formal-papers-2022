module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramis Movassagh, Mario Szegedy, Guanyang
   Wang, "Repeated averages on graphs", arXiv:2205.04535, https://arxiv.org/abs/2205.04535, DOI:
   https://doi.org/10.1214/24-aap2050. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04535.BinaryTreeExample
public import Papers.arxiv_2205_04535.SpectralBounds
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Repeated Averages on Graphs: Complete, Cycle, Star, and Binary Tree `L²` Examples

Formalization of the `L²` and `L² → L¹` convergence rates and mixing time bounds for complete
graphs `K_n`, cycle graphs `C_n`, star graphs `S_{n-1}`, and the `L²` convergence rate of
balanced full binary trees `B_n` from Movassagh–Szegedy–Wang (`arXiv:2205.04535`), Section 3.1 /
Table 2 (`eg: complete, L2`, `fig:C_5`, `eg: star, L2`, `eg: binary tree, L2`) and Section 3.3 /
Table 3 (`eg: complete, t12`, `eg: cycle, t12`, `eg: star, t12`), using the sharp integer ceiling
`⌈·⌉₊` on mixing-time upper bounds.
-/

namespace Papers.arxiv_2205_04535

open scoped BigOperators Matrix

public section

/-! ### Complete graph `K_n = (⊤ : SimpleGraph (Fin n))` (`n ≥ 2`) -/

/-- Edge count of the complete graph `K_n`: `|E(K_n)| = n(n - 1) / 2`. -/
theorem card_edgeFinset_top_fin (n : ℕ) :
    ((⊤ : SimpleGraph (Fin n)).edgeFinset.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hdeg_sum := (⊤ : SimpleGraph (Fin n)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := by
    intro v; simp
  simp_rw [hdeg, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hdeg_sum
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hdeg_sum; simp [hdeg_sum]
  · have hcast : ((n * (n - 1) : ℕ) : ℝ) = (2 * (⊤ : SimpleGraph (Fin n)).edgeFinset.card : ℕ) := by
      exact_mod_cast hdeg_sum
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat] at hcast
    linarith

/-- Laplacian action of `K_n`: `(L(K_n) u)_x = n u_x - ∑_y u_y`. -/
lemma lapMatrix_top_mulVec_apply (n : ℕ) (u : Fin n → ℝ) (x : Fin n) :
    ((⊤ : SimpleGraph (Fin n)).lapMatrix ℝ *ᵥ u) x = (n : ℝ) * u x - ∑ y : Fin n, u y := by
  rw [SimpleGraph.lapMatrix_mulVec_apply]
  have hdeg : ((⊤ : SimpleGraph (Fin n)).degree x : ℝ) = (n : ℝ) - 1 := by
    have hx : (⊤ : SimpleGraph (Fin n)).degree x = n - 1 := by simp
    have hpos : 1 ≤ n := Fin.pos x
    rw [hx, Nat.cast_sub hpos, Nat.cast_one]
  have hnb : (⊤ : SimpleGraph (Fin n)).neighborFinset x = Finset.univ.erase x := by
    ext y; simp [ne_comm]
  rw [hdeg, hnb, Finset.sum_erase_eq_sub (Finset.mem_univ x)]
  ring

/-- Algebraic connectivity of `K_n` (`n ≥ 2`): `λ₂(K_n) = n`. -/
theorem algebraicConnectivity_top_fin {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).algebraicConnectivity = (n : ℝ) := by
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hle : (⊤ : SimpleGraph (Fin n)).algebraicConnectivity ≤ (n : ℝ) := by
    let u : Fin n → ℝ := stdBasis ⟨0, by omega⟩ - stdBasis ⟨1, by omega⟩
    have hu_ne : u ≠ 0 := by
      intro h0
      have h := congr_fun h0 ⟨0, by omega⟩
      simp [u, Fin.ext_iff] at h
    have hu_sum : ∑ x : Fin n, u x = 0 := by
      simp [u, Finset.sum_sub_distrib, stdBasis_apply]
    have hu_eig : (⊤ : SimpleGraph (Fin n)).lapMatrix ℝ *ᵥ u = (n : ℝ) • u := by
      funext x
      rw [lapMatrix_top_mulVec_apply, hu_sum, sub_zero, Pi.smul_apply, smul_eq_mul]
    exact SimpleGraph.algebraicConnectivity_le_of_eigenvector (⊤ : SimpleGraph (Fin n))
      hu_ne hu_sum hu_eig
  have hge : (n : ℝ) ≤ (⊤ : SimpleGraph (Fin n)).algebraicConnectivity := by
    rw [SimpleGraph.algebraicConnectivity_eq_sInf_lapMatrix]
    obtain ⟨u₀, hu₀_sq, hu₀_sum, hu₀_eig⟩ :=
      SimpleGraph.exists_unit_eigenvector_algebraicConnectivity (⊤ : SimpleGraph (Fin n))
    refine le_csInf ⟨(⊤ : SimpleGraph (Fin n)).algebraicConnectivity, u₀, hu₀_sq, hu₀_sum, ?_⟩ ?_
    · rw [hu₀_eig, dotProduct_smul, smul_eq_mul]
      have hdot : u₀ ⬝ᵥ u₀ = 1 := by simpa [dotProduct, sq] using hu₀_sq
      rw [hdot, mul_one]
    · rintro r ⟨u, hu_sq, hu_sum, rfl⟩
      have heig : (⊤ : SimpleGraph (Fin n)).lapMatrix ℝ *ᵥ u = (n : ℝ) • u := by
        funext x
        rw [lapMatrix_top_mulVec_apply, hu_sum, sub_zero, Pi.smul_apply, smul_eq_mul]
      rw [heig, dotProduct_smul, smul_eq_mul]
      have hdot : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu_sq
      rw [hdot, mul_one]
  exact le_antisymm hle hge

/-- Spectral mixing parameter of `K_n` (`n ≥ 2`): `γ(K_n) = (n - 1) / 2`. -/
theorem gammaParam_top_fin {n : ℕ} (hn : 2 ≤ n) :
    gammaParam (⊤ : SimpleGraph (Fin n)) = ((n : ℝ) - 1) / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [gammaParam_def, card_edgeFinset_top_fin, algebraicConnectivity_top_fin hn]
  field_simp [hn_pos.ne']

/-- Example `eg: complete, L2`: `L²` convergence rate `(1 - 1 / (n - 1))^t` to
`(1 - 1 / (n - 1))^{t/2}` on `K_n` (`n ≥ 2`). -/
theorem complete_L2_convergence {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    let hE := edgeFinset_nonempty_of_connected (SimpleGraph.connected_top :
      (⊤ : SimpleGraph (Fin n)).Connected)
    (∀ v₀ : Fin n → ℝ,
      Real.sqrt (avgExpect (⊤ : SimpleGraph (Fin n)) hE
        (fun ω ↦ l2NormSq (avgWalk (⊤ : SimpleGraph (Fin n)) v₀ t ω - vecMean v₀))) ≤
        (1 - ((n : ℝ) - 1)⁻¹) ^ ((t : ℝ) / 2) * l2Norm (vecMean v₀ - v₀)) ∧
    (1 - ((n : ℝ) - 1)⁻¹) ^ t ≤
      sSup {r : ℝ | ∃ v₀ : Fin n → ℝ, l2Norm v₀ = 1 ∧
        r = Real.sqrt (avgExpect (⊤ : SimpleGraph (Fin n)) hE
          (fun ω ↦ l2NormSq (avgWalk (⊤ : SimpleGraph (Fin n)) v₀ t ω - vecMean v₀)))} := by
  intro _ hE
  have hn_sub : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hrate : (2 * gammaParam (⊤ : SimpleGraph (Fin n)))⁻¹ = ((n : ℝ) - 1)⁻¹ := by
    rw [gammaParam_top_fin hn]; field_simp [hn_sub]
  refine ⟨fun v₀ ↦ ?_, ?_⟩
  · have h := l2_convergence_upper (SimpleGraph.connected_top :
      (⊤ : SimpleGraph (Fin n)).Connected) hE v₀ t
    rwa [hrate] at h
  · have h := l2_convergence_lower (SimpleGraph.connected_top :
      (⊤ : SimpleGraph (Fin n)).Connected) hE t
    rwa [hrate] at h

/-- Example `eg: complete, L2` / Table 2: `(n - 2) log(ε⁻¹) ≤ t_{ε, 2}(K_n) ≤ ⌈(2n - 2) log(ε⁻¹)⌉₊`
for `n ≥ 2` and `ε > 0`. -/
theorem complete_L2_mixing {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    let hE := edgeFinset_nonempty_of_connected (SimpleGraph.connected_top :
      (⊤ : SimpleGraph (Fin n)).Connected)
    ((n : ℝ) - 2) * Real.log ε⁻¹ ≤ (mixingTimeL2 (⊤ : SimpleGraph (Fin n)) hE ε : ℝ) ∧
      mixingTimeL2 (⊤ : SimpleGraph (Fin n)) hE ε ≤ ⌈(2 * (n : ℝ) - 2) * Real.log ε⁻¹⌉₊ := by
  intro _ hE
  obtain ⟨hl, hu⟩ := mixingTimeL2_bounds
    (SimpleGraph.connected_top : (⊤ : SimpleGraph (Fin n)).Connected) hE hε
  rw [gammaParam_top_fin hn] at hl hu
  have h1 : 2 * (((n : ℝ) - 1) / 2) - 1 = (n : ℝ) - 2 := by ring
  have h2 : 4 * (((n : ℝ) - 1) / 2) = 2 * (n : ℝ) - 2 := by ring
  rw [h1] at hl; rw [h2] at hu
  exact ⟨hl, hu⟩

/-- Balanced unit Fiedler eigenvector on `K_n`: `±1 / √(2 ⌊n/2⌋)` on two disjoint blocks of size
`⌊n/2⌋` and `0` on the remaining coordinate (if `n` is odd). -/
noncomputable def completeFiedlerVec (n : ℕ) (i : Fin n) : ℝ :=
  if i.val < n / 2 then 1 / Real.sqrt (2 * (n / 2 : ℕ) : ℝ)
  else if i.val < 2 * (n / 2) then -(1 / Real.sqrt (2 * (n / 2 : ℕ) : ℝ))
  else 0

private lemma completeFiedlerVec_props {n : ℕ} (hn : 2 ≤ n) :
    (∑ i : Fin n, completeFiedlerVec n i = 0) ∧
    l2Norm (completeFiedlerVec n) = 1 ∧
    IsDelocalized (completeFiedlerVec n) (Real.sqrt (((n : ℝ) - 1) / (n : ℝ))) := by
  set k : ℕ := n / 2
  have hk_pos : 0 < k := by omega
  have h2k_le : 2 * k ≤ n := by omega
  have hn_le_2k1 : n ≤ 2 * k + 1 := by omega
  set c : ℝ := 1 / Real.sqrt (2 * (k : ℝ))
  have hc_pos : 0 < c := by positivity
  have hsum : ∑ i : Fin n, completeFiedlerVec n i = 0 := by
    simp only [completeFiedlerVec]
    rw [Fin.sum_univ_eq_sum_range fun j ↦
      if j < k then c else if j < 2 * k then -c else 0]
    have hsplit : Finset.range n =
        Finset.Ico 0 k ∪ Finset.Ico k (2 * k) ∪ Finset.Ico (2 * k) n := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd1 : Disjoint (Finset.Ico 0 k) (Finset.Ico k (2 * k)) :=
      Finset.Ico_disjoint_Ico_consecutive 0 k (2 * k)
    have hd2 : Disjoint (Finset.Ico 0 k ∪ Finset.Ico k (2 * k)) (Finset.Ico (2 * k) n) := by
      rw [Finset.Ico_union_Ico_eq_Ico (Nat.zero_le k) (by omega)]
      exact Finset.Ico_disjoint_Ico_consecutive 0 (2 * k) n
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1]
    have s1 : ∑ j ∈ Finset.Ico 0 k, (if j < k then c else if j < 2 * k then -c else 0) =
        (k : ℝ) * c := by
      have : ∀ j ∈ Finset.Ico 0 k, (if j < k then c else if j < 2 * k then -c else 0) = c := by
        intro j hj; rw [Finset.mem_Ico] at hj; simp [hj.2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
    have s2 : ∑ j ∈ Finset.Ico k (2 * k),
        (if j < k then c else if j < 2 * k then -c else 0) = -(k : ℝ) * c := by
      have : ∀ j ∈ Finset.Ico k (2 * k),
          (if j < k then c else if j < 2 * k then -c else 0) = -c := by
        intro j hj; rw [Finset.mem_Ico] at hj; simp [not_lt.mpr hj.1, hj.2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico,
        show 2 * k - k = k by omega, nsmul_eq_mul]
      ring
    have s3 : ∑ j ∈ Finset.Ico (2 * k) n,
        (if j < k then c else if j < 2 * k then -c else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj; simp [not_lt.mpr (by omega : k ≤ j), not_lt.mpr hj.1]
    rw [s1, s2, s3]; ring
  have hsq : l2NormSq (completeFiedlerVec n) = 1 := by
    rw [l2NormSq_def]
    simp only [completeFiedlerVec]
    rw [Fin.sum_univ_eq_sum_range fun j ↦
      (if j < k then c else if j < 2 * k then -c else 0) ^ 2]
    have hterm : ∀ j : ℕ,
        (if j < k then c else if j < 2 * k then -c else 0) ^ 2 =
          if j < 2 * k then c ^ 2 else 0 := by
      intro j
      by_cases h1 : j < k
      · simp [h1, show j < 2 * k by omega]
      · by_cases h2 : j < 2 * k
        · simp [h1, h2]
        · simp [h1, h2]
    simp_rw [hterm, ← Finset.sum_filter]
    have hfil : (Finset.range n).filter (fun j ↦ j < 2 * k) = Finset.range (2 * k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfil, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hc2 : c ^ 2 = (2 * (k : ℝ))⁻¹ := by
      dsimp only [c]; rw [one_div, inv_pow, Real.sq_sqrt (by positivity)]
    rw [hc2, Nat.cast_mul, Nat.cast_ofNat]
    have hk_ne : 2 * (k : ℝ) ≠ 0 := by positivity
    field_simp [hk_ne]
  have hl2 : l2Norm (completeFiedlerVec n) = 1 := by
    rw [l2Norm_def, hsq, Real.sqrt_one]
  have hl1 : l1Norm (completeFiedlerVec n) = Real.sqrt (2 * (k : ℝ)) := by
    rw [l1Norm_def]
    simp only [completeFiedlerVec]
    rw [Fin.sum_univ_eq_sum_range fun j ↦
      |if j < k then c else if j < 2 * k then -c else 0|]
    have hterm : ∀ j : ℕ,
        |if j < k then c else if j < 2 * k then -c else 0| = if j < 2 * k then c else 0 := by
      intro j
      by_cases h1 : j < k
      · simp [h1, show j < 2 * k by omega, abs_of_pos hc_pos]
      · by_cases h2 : j < 2 * k
        · simp [h1, h2, abs_of_pos hc_pos]
        · simp [h1, h2]
    simp_rw [hterm, ← Finset.sum_filter]
    have hfil : (Finset.range n).filter (fun j ↦ j < 2 * k) = Finset.range (2 * k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfil, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    dsimp only [c]
    have hsqrt_ne : Real.sqrt (2 * (k : ℝ)) ≠ 0 := by positivity
    calc 2 * (k : ℝ) * (1 / Real.sqrt (2 * (k : ℝ)))
        = Real.sqrt (2 * (k : ℝ)) ^ 2 / Real.sqrt (2 * (k : ℝ)) := by
          rw [Real.sq_sqrt (by positivity), one_div, div_eq_mul_inv]
      _ = Real.sqrt (2 * (k : ℝ)) := by field_simp [hsqrt_ne]
  have hdeloc : IsDelocalized (completeFiedlerVec n) (Real.sqrt (((n : ℝ) - 1) / (n : ℝ))) := by
    rw [isDelocalized_def, hl2, mul_one, hl1, Fintype.card_fin]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnm1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hprod : Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) * Real.sqrt (n : ℝ) =
        Real.sqrt ((n : ℝ) - 1) := by
      rw [← Real.sqrt_mul (div_nonneg hnm1_nn hn_pos.le), div_mul_cancel₀ _ hn_pos.ne']
    rw [hprod]
    refine Real.sqrt_le_sqrt ?_
    have hnat : n - 1 ≤ 2 * k := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
  exact ⟨hsum, hl2, hdeloc⟩

/-- Example `eg: complete, t12` / Table 3:
`((n - 2) / 2) log((n - 1) ε⁻²) ≤ t_{ε, 2 → 1}(K_n) ≤ ⌈(n - 1) log(n ε⁻²)⌉₊` for `n ≥ 2` and
`ε > 0`. -/
theorem complete_L21_mixing {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    let hE := edgeFinset_nonempty_of_connected (SimpleGraph.connected_top :
      (⊤ : SimpleGraph (Fin n)).Connected)
    (((n : ℝ) - 2) / 2) * Real.log (((n : ℝ) - 1) * ε⁻¹ ^ 2) ≤
        (mixingTimeL21 (⊤ : SimpleGraph (Fin n)) hE ε : ℝ) ∧
      mixingTimeL21 (⊤ : SimpleGraph (Fin n)) hE ε ≤
        ⌈((n : ℝ) - 1) * Real.log ((n : ℝ) * ε⁻¹ ^ 2)⌉₊ := by
  intro _ hE
  obtain ⟨hsum, hl2, hdeloc⟩ := completeFiedlerVec_props hn
  have heig : (⊤ : SimpleGraph (Fin n)).lapMatrix ℝ *ᵥ completeFiedlerVec n =
      (⊤ : SimpleGraph (Fin n)).algebraicConnectivity • completeFiedlerVec n := by
    rw [algebraicConnectivity_top_fin hn]
    funext x
    rw [lapMatrix_top_mulVec_apply, hsum, sub_zero, Pi.smul_apply, smul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hδ : 0 < Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) := by positivity
  obtain ⟨hl, hu⟩ := mixingTimeL21_bounds_delocalized
    (SimpleGraph.connected_top : (⊤ : SimpleGraph (Fin n)).Connected) hE hl2 heig hδ hdeloc hε
  rw [gammaParam_top_fin hn, Fintype.card_fin] at hl hu
  have harg1 : Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) * Real.sqrt (n : ℝ) * ε⁻¹ =
      Real.sqrt (((n : ℝ) - 1) * ε⁻¹ ^ 2) := by
    rw [← Real.sqrt_mul (div_nonneg hnm1_pos.le hn_pos.le), div_mul_cancel₀ _ hn_pos.ne',
      Real.sqrt_mul hnm1_pos.le, Real.sqrt_sq (inv_nonneg.mpr hε.le)]
  have hlog1 : Real.log (Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) * Real.sqrt (n : ℝ) * ε⁻¹) =
      (1 / 2 : ℝ) * Real.log (((n : ℝ) - 1) * ε⁻¹ ^ 2) := by
    rw [harg1, Real.log_sqrt (by positivity)]; ring
  have harg2 : Real.sqrt (n : ℝ) * ε⁻¹ = Real.sqrt ((n : ℝ) * ε⁻¹ ^ 2) := by
    rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq (inv_nonneg.mpr hε.le)]
  have hlog2 : Real.log (Real.sqrt (n : ℝ) * ε⁻¹) =
      (1 / 2 : ℝ) * Real.log ((n : ℝ) * ε⁻¹ ^ 2) := by
    rw [harg2, Real.log_sqrt (by positivity)]; ring
  rw [hlog1] at hl; rw [hlog2] at hu
  have hl' : (2 * (((n : ℝ) - 1) / 2) - 1) * ((1 / 2 : ℝ) * Real.log (((n : ℝ) - 1) * ε⁻¹ ^ 2)) =
      (((n : ℝ) - 2) / 2) * Real.log (((n : ℝ) - 1) * ε⁻¹ ^ 2) := by ring
  have hu' : 4 * (((n : ℝ) - 1) / 2) * ((1 / 2 : ℝ) * Real.log ((n : ℝ) * ε⁻¹ ^ 2)) =
      ((n : ℝ) - 1) * Real.log ((n : ℝ) * ε⁻¹ ^ 2) := by ring
  rw [hl'] at hl; rw [hu'] at hu
  exact ⟨hl, hu⟩

/-! ### Cycle graph `C_n = SimpleGraph.cycleGraph n` (`n ≥ 3`) -/

/-- Edge count of the cycle graph `C_n` (`n ≥ 3`): `|E(C_n)| = n`. -/
theorem card_edgeFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ((SimpleGraph.cycleGraph n).edgeFinset.card : ℝ) = (n : ℝ) := by
  have hdeg_sum := (SimpleGraph.cycleGraph n).sum_degrees_eq_twice_card_edges
  have hreg := SimpleGraph.isRegularOfDegree_cycleGraph hn
  have hdeg : ∀ v : Fin n, (SimpleGraph.cycleGraph n).degree v = 2 := fun v ↦ hreg v
  simp_rw [hdeg, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hdeg_sum
  have hcast : ((n * 2 : ℕ) : ℝ) = (2 * (SimpleGraph.cycleGraph n).edgeFinset.card : ℕ) := by
    exact_mod_cast hdeg_sum
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] at hcast
  linarith

/-- Exact spectral parameter of `C_n` (`n ≥ 3`): `γ(C_n) = n / (2 - 2 cos(2π / n))`. -/
theorem gammaParam_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    gammaParam (SimpleGraph.cycleGraph n) =
      (n : ℝ) / (2 - 2 * Real.cos (2 * Real.pi / (n : ℝ))) := by
  rw [gammaParam_def, card_edgeFinset_cycleGraph hn,
    SimpleGraph.algebraicConnectivity_cycleGraph hn]

/-- Explicit `Θ(n³)` sandwich on `γ(C_n)` for all `n ≥ 3`:
`n³ / (4 π²) ≤ γ(C_n) ≤ n³ / 16`. -/
theorem gammaParam_cycleGraph_bounds {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) ^ 3 / (4 * Real.pi ^ 2) ≤ gammaParam (SimpleGraph.cycleGraph n) ∧
      gammaParam (SimpleGraph.cycleGraph n) ≤ (n : ℝ) ^ 3 / 16 := by
  rw [gammaParam_cycleGraph hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set x : ℝ := Real.pi / (n : ℝ)
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ Real.pi / 2 := by
    dsimp only [x]
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    nlinarith [Real.pi_pos]
  have hsin_le : Real.sin x ≤ x := Real.sin_le hx_pos.le
  have hsin_ge : 2 / (n : ℝ) ≤ Real.sin x := by
    have hmul := Real.mul_le_sin hx_pos.le hx_le
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsimp : 2 / Real.pi * x = 2 / (n : ℝ) := by
      dsimp only [x]; field_simp [hpi_ne, hn_pos.ne']
    rwa [hsimp] at hmul
  have hsin_pos : 0 < Real.sin x := lt_of_lt_of_le (by positivity) hsin_ge
  have hden_eq : 2 - 2 * Real.cos (2 * Real.pi / (n : ℝ)) = 4 * Real.sin x ^ 2 := by
    have h2x : 2 * Real.pi / (n : ℝ) = 2 * x := by dsimp only [x]; ring
    rw [h2x, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq x]
  have hden_pos : 0 < 4 * Real.sin x ^ 2 := by positivity
  rw [hden_eq]
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) hden_pos]
    have hsq : Real.sin x ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hsin_pos.le hsin_le 2
    have hmul : (n : ℝ) ^ 3 * (4 * Real.sin x ^ 2) ≤ (n : ℝ) ^ 3 * (4 * x ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)
    have hident : (n : ℝ) ^ 3 * (4 * x ^ 2) = (n : ℝ) * (4 * Real.pi ^ 2) := by
      dsimp only [x]; field_simp [hn_pos.ne']
    linarith
  · rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have hsq : (2 / (n : ℝ)) ^ 2 ≤ Real.sin x ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin_ge 2
    have hmul : (n : ℝ) ^ 3 * (4 * (2 / (n : ℝ)) ^ 2) ≤ (n : ℝ) ^ 3 * (4 * Real.sin x ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)
    have hident : (n : ℝ) ^ 3 * (4 * (2 / (n : ℝ)) ^ 2) = (n : ℝ) * 16 := by
      field_simp [hn_pos.ne']; ring
    linarith

theorem _root_.SimpleGraph.connected_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).Connected := by
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [← SimpleGraph.algebraicConnectivity_pos_iff_connected,
    SimpleGraph.algebraicConnectivity_cycleGraph hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set x : ℝ := Real.pi / (n : ℝ)
  have hx_pos : 0 < x := by positivity
  have hx_lt_pi : x < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n))
  have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx_pos hx_lt_pi
  have hden_eq : 2 - 2 * Real.cos (2 * Real.pi / (n : ℝ)) = 4 * Real.sin x ^ 2 := by
    have h2x : 2 * Real.pi / (n : ℝ) = 2 * x := by dsimp only [x]; ring
    rw [h2x, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq x]
  rw [hden_eq]
  positivity

/-- Example `fig:C_5` / `eg: cycle, L2` / Table 2: explicit `Θ(n³) log(ε⁻¹)` bounds on
`t_{ε, 2}(C_n)` for `n ≥ 3` and `0 < ε < 1`. -/
theorem cycle_L2_mixing {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    let hE := edgeFinset_nonempty_of_connected (SimpleGraph.connected_cycleGraph (by omega))
    ((n : ℝ) ^ 3 / (2 * Real.pi ^ 2) - 1) * Real.log ε⁻¹ ≤
        (mixingTimeL2 (SimpleGraph.cycleGraph n) hE ε : ℝ) ∧
      mixingTimeL2 (SimpleGraph.cycleGraph n) hE ε ≤
        ⌈((n : ℝ) ^ 3 / 4) * Real.log ε⁻¹⌉₊ := by
  intro _ hE
  obtain ⟨hl, hu⟩ := mixingTimeL2_bounds (SimpleGraph.connected_cycleGraph (by omega)) hE hε
  obtain ⟨hgl, hgu⟩ := gammaParam_cycleGraph_bounds hn
  have hlog_pos : 0 < Real.log ε⁻¹ := Real.log_pos (one_lt_inv₀ hε |>.mpr hε1)
  refine ⟨?_, hu.trans (Nat.ceil_mono ?_)⟩
  · have hcoef : (n : ℝ) ^ 3 / (2 * Real.pi ^ 2) - 1 ≤
        2 * gammaParam (SimpleGraph.cycleGraph n) - 1 := by
      have : 2 * ((n : ℝ) ^ 3 / (4 * Real.pi ^ 2)) = (n : ℝ) ^ 3 / (2 * Real.pi ^ 2) := by ring
      linarith
    exact (mul_le_mul_of_nonneg_right hcoef hlog_pos.le).trans hl
  · have hcoef : 4 * gammaParam (SimpleGraph.cycleGraph n) ≤ (n : ℝ) ^ 3 / 4 := by
      have : 4 * ((n : ℝ) ^ 3 / 16) = (n : ℝ) ^ 3 / 4 := by ring
      linarith
    exact mul_le_mul_of_nonneg_right hcoef hlog_pos.le

/-- Normalized Fiedler cosine mode `u₂ = √(2 / n) · cos(2π k / n)` on `C_n`. -/
noncomputable def cycleFiedlerVec (n : ℕ) : Fin n → ℝ :=
  Real.sqrt (2 / (n : ℝ)) • SimpleGraph.cycleCosVec n 1

private lemma cycleFiedlerVec_props {n : ℕ} (hn : 3 ≤ n) :
    l2Norm (cycleFiedlerVec n) = 1 ∧
    (SimpleGraph.cycleGraph n).lapMatrix ℝ *ᵥ cycleFiedlerVec n =
      (SimpleGraph.cycleGraph n).algebraicConnectivity • cycleFiedlerVec n ∧
    IsDelocalized (cycleFiedlerVec n) (1 / Real.sqrt 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdot : SimpleGraph.cycleCosVec n 1 ⬝ᵥ SimpleGraph.cycleCosVec n 1 = (n : ℝ) / 2 := by
    have h := SimpleGraph.dotProduct_cycleCosVec (by omega : 0 < n) (j := 1) (k := 1)
      (by omega) (by omega)
    simp only [↓reduceIte, one_ne_zero, false_or, show 2 * 1 ≠ n by omega] at h
    exact h
  have hl2_sq : l2NormSq (cycleFiedlerVec n) = 1 := by
    rw [l2NormSq_def]
    simp only [cycleFiedlerVec, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have hsum_sq : ∑ i : Fin n, SimpleGraph.cycleCosVec n 1 i ^ 2 = (n : ℝ) / 2 := by
      simpa [dotProduct, sq] using hdot
    rw [hsum_sq, Real.sq_sqrt (by positivity)]
    field_simp [hn_pos.ne']
  have hl2 : l2Norm (cycleFiedlerVec n) = 1 := by rw [l2Norm_def, hl2_sq, Real.sqrt_one]
  have heig : (SimpleGraph.cycleGraph n).lapMatrix ℝ *ᵥ cycleFiedlerVec n =
      (SimpleGraph.cycleGraph n).algebraicConnectivity • cycleFiedlerVec n := by
    rw [SimpleGraph.algebraicConnectivity_cycleGraph hn]
    have hcos_eig : (SimpleGraph.cycleGraph n).lapMatrix ℝ *ᵥ SimpleGraph.cycleCosVec n 1 =
        (2 - 2 * Real.cos (2 * Real.pi / (n : ℝ))) • SimpleGraph.cycleCosVec n 1 := by
      have hadj := SimpleGraph.adjMatrix_mulVec_cycleCosVec hn 1
      have hreg := SimpleGraph.isRegularOfDegree_cycleGraph hn
      funext v
      rw [SimpleGraph.lapMatrix_mulVec_apply, hreg v, Nat.cast_ofNat]
      have hnb : ∑ w ∈ (SimpleGraph.cycleGraph n).neighborFinset v, SimpleGraph.cycleCosVec n 1 w =
          ((SimpleGraph.cycleGraph n).adjMatrix ℝ *ᵥ SimpleGraph.cycleCosVec n 1) v := by
        rw [Matrix.mulVec, dotProduct]
        simp_rw [SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext w; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
      rw [hnb, hadj, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      simp only [Nat.cast_one, mul_one]
      ring
    dsimp only [cycleFiedlerVec]
    rw [Matrix.mulVec_smul, hcos_eig, smul_comm]
  have hdeloc : IsDelocalized (cycleFiedlerVec n) (1 / Real.sqrt 2) := by
    rw [isDelocalized_def, hl2, mul_one, Fintype.card_fin]
    have hcos_abs : (n : ℝ) / 2 ≤ ∑ i : Fin n, |SimpleGraph.cycleCosVec n 1 i| := by
      have hsum_sq : ∑ i : Fin n, SimpleGraph.cycleCosVec n 1 i ^ 2 = (n : ℝ) / 2 := by
        simpa [dotProduct, sq] using hdot
      rw [← hsum_sq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hb : |SimpleGraph.cycleCosVec n 1 i| ≤ 1 := Real.abs_cos_le_one _
      calc SimpleGraph.cycleCosVec n 1 i ^ 2
          = |SimpleGraph.cycleCosVec n 1 i| ^ 2 := (sq_abs _).symm
        _ = |SimpleGraph.cycleCosVec n 1 i| * |SimpleGraph.cycleCosVec n 1 i| := sq _
        _ ≤ |SimpleGraph.cycleCosVec n 1 i| * 1 :=
            mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ = |SimpleGraph.cycleCosVec n 1 i| := mul_one _
    have hl1_eq : l1Norm (cycleFiedlerVec n) =
        Real.sqrt (2 / (n : ℝ)) * ∑ i : Fin n, |SimpleGraph.cycleCosVec n 1 i| := by
      rw [cycleFiedlerVec, l1Norm_smul, l1Norm_def, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hl1_eq]
    have hident :
        1 / Real.sqrt 2 * Real.sqrt (n : ℝ) = Real.sqrt (2 / (n : ℝ)) * ((n : ℝ) / 2) := by
      have h2_ne : Real.sqrt 2 ≠ 0 := by positivity
      have hn_ne : Real.sqrt (n : ℝ) ≠ 0 := by positivity
      rw [Real.sqrt_div (by norm_num)]
      calc 1 / Real.sqrt 2 * Real.sqrt (n : ℝ)
          = (Real.sqrt (n : ℝ) ^ 2) / (Real.sqrt 2 * Real.sqrt (n : ℝ)) := by
            rw [sq]; field_simp [h2_ne, hn_ne]
        _ = (Real.sqrt 2 * Real.sqrt (n : ℝ)) / (2 * Real.sqrt (n : ℝ)) *
              (Real.sqrt (n : ℝ) ^ 2) / Real.sqrt (n : ℝ) := by
            have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            field_simp [h2_ne, hn_ne]; linarith
        _ = Real.sqrt 2 / Real.sqrt (n : ℝ) * ((n : ℝ) / 2) := by
            rw [Real.sq_sqrt hn_pos.le]; field_simp [h2_ne, hn_ne]
    rw [hident]
    exact mul_le_mul_of_nonneg_left hcos_abs (Real.sqrt_nonneg _)
  exact ⟨hl2, heig, hdeloc⟩

/-- Example `eg: cycle, t12` / Table 3: explicit `Θ_ε(n³ log n)` bounds on `t_{ε, 2 → 1}(C_n)`
for `n ≥ 3` and `0 < ε < 1`. -/
theorem cycle_L21_mixing {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    let hE := edgeFinset_nonempty_of_connected (SimpleGraph.connected_cycleGraph (by omega))
    ((n : ℝ) ^ 3 / (2 * Real.pi ^ 2) - 1) * Real.log (Real.sqrt ((n : ℝ) / 2) * ε⁻¹) ≤
        (mixingTimeL21 (SimpleGraph.cycleGraph n) hE ε : ℝ) ∧
      mixingTimeL21 (SimpleGraph.cycleGraph n) hE ε ≤
        ⌈((n : ℝ) ^ 3 / 4) * Real.log (Real.sqrt (n : ℝ) * ε⁻¹)⌉₊ := by
  intro _ hE
  obtain ⟨hl2, heig, hdeloc⟩ := cycleFiedlerVec_props hn
  obtain ⟨hl, hu⟩ := mixingTimeL21_bounds_delocalized
    (SimpleGraph.connected_cycleGraph (by omega)) hE hl2 heig (by positivity) hdeloc hε
  obtain ⟨hgl, hgu⟩ := gammaParam_cycleGraph_bounds hn
  rw [Fintype.card_fin] at hl hu
  have harg : 1 / Real.sqrt 2 * Real.sqrt (n : ℝ) = Real.sqrt ((n : ℝ) / 2) := by
    rw [Real.sqrt_div (Nat.cast_nonneg n)]; ring
  rw [harg] at hl
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog1_pos : 0 < Real.log (Real.sqrt ((n : ℝ) / 2) * ε⁻¹) := by
    refine Real.log_pos ?_
    have hsq : 1 < Real.sqrt ((n : ℝ) / 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have hinv : 1 < ε⁻¹ := one_lt_inv₀ hε |>.mpr hε1
    nlinarith
  have hlog2_pos : 0 < Real.log (Real.sqrt (n : ℝ) * ε⁻¹) := by
    refine Real.log_pos ?_
    have hsq : 1 < Real.sqrt (n : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have hinv : 1 < ε⁻¹ := one_lt_inv₀ hε |>.mpr hε1
    nlinarith
  refine ⟨?_, hu.trans (Nat.ceil_mono ?_)⟩
  · have hcoef : (n : ℝ) ^ 3 / (2 * Real.pi ^ 2) - 1 ≤
        2 * gammaParam (SimpleGraph.cycleGraph n) - 1 := by
      have : 2 * ((n : ℝ) ^ 3 / (4 * Real.pi ^ 2)) = (n : ℝ) ^ 3 / (2 * Real.pi ^ 2) := by ring
      linarith
    exact (mul_le_mul_of_nonneg_right hcoef hlog1_pos.le).trans hl
  · have hcoef : 4 * gammaParam (SimpleGraph.cycleGraph n) ≤ (n : ℝ) ^ 3 / 4 := by
      have : 4 * ((n : ℝ) ^ 3 / 16) = (n : ℝ) ^ 3 / 4 := by ring
      linarith
    exact mul_le_mul_of_nonneg_right hcoef hlog2_pos.le

/-! ### Star graph `S_{n-1} = SimpleGraph.starGraph (none : Option (Fin m))` (`m ≥ 2`, `n = m + 1`)
-/

/-- Edge count of the star graph `S_m` on `Option (Fin m)` (`n = m + 1` vertices): `|E(S_m)| = m`.
-/
theorem card_edgeFinset_starGraph_option_fin (m : ℕ) :
    ((SimpleGraph.starGraph (none : Option (Fin m))).edgeFinset.card : ℝ) = (m : ℝ) := by
  have htree := SimpleGraph.isTree_starGraph (none : Option (Fin m))
  have hcard := htree.card_edgeFinset
  simp only [Fintype.card_option, Fintype.card_fin] at hcard
  have hEq : (SimpleGraph.starGraph (none : Option (Fin m))).edgeFinset.card = m := by omega
  exact_mod_cast hEq

/-- Laplacian action of `S_m = SimpleGraph.starGraph (none : Option (Fin m))`. -/
lemma lapMatrix_starGraph_mulVec_apply (m : ℕ) (u : Option (Fin m) → ℝ) :
    ((SimpleGraph.starGraph (none : Option (Fin m))).lapMatrix ℝ *ᵥ u) none =
      (m : ℝ) * u none - ∑ j : Fin m, u (some j) ∧
    ∀ j : Fin m,
      ((SimpleGraph.starGraph (none : Option (Fin m))).lapMatrix ℝ *ᵥ u) (some j) =
        u (some j) - u none := by
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [SimpleGraph.lapMatrix_mulVec_apply]
    have hdeg : ((SimpleGraph.starGraph (none : Option (Fin m))).degree none : ℝ) = (m : ℝ) := by
      rw [SimpleGraph.degree_starGraph_center]
      simp
    have hnb : (SimpleGraph.starGraph (none : Option (Fin m))).neighborFinset none =
        Finset.univ.image some := by
      ext x; cases x <;> simp [SimpleGraph.mem_neighborFinset]
    rw [hdeg, hnb, Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h)]
  · rw [SimpleGraph.lapMatrix_mulVec_apply]
    have hdeg : ((SimpleGraph.starGraph (none : Option (Fin m))).degree (some j) : ℝ) = 1 := by
      rw [SimpleGraph.degree_starGraph_of_ne_center (by simp)]
      simp
    have hnb :
        (SimpleGraph.starGraph (none : Option (Fin m))).neighborFinset (some j) = {none} := by
      ext x; cases x <;> simp [SimpleGraph.mem_neighborFinset]
    rw [hdeg, hnb, Finset.sum_singleton, one_mul]

/-- Algebraic connectivity of the star graph `S_m` (`m ≥ 2`): `λ₂(S_m) = 1`. -/
theorem algebraicConnectivity_starGraph_option_fin {m : ℕ} (hm : 2 ≤ m) :
    (SimpleGraph.starGraph (none : Option (Fin m))).algebraicConnectivity = 1 := by
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hle : (SimpleGraph.starGraph (none : Option (Fin m))).algebraicConnectivity ≤ 1 := by
    let u : Option (Fin m) → ℝ := fun x ↦
      match x with
      | none => 0
      | some j => if j.val = 0 then 1 else if j.val = 1 then -1 else 0
    have hu_ne : u ≠ 0 := by
      intro h0
      have h := congr_fun h0 (some ⟨0, by omega⟩)
      simp [u] at h
    have hu_leaf_sum : ∑ j : Fin m, u (some j) = 0 := by
      rw [Fin.sum_univ_eq_sum_range fun k ↦ if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0]
      have hsplit : Finset.range m = {0} ∪ {1} ∪ Finset.Ico 2 m := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
        omega
      have hd1 : Disjoint ({0} : Finset ℕ) {1} := by simp
      have hd2 : Disjoint ({0} ∪ {1} : Finset ℕ) (Finset.Ico 2 m) := by
        simp only [Finset.disjoint_union_left, Finset.disjoint_singleton_left, Finset.mem_Ico]
        omega
      rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton,
        Finset.sum_singleton]
      have hrest : ∑ k ∈ Finset.Ico 2 m,
          (if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk; simp [show k ≠ 0 by omega, show k ≠ 1 by omega]
      rw [hrest]; norm_num
    have hu_sum : ∑ x : Option (Fin m), u x = 0 := by
      rw [Fintype.sum_option]; simp [u, hu_leaf_sum]
    have hu_eig :
        (SimpleGraph.starGraph (none : Option (Fin m))).lapMatrix ℝ *ᵥ u = (1 : ℝ) • u := by
      obtain ⟨hnone, hsome⟩ := lapMatrix_starGraph_mulVec_apply m u
      funext x
      cases x with
      | none => rw [hnone, hu_leaf_sum]; simp [u]
      | some j => rw [hsome j]; simp [u]
    exact SimpleGraph.algebraicConnectivity_le_of_eigenvector
      (SimpleGraph.starGraph (none : Option (Fin m))) hu_ne hu_sum hu_eig
  have hge : 1 ≤ (SimpleGraph.starGraph (none : Option (Fin m))).algebraicConnectivity := by
    rw [SimpleGraph.algebraicConnectivity_eq_sInf_lapMatrix]
    obtain ⟨u₀, hu₀_sq, hu₀_sum, hu₀_eig⟩ :=
      SimpleGraph.exists_unit_eigenvector_algebraicConnectivity
        (SimpleGraph.starGraph (none : Option (Fin m)))
    refine le_csInf ⟨(SimpleGraph.starGraph (none : Option (Fin m))).algebraicConnectivity,
      u₀, hu₀_sq, hu₀_sum, ?_⟩ ?_
    · rw [hu₀_eig, dotProduct_smul, smul_eq_mul]
      have hdot : u₀ ⬝ᵥ u₀ = 1 := by simpa [dotProduct, sq] using hu₀_sq
      rw [hdot, mul_one]
    · rintro r ⟨u, hu_sq, hu_sum, rfl⟩
      rw [Fintype.sum_option] at hu_sq hu_sum
      have hleaf : ∑ j : Fin m, u (some j) = -u none := by linarith
      obtain ⟨hnone, hsome⟩ := lapMatrix_starGraph_mulVec_apply m u
      rw [dotProduct, Fintype.sum_option, hnone]
      simp_rw [hsome]
      have hquad :
          u none * ((m : ℝ) * u none - ∑ j : Fin m, u (some j)) +
            ∑ j : Fin m, u (some j) * (u (some j) - u none) =
          (u none ^ 2 + ∑ j : Fin m, u (some j) ^ 2) + ((m : ℝ) + 1) * u none ^ 2 := by
        have hsub : ∑ j : Fin m, u (some j) * (u (some j) - u none) =
            (∑ j : Fin m, u (some j) ^ 2) - (∑ j : Fin m, u (some j)) * u none := by
          simp_rw [mul_sub, sq]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [hsub, hleaf]
        ring
      rw [hquad, hu_sq]
      have hnn : 0 ≤ ((m : ℝ) + 1) * u none ^ 2 := by positivity
      linarith
  exact le_antisymm hle hge

/-- Spectral parameter of the star graph `S_m` (`m ≥ 2`, `n = m + 1`): `γ(S_m) = m`. -/
theorem gammaParam_starGraph_option_fin {m : ℕ} (hm : 2 ≤ m) :
    gammaParam (SimpleGraph.starGraph (none : Option (Fin m))) = (m : ℝ) := by
  rw [gammaParam_def, card_edgeFinset_starGraph_option_fin,
    algebraicConnectivity_starGraph_option_fin hm, div_one]

/-- Example `eg: star, L2`: `L²` convergence rate `(1 - 1 / (2m))^t` to `(1 - 1 / (2m))^{t/2}`
on `S_m` (`m ≥ 2`, `n = m + 1`). -/
theorem star_L2_convergence {m : ℕ} (hm : 2 ≤ m) (t : ℕ) :
    let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    let hE := edgeFinset_nonempty_of_connected
      (SimpleGraph.connected_starGraph (none : Option (Fin m)))
    (∀ v₀ : Option (Fin m) → ℝ,
      Real.sqrt (avgExpect (SimpleGraph.starGraph (none : Option (Fin m))) hE
        (fun ω ↦ l2NormSq
          (avgWalk (SimpleGraph.starGraph (none : Option (Fin m))) v₀ t ω - vecMean v₀))) ≤
        (1 - (2 * (m : ℝ))⁻¹) ^ ((t : ℝ) / 2) * l2Norm (vecMean v₀ - v₀)) ∧
    (1 - (2 * (m : ℝ))⁻¹) ^ t ≤
      sSup {r : ℝ | ∃ v₀ : Option (Fin m) → ℝ, l2Norm v₀ = 1 ∧
        r = Real.sqrt (avgExpect (SimpleGraph.starGraph (none : Option (Fin m))) hE
          (fun ω ↦ l2NormSq
            (avgWalk (SimpleGraph.starGraph (none : Option (Fin m))) v₀ t ω - vecMean v₀)))} := by
  intro _ hE
  refine ⟨fun v₀ ↦ ?_, ?_⟩
  · have h := l2_convergence_upper (SimpleGraph.connected_starGraph (none : Option (Fin m))) hE v₀ t
    rwa [gammaParam_starGraph_option_fin hm] at h
  · have h := l2_convergence_lower (SimpleGraph.connected_starGraph (none : Option (Fin m))) hE t
    rwa [gammaParam_starGraph_option_fin hm] at h

/-- Example `eg: star, L2` / Table 2: `(2m - 1) log(ε⁻¹) ≤ t_{ε, 2}(S_m) ≤ ⌈4m log(ε⁻¹)⌉₊`
for `m ≥ 2` (`n = m + 1 ≥ 3`) and `ε > 0`. -/
theorem star_L2_mixing {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    let hE := edgeFinset_nonempty_of_connected
      (SimpleGraph.connected_starGraph (none : Option (Fin m)))
    (2 * (m : ℝ) - 1) * Real.log ε⁻¹ ≤
        (mixingTimeL2 (SimpleGraph.starGraph (none : Option (Fin m))) hE ε : ℝ) ∧
      mixingTimeL2 (SimpleGraph.starGraph (none : Option (Fin m))) hE ε ≤
        ⌈4 * (m : ℝ) * Real.log ε⁻¹⌉₊ := by
  intro _ hE
  obtain ⟨hl, hu⟩ := mixingTimeL2_bounds
    (SimpleGraph.connected_starGraph (none : Option (Fin m))) hE hε
  rw [gammaParam_starGraph_option_fin hm] at hl hu
  exact ⟨hl, hu⟩

/-- Balanced leaf unit Fiedler eigenvector on `S_m = SimpleGraph.starGraph (none : Option (Fin m))`:
`0` at the center `none` and `±1 / √(2 ⌊m/2⌋)` on two disjoint leaf blocks of size `⌊m/2⌋`. -/
noncomputable def starFiedlerVec (m : ℕ) : Option (Fin m) → ℝ
  | none => 0
  | some j => completeFiedlerVec m j

/-- Example `eg: star, t12` / Table 3 (`n = m + 1`):
`((2m - 1) / 2) log((m - 1) ε⁻²) ≤ t_{ε, 2 → 1}(S_m) ≤ ⌈2m log((m + 1) ε⁻²)⌉₊`
for `m ≥ 2` (`n = m + 1 ≥ 3`) and `ε > 0`. -/
theorem star_L21_mixing {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    let hE := edgeFinset_nonempty_of_connected
      (SimpleGraph.connected_starGraph (none : Option (Fin m)))
    ((2 * (m : ℝ) - 1) / 2) * Real.log (((m : ℝ) - 1) * ε⁻¹ ^ 2) ≤
        (mixingTimeL21 (SimpleGraph.starGraph (none : Option (Fin m))) hE ε : ℝ) ∧
      mixingTimeL21 (SimpleGraph.starGraph (none : Option (Fin m))) hE ε ≤
        ⌈2 * (m : ℝ) * Real.log (((m : ℝ) + 1) * ε⁻¹ ^ 2)⌉₊ := by
  intro _ hE
  obtain ⟨hsum_leaf, hl2_leaf, _⟩ := completeFiedlerVec_props hm
  have hl2 : l2Norm (starFiedlerVec m) = 1 := by
    rw [l2Norm_def, l2NormSq_def, Fintype.sum_option]
    simpa [starFiedlerVec, l2Norm_def, l2NormSq_def] using hl2_leaf
  have heig : (SimpleGraph.starGraph (none : Option (Fin m))).lapMatrix ℝ *ᵥ starFiedlerVec m =
      (SimpleGraph.starGraph (none : Option (Fin m))).algebraicConnectivity • starFiedlerVec m := by
    rw [algebraicConnectivity_starGraph_option_fin hm]
    obtain ⟨hnone, hsome⟩ := lapMatrix_starGraph_mulVec_apply m (starFiedlerVec m)
    funext x
    cases x with
    | none =>
      rw [hnone]
      have hleaf0 : ∑ j : Fin m, starFiedlerVec m (some j) = 0 := hsum_leaf
      rw [hleaf0]; simp [starFiedlerVec]
    | some j =>
      rw [hsome j]; simp [starFiedlerVec]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hdeloc : IsDelocalized (starFiedlerVec m)
      (Real.sqrt (((m : ℝ) - 1) / ((m : ℝ) + 1))) := by
    rw [isDelocalized_def, hl2, mul_one, Fintype.card_option, Fintype.card_fin, Nat.cast_add,
      Nat.cast_one]
    have hprod : Real.sqrt (((m : ℝ) - 1) / ((m : ℝ) + 1)) * Real.sqrt ((m : ℝ) + 1) =
        Real.sqrt ((m : ℝ) - 1) := by
      rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ (by positivity)]
    rw [hprod, l1Norm_def, Fintype.sum_option]
    simp only [starFiedlerVec, abs_zero, zero_add]
    rw [← l1Norm_def]
    have hdeloc_m := (completeFiedlerVec_props hm).2.2
    rw [isDelocalized_def, hl2_leaf, mul_one, Fintype.card_fin] at hdeloc_m
    have hprod_m : Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * Real.sqrt (m : ℝ) =
        Real.sqrt ((m : ℝ) - 1) := by
      rw [← Real.sqrt_mul (div_nonneg hmm1_pos.le hm_pos.le), div_mul_cancel₀ _ hm_pos.ne']
    rwa [hprod_m] at hdeloc_m
  have hδ : 0 < Real.sqrt (((m : ℝ) - 1) / ((m : ℝ) + 1)) := by positivity
  obtain ⟨hl, hu⟩ := mixingTimeL21_bounds_delocalized
    (SimpleGraph.connected_starGraph (none : Option (Fin m))) hE hl2 heig hδ hdeloc hε
  rw [gammaParam_starGraph_option_fin hm, Fintype.card_option, Fintype.card_fin, Nat.cast_add,
    Nat.cast_one] at hl hu
  have harg1 : Real.sqrt (((m : ℝ) - 1) / ((m : ℝ) + 1)) * Real.sqrt ((m : ℝ) + 1) * ε⁻¹ =
      Real.sqrt (((m : ℝ) - 1) * ε⁻¹ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ (by positivity),
      Real.sqrt_mul hmm1_pos.le, Real.sqrt_sq (inv_nonneg.mpr hε.le)]
  have hlog1 : Real.log
      (Real.sqrt (((m : ℝ) - 1) / ((m : ℝ) + 1)) * Real.sqrt ((m : ℝ) + 1) * ε⁻¹) =
      (1 / 2 : ℝ) * Real.log (((m : ℝ) - 1) * ε⁻¹ ^ 2) := by
    rw [harg1, Real.log_sqrt (by positivity)]; ring
  have harg2 : Real.sqrt ((m : ℝ) + 1) * ε⁻¹ = Real.sqrt (((m : ℝ) + 1) * ε⁻¹ ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr hε.le)]
  have hlog2 : Real.log (Real.sqrt ((m : ℝ) + 1) * ε⁻¹) =
      (1 / 2 : ℝ) * Real.log (((m : ℝ) + 1) * ε⁻¹ ^ 2) := by
    rw [harg2, Real.log_sqrt (by positivity)]; ring
  rw [hlog1] at hl; rw [hlog2] at hu
  have hl' : (2 * (m : ℝ) - 1) * ((1 / 2 : ℝ) * Real.log (((m : ℝ) - 1) * ε⁻¹ ^ 2)) =
      ((2 * (m : ℝ) - 1) / 2) * Real.log (((m : ℝ) - 1) * ε⁻¹ ^ 2) := by ring
  have hu' : 4 * (m : ℝ) * ((1 / 2 : ℝ) * Real.log (((m : ℝ) + 1) * ε⁻¹ ^ 2)) =
      2 * (m : ℝ) * Real.log (((m : ℝ) + 1) * ε⁻¹ ^ 2) := by ring
  rw [hl'] at hl; rw [hu'] at hu
  exact ⟨hl, hu⟩

/-! ### Binary tree `L²` convergence rate (`eg: binary tree, L2`, `h ≥ 2`, `t ≥ 1`) -/

/-- Example `eg: binary tree, L2` (`arxiv_MSW.tex:1986`): for a balanced full binary tree `B_n`
of height `h ≥ 2` (`n = 2^{h+1} - 1 ≥ 7`) and any time `t ≥ 1`,
`(1 - 1 / (n (n - 1)))^t < sup_{‖v(0)‖₂ = 1} √(𝔼[‖v(t) - v̄‖₂²]) < (1 - 1 / (2 n (n - 1)))^{t/2}`.
-/
theorem binTree_L2_convergence {h : ℕ} [DecidableRel (binTree h).Adj] (hh : 2 ≤ h)
    {t : ℕ} (ht : 1 ≤ t) :
    let _ : Nontrivial (BinTreeVertex h) := binTree_nontrivial (by omega)
    let hE := edgeFinset_nonempty_of_connected (binTree_connected h)
    let n : ℝ := (Fintype.card (BinTreeVertex h) : ℝ)
    let S : Set ℝ := {r : ℝ | ∃ v₀ : BinTreeVertex h → ℝ, l2Norm v₀ = 1 ∧
      r = Real.sqrt (avgExpect (binTree h) hE
        (fun ω ↦ l2NormSq (avgWalk (binTree h) v₀ t ω - vecMean v₀)))}
    (1 - (n * (n - 1))⁻¹) ^ t < sSup S ∧
      sSup S < (1 - (2 * n * (n - 1))⁻¹) ^ ((t : ℝ) / 2) := by
  intro _ hE n S
  obtain ⟨hgl, hgu⟩ := gammaParam_binTree_bounds hh
  have hn7 : (7 : ℝ) ≤ n := by
    have h8 : 8 ≤ 2 ^ (h + 1) :=
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcard : 7 ≤ Fintype.card (BinTreeVertex h) := by
      rw [card_binTreeVertex]; omega
    dsimp only [n]
    exact_mod_cast hcard
  have hprod_pos : 0 < n * (n - 1) := by nlinarith
  have hg_pos : 0 < gammaParam (binTree h) := gammaParam_pos (binTree_connected h)
  have hg_gt1 : 1 < 2 * gammaParam (binTree h) := by nlinarith
  have hrate_lo : 1 - (n * (n - 1))⁻¹ < 1 - (2 * gammaParam (binTree h))⁻¹ := by
    have hinv : (2 * gammaParam (binTree h))⁻¹ < (n * (n - 1))⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) hprod_pos]; linarith
    linarith
  have hrate_hi : 1 - (2 * gammaParam (binTree h))⁻¹ < 1 - (2 * n * (n - 1))⁻¹ := by
    have hinv : (2 * n * (n - 1))⁻¹ < (2 * gammaParam (binTree h))⁻¹ := by
      rw [inv_lt_inv₀ (by nlinarith) (by positivity)]; linarith
    linarith
  have hlo_nn : 0 ≤ 1 - (n * (n - 1))⁻¹ := by
    have : (n * (n - 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    linarith
  have hgam_nn : 0 ≤ 1 - (2 * gammaParam (binTree h))⁻¹ := by
    have : (2 * gammaParam (binTree h))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg_gt1.le
    linarith
  have hlower : (1 - (n * (n - 1))⁻¹) ^ t < sSup S := by
    have hpow_lt : (1 - (n * (n - 1))⁻¹) ^ t < (1 - (2 * gammaParam (binTree h))⁻¹) ^ t :=
      pow_lt_pow_left₀ hrate_lo hlo_nn (by omega : t ≠ 0)
    exact hpow_lt.trans_le (l2_convergence_lower (binTree_connected h) hE t)
  have hupper : sSup S < (1 - (2 * n * (n - 1))⁻¹) ^ ((t : ℝ) / 2) := by
    have hne : S.Nonempty := by
      refine ⟨_, stdBasis (binTreeRoot h), l2Norm_stdBasis _, rfl⟩
    have hsup_le : sSup S ≤ (1 - (2 * gammaParam (binTree h))⁻¹) ^ ((t : ℝ) / 2) := by
      refine csSup_le hne ?_
      rintro r ⟨v₀, hv₀, rfl⟩
      have hv_le : l2Norm (vecMean v₀ - v₀) ≤ 1 := by
        rw [show vecMean v₀ - v₀ = -(v₀ - vecMean v₀) by abel, l2Norm_def, l2NormSq_def]
        simp only [Pi.neg_apply, neg_sq]
        rw [← l2NormSq_def, ← l2Norm_def, ← hv₀]
        exact l2Norm_sub_vecMean_le v₀
      have h1 := l2_convergence_upper (binTree_connected h) hE v₀ t
      have hpow_nn : 0 ≤ (1 - (2 * gammaParam (binTree h))⁻¹) ^ ((t : ℝ) / 2) :=
        Real.rpow_nonneg hgam_nn _
      calc Real.sqrt (avgExpect (binTree h) hE
              (fun ω ↦ l2NormSq (avgWalk (binTree h) v₀ t ω - vecMean v₀)))
          ≤ (1 - (2 * gammaParam (binTree h))⁻¹) ^ ((t : ℝ) / 2) * l2Norm (vecMean v₀ - v₀) := h1
        _ ≤ (1 - (2 * gammaParam (binTree h))⁻¹) ^ ((t : ℝ) / 2) * 1 :=
            mul_le_mul_of_nonneg_left hv_le hpow_nn
        _ = (1 - (2 * gammaParam (binTree h))⁻¹) ^ ((t : ℝ) / 2) := mul_one _
    have ht_pos : (0 : ℝ) < (t : ℝ) / 2 := by
      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    exact hsup_le.trans_lt (Real.rpow_lt_rpow hgam_nn hrate_hi ht_pos)
  exact ⟨hlower, hupper⟩

end

end Papers.arxiv_2205_04535
