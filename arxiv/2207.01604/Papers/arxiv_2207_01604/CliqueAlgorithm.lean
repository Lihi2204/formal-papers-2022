module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyong-Hao Chen, "Lower bounds for adiabatic
   quantum algorithms by quantum speed limits", arXiv:2207.01604v1,
   https://arxiv.org/abs/2207.01604, DOI: https://doi.org/10.1103/physrevresearch.5.033175.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2207_01604.TypeIIAndIsing

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adiabatic Algorithm for Finding $k$-Cliques in Random Graphs

This file formalizes the $k$-clique adiabatic algorithm results of Jyong-Hao Chen,
*Lower bounds for adiabatic quantum algorithms by quantum speed limits*
(`arXiv:2207.01604v1`, main text `main.tex:609-772` and Supplemental Material Section S5,
`main.tex:1190-1555`):

- Dicke initial state `|Φ₀⟩` on the Hamming-weight-`k` subspace `S_k = weightLayer n k`
  (`eq: initial state adiabatic clique in RG`) and XY-swap initial Hamiltonian `H₀`
  (`main.tex:639-649`), proving `H₀ |Φ₀⟩ = -k (n - k) |Φ₀⟩` and the ground-state variational
  lower bound on `span S_k`.
- Childs et al. cost function `h_C(z) = ∑_{i > j} (1 - G_{ij}) z_i z_j`
  (`eq: final Hamiltonian adiabatic clique in RG eg equation`) and exact characterization
  `h_C(z) = 0 ↔ G.IsNClique k (bitSupport z)` on `weightLayer n k`.
- Deformed Boolean cost function `h(z) = (1 + h_C(z) - |1 - h_C(z)|) / 2 = min(h_C(z), 1)`
  (`eq: final Hamiltonian adiabatic clique in RG eg equation new form`), moments
  `h̄ = h²̄ = 1 - M / C(n, k)`, lower bound `1 / δV_n ≥ √(C(n, k) / M)`
  (`eq: lower bound for adiabatic k clique in RG final form asymptotic`), and asymptotic scaling
  `Θ(n^{k/2})` (`clique_lower_bound_isTheta`) and `Θ(n^{3/2})` for triangle-finding
  (`k = 3`, `triangle_finding_lower_bound_isTheta`, `main.tex:754-767`).
- Mean-field (Erdős–Rényi `G(n, p)`) analysis (Section S5.1, `main.tex:1225-1496`):
  exact expectations `𝔼[h̄_C] = (1 - p) L_k` and `𝔼[h̄_C²] = (1 - p)² L_k² + p(1 - p) L_k`,
  mean-field uncertainty `√(p(1 - p) L_k)`, ratio `k = 5` vs. `k = 6` (`√(15 / 10)`), and
  rescaling `h_C / L_k`.
- Combinatorial multiplicity analysis (Section S5.2, `main.tex:1498-1555`):
  probabilistic bridge `𝔼[#{z ∈ S_k | h_C(z) = α}] = m_α` and exact binomial moment identities
  reproducing `𝔼[h̄_C]` and `𝔼[h̄_C²]`.
-/

public section

namespace Papers.arxiv_2207_01604

open scoped InnerProductSpace
open Cslib.Quantum Cslib.BitString Finset Filter Asymptotics

/-- An ordered pair of distinct vertices `(hi, lo)` with `lo < hi`, indexing potential edges
`i > j` of a graph on `Fin n`. -/
@[ext]
structure VertexPair (n : ℕ) where
  /-- Larger vertex index `i`. -/
  hi : Fin n
  /-- Smaller vertex index `j`. -/
  lo : Fin n
  /-- Ordering condition `j < i`. -/
  lo_lt_hi : lo < hi
deriving DecidableEq

instance (n : ℕ) : Fintype (VertexPair n) :=
  Fintype.ofEquiv {p : Fin n × Fin n // p.2 < p.1}
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun e => ⟨(e.hi, e.lo), e.lo_lt_hi⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

section DickeStateAndInitialHamiltonian

/-- Dicke state `|Φ₀⟩ = C(n, k)^{-1/2} ∑_{z ∈ S_k} |z⟩`
(`eq: initial state adiabatic clique in RG`, `main.tex:633-638`). -/
noncomputable def dickeState (n k : ℕ) : QubitSpace n :=
  ((Real.sqrt ((n.choose k : ℕ) : ℝ))⁻¹ : ℂ) • ∑ z ∈ weightLayer n k, ket z

/-- Coordinate value of `dickeState n k`. -/
theorem dickeState_ofLp (n k : ℕ) (z : Fin n → Bool) :
    (dickeState n k).ofLp z =
      if z ∈ weightLayer n k then ((Real.sqrt ((n.choose k : ℕ) : ℝ))⁻¹ : ℂ) else 0 := by
  unfold dickeState
  rw [PiLp.smul_apply, ofLp_sum]
  simp only [ket_apply, smul_eq_mul, sum_ite_eq]
  split_ifs <;> simp

/-- `dickeState n k` is a unit vector whenever `k ≤ n`. -/
theorem norm_dickeState {n k : ℕ} (hk : k ≤ n) : ‖dickeState n k‖ = 1 := by
  have hcpos : (0 : ℝ) < (n.choose k : ℕ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ z : Fin n → Bool, ‖(dickeState n k).ofLp z‖ ^ 2 = 1 := by
    rw [← sum_subset (subset_univ (weightLayer n k))]
    · have hterm : ∀ z ∈ weightLayer n k,
          ‖(dickeState n k).ofLp z‖ ^ 2 = ((n.choose k : ℕ) : ℝ)⁻¹ := by
        intro z hz
        rw [dickeState_ofLp]
        simp only [hz, ↓reduceIte, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hcpos.le]
      rw [sum_congr rfl hterm, sum_const, card_weightLayer, nsmul_eq_mul,
        mul_inv_cancel₀ hcpos.ne']
    · intro z _ hz
      rw [dickeState_ofLp]
      simp [hz]
  rw [hsum, Real.sqrt_one]

/-- Swap the bits at positions `i` and `j` of a bit string `z`. -/
def swapBits {n : ℕ} (z : Fin n → Bool) (i j : Fin n) : Fin n → Bool :=
  fun a => if a = i then z j else if a = j then z i else z a

/-- `swapBits` is an involution. -/
private lemma swapBits_swapBits {n : ℕ} (z : Fin n → Bool) (i j : Fin n) :
    swapBits (swapBits z i j) i j = z := by
  ext a
  unfold swapBits
  by_cases hai : a = i
  · subst hai
    by_cases hij : a = j
    · subst hij; simp
    · simp [Ne.symm hij]
  · by_cases haj : a = j
    · subst haj; simp [hai]
    · simp [hai, haj]

/-- Swapping two bits preserves Hamming weight. -/
private lemma weight_swapBits {n : ℕ} (z : Fin n → Bool) (i j : Fin n) :
    weight (swapBits z i j) = weight z := by
  have hcomp : swapBits z i j = z ∘ Equiv.swap i j := by
    ext a
    unfold swapBits
    by_cases hai : a = i
    · subst hai; simp
    · by_cases haj : a = j
      · subst haj; simp [hai]
      · simp [hai, haj, Equiv.swap_apply_of_ne_of_ne hai haj]
  rw [hcomp]
  exact weight_comp_equiv z (Equiv.swap i j)

/-- Initial Hamiltonian `H₀ = -∑_{i > j} (|1_i 0_j⟩⟨0_i 1_j| + |0_i 1_j⟩⟨1_i 0_j|)`
preserving Hamming weight (`main.tex:639-649`). -/
noncomputable def cliqueInitialHamiltonian (n : ℕ) : QubitSpace n →L[ℂ] QubitSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun z =>
        -∑ e : VertexPair n, if z e.hi ≠ z e.lo then v.ofLp (swapBits z e.hi e.lo) else 0)
      map_add' := fun x y => by
        ext z
        simp only [PiLp.add_apply, ← neg_add, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      map_smul' := fun c x => by
        ext z
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_neg, mul_sum]
        congr 1
        refine sum_congr rfl fun e _ => ?_
        split_ifs <;> simp }

/-- Coordinate action of `cliqueInitialHamiltonian n`. -/
theorem cliqueInitialHamiltonian_ofLp (n : ℕ) (v : QubitSpace n) (z : Fin n → Bool) :
    (cliqueInitialHamiltonian n v).ofLp z =
      -∑ e : VertexPair n, if z e.hi ≠ z e.lo then v.ofLp (swapBits z e.hi e.lo) else 0 := by
  rfl

/-- `cliqueInitialHamiltonian n` is self-adjoint. -/
theorem isSelfAdjoint_cliqueInitialHamiltonian (n : ℕ) :
    IsSelfAdjoint (cliqueInitialHamiltonian n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, cliqueInitialHamiltonian_ofLp, inner_neg_left, inner_neg_right,
    sum_neg_distrib, inner_sum, sum_inner]
  congr 1
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  let σ : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun z => swapBits z e.hi e.lo
      invFun := fun z => swapBits z e.hi e.lo
      left_inv := fun z => swapBits_swapBits z e.hi e.lo
      right_inv := fun z => swapBits_swapBits z e.hi e.lo }
  conv_lhs => rw [← Equiv.sum_comp σ]
  refine sum_congr rfl fun z _ => ?_
  have hne : e.hi ≠ e.lo := e.lo_lt_hi.ne'
  have hswap_hi : swapBits z e.hi e.lo e.hi = z e.lo := by simp [swapBits]
  have hswap_lo : swapBits z e.hi e.lo e.lo = z e.hi := by simp [swapBits, hne.symm]
  simp only [σ, Equiv.coe_fn_mk, hswap_hi, hswap_lo, swapBits_swapBits]
  by_cases hz : z e.hi ≠ z e.lo
  · have hz' : z e.lo ≠ z e.hi := hz.symm
    simp [hz, hz']
  · have hz' : ¬ z e.lo ≠ z e.hi := fun h => hz h.symm
    simp [hz, hz']

/-- Helper: for any `z` of Hamming weight `k`, the number of ordered pairs `j < i` with
`z i ≠ z j` is `k * (n - k)`. -/
private lemma card_diff_vertexPairs {n k : ℕ} {z : Fin n → Bool} (hz : z ∈ weightLayer n k) :
    #{e : VertexPair n | z e.hi ≠ z e.lo} = k * (n - k) := by
  have hw : weight z = k := mem_weightLayer.mp hz
  let T : Finset (Fin n) := univ.filter (fun i => z i = true)
  let F : Finset (Fin n) := univ.filter (fun i => z i = false)
  have hT : #T = k := by
    rw [← hw, weight_eq_sum_toNat]
    have : ∀ i : Fin n, (z i).toNat = if z i = true then 1 else 0 := fun i => by cases z i <;> rfl
    simp [T, this]
  have hF : #F = n - k := by
    have := card_filter_eq_false_eq_card_sub_weight z
    simpa [F, hw] using this
  have hcard : #{e : VertexPair n | z e.hi ≠ z e.lo} = #(T ×ˢ F) := by
    refine Finset.card_bij
      (fun e he =>
        if z e.hi = true then (e.hi, e.lo) else (e.lo, e.hi))
      ?_ ?_ ?_
    · intro e he
      have hne : z e.hi ≠ z e.lo := (mem_filter.mp he).2
      rw [mem_product]
      cases h1 : z e.hi <;> cases h2 : z e.lo <;> simp_all [T, F]
    · intro e₁ he₁ e₂ he₂ hEq
      have hne₁ : z e₁.hi ≠ z e₁.lo := (mem_filter.mp he₁).2
      have hne₂ : z e₂.hi ≠ z e₂.lo := (mem_filter.mp he₂).2
      have hlt₁ := e₁.lo_lt_hi
      have hlt₂ := e₂.lo_lt_hi
      cases h1 : z e₁.hi <;> cases h2 : z e₂.hi <;> simp only [h1, h2, ↓reduceIte,
        Bool.false_eq_true, Prod.mk.injEq] at hEq
      · exact VertexPair.ext hEq.2 hEq.1
      · exfalso
        rw [hEq.1, hEq.2] at hlt₁
        exact lt_asymm hlt₁ hlt₂
      · exfalso
        rw [hEq.1, hEq.2] at hlt₁
        exact lt_asymm hlt₁ hlt₂
      · exact VertexPair.ext hEq.1 hEq.2
    · intro p hp
      rw [mem_product] at hp
      have hp1 : z p.1 = true := (mem_filter.mp hp.1).2
      have hp2 : z p.2 = false := (mem_filter.mp hp.2).2
      have hne : p.1 ≠ p.2 := fun h => by rw [h, hp2] at hp1; cases hp1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨⟨p.2, p.1, hlt⟩, ?_, ?_⟩
        · rw [mem_filter]; exact ⟨mem_univ _, by simp [hp1, hp2]⟩
        · simp [hp2]
      · refine ⟨⟨p.1, p.2, hgt⟩, ?_, ?_⟩
        · rw [mem_filter]; exact ⟨mem_univ _, by simp [hp1, hp2]⟩
        · simp [hp1]
  rw [hcard, card_product, hT, hF]

/-- `dickeState n k` is an eigenstate of `cliqueInitialHamiltonian n` with eigenvalue `-k (n - k)`
(`main.tex:633-649`). -/
theorem cliqueInitialHamiltonian_dickeState {n k : ℕ} :
    cliqueInitialHamiltonian n (dickeState n k) =
      ((-(k * (n - k) : ℕ) : ℝ) : ℂ) • dickeState n k := by
  ext z
  rw [cliqueInitialHamiltonian_ofLp, PiLp.smul_apply, smul_eq_mul, dickeState_ofLp]
  by_cases hz : z ∈ weightLayer n k
  · have hterm : ∀ e : VertexPair n,
        (if z e.hi ≠ z e.lo then (dickeState n k).ofLp (swapBits z e.hi e.lo) else 0) =
          if z e.hi ≠ z e.lo then ((Real.sqrt ((n.choose k : ℕ) : ℝ))⁻¹ : ℂ) else 0 := by
      intro e
      split_ifs with hne
      · have hmem : swapBits z e.hi e.lo ∈ weightLayer n k := by
          rw [mem_weightLayer, weight_swapBits]
          exact mem_weightLayer.mp hz
        rw [dickeState_ofLp]
        simp [hmem]
      · rfl
    simp_rw [hterm]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, card_diff_vertexPairs hz, nsmul_eq_mul]
    simp only [hz, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_natCast, neg_mul]
  · have hterm : ∀ e : VertexPair n,
        (if z e.hi ≠ z e.lo then (dickeState n k).ofLp (swapBits z e.hi e.lo) else 0) = 0 := by
      intro e
      split_ifs with hne
      · have hnot : swapBits z e.hi e.lo ∉ weightLayer n k := by
          rw [mem_weightLayer, weight_swapBits]
          exact fun h => hz (mem_weightLayer.mpr h)
        rw [dickeState_ofLp]
        simp [hnot]
      · rfl
    simp [hterm, hz]

/-- Variational ground-state property on the Hamming-weight-`k` subspace: for every vector `v`
supported on `weightLayer n k`, `⟨v | H₀ | v⟩ ≥ -k (n - k) ‖v‖²`. -/
theorem cliqueInitialHamiltonian_ground_bound {n k : ℕ} {v : QubitSpace n}
    (hsupp : ∀ z, z ∉ weightLayer n k → v.ofLp z = 0) :
    -((k * (n - k) : ℕ) : ℝ) * ‖v‖ ^ 2 ≤ expectVal (cliqueInitialHamiltonian n) v := by
  have hnonneg : (0 : ℝ) ≤
      ∑ e : VertexPair n, ∑ z ∈ weightLayer n k,
        if z e.hi ≠ z e.lo then ‖v.ofLp z - v.ofLp (swapBits z e.hi e.lo)‖ ^ 2 else 0 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hexpand : ∑ e : VertexPair n, ∑ z ∈ weightLayer n k,
        (if z e.hi ≠ z e.lo then ‖v.ofLp z - v.ofLp (swapBits z e.hi e.lo)‖ ^ 2 else 0) =
      2 * ((k * (n - k) : ℕ) : ℝ) * ‖v‖ ^ 2 +
        2 * expectVal (cliqueInitialHamiltonian n) v := by
    have hsplit : ∀ e : VertexPair n,
        ∑ z ∈ weightLayer n k,
          (if z e.hi ≠ z e.lo then ‖v.ofLp z - v.ofLp (swapBits z e.hi e.lo)‖ ^ 2 else 0) =
        2 * (∑ z ∈ weightLayer n k, if z e.hi ≠ z e.lo then ‖v.ofLp z‖ ^ 2 else 0) -
        2 * (∑ z ∈ weightLayer n k,
          if z e.hi ≠ z e.lo then (⟪v.ofLp z, v.ofLp (swapBits z e.hi e.lo)⟫_ℂ).re else 0) := by
      intro e
      have hsq : ∀ z ∈ weightLayer n k,
          (if z e.hi ≠ z e.lo then ‖v.ofLp z - v.ofLp (swapBits z e.hi e.lo)‖ ^ 2 else 0) =
          (if z e.hi ≠ z e.lo then ‖v.ofLp z‖ ^ 2 else 0) +
          (if z e.hi ≠ z e.lo then ‖v.ofLp (swapBits z e.hi e.lo)‖ ^ 2 else 0) -
          2 * (if z e.hi ≠ z e.lo then
            (⟪v.ofLp z, v.ofLp (swapBits z e.hi e.lo)⟫_ℂ).re else 0) := by
        intro z _
        split_ifs
        · have h := norm_sub_sq (𝕜 := ℂ) (v.ofLp z) (v.ofLp (swapBits z e.hi e.lo))
          change ‖v.ofLp z - v.ofLp (swapBits z e.hi e.lo)‖ ^ 2 =
            ‖v.ofLp z‖ ^ 2 - 2 * (⟪v.ofLp z, v.ofLp (swapBits z e.hi e.lo)⟫_ℂ).re +
              ‖v.ofLp (swapBits z e.hi e.lo)‖ ^ 2 at h
          linarith
        · ring
      rw [sum_congr rfl hsq, sum_sub_distrib, sum_add_distrib, ← mul_sum]
      have hinv : ∑ z ∈ weightLayer n k,
            (if z e.hi ≠ z e.lo then ‖v.ofLp (swapBits z e.hi e.lo)‖ ^ 2 else 0) =
          ∑ z ∈ weightLayer n k, (if z e.hi ≠ z e.lo then ‖v.ofLp z‖ ^ 2 else 0) := by
        refine Finset.sum_bij (fun z _ => swapBits z e.hi e.lo) ?_ ?_ ?_ ?_
        · intro z hz
          rw [mem_weightLayer, weight_swapBits]
          exact mem_weightLayer.mp hz
        · intro z₁ _ z₂ _ hEq
          have := congrArg (fun w => swapBits w e.hi e.lo) hEq
          simpa [swapBits_swapBits] using this
        · intro z hz
          refine ⟨swapBits z e.hi e.lo, ?_, swapBits_swapBits z e.hi e.lo⟩
          rw [mem_weightLayer, weight_swapBits]
          exact mem_weightLayer.mp hz
        · intro z _
          have hne : e.hi ≠ e.lo := e.lo_lt_hi.ne'
          have h1 : swapBits z e.hi e.lo e.hi = z e.lo := by simp [swapBits]
          have h2 : swapBits z e.hi e.lo e.lo = z e.hi := by simp [swapBits, hne.symm]
          rw [h1, h2]
          by_cases h : z e.hi ≠ z e.lo
          · have h' : z e.lo ≠ z e.hi := h.symm
            simp [h, h']
          · have h' : ¬ z e.lo ≠ z e.hi := fun hc => h hc.symm
            simp [h, h']
      rw [hinv]
      ring
    simp_rw [hsplit]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
    have hfirst : ∑ e : VertexPair n, ∑ z ∈ weightLayer n k,
          (if z e.hi ≠ z e.lo then ‖v.ofLp z‖ ^ 2 else 0) =
        ((k * (n - k) : ℕ) : ℝ) * ‖v‖ ^ 2 := by
      rw [sum_comm]
      have hterm : ∀ z ∈ weightLayer n k,
          ∑ e : VertexPair n, (if z e.hi ≠ z e.lo then ‖v.ofLp z‖ ^ 2 else 0) =
            ((k * (n - k) : ℕ) : ℝ) * ‖v.ofLp z‖ ^ 2 := by
        intro z hz
        rw [sum_ite, sum_const_zero, add_zero, sum_const, card_diff_vertexPairs hz, nsmul_eq_mul]
      rw [sum_congr rfl hterm, ← mul_sum]
      congr 1
      rw [EuclideanSpace.norm_sq_eq, ← sum_subset (subset_univ (weightLayer n k))]
      intro z _ hz
      rw [hsupp z hz, norm_zero, zero_pow two_ne_zero]
    have hsecond : -(∑ e : VertexPair n, ∑ z ∈ weightLayer n k,
          (if z e.hi ≠ z e.lo then (⟪v.ofLp z, v.ofLp (swapBits z e.hi e.lo)⟫_ℂ).re else 0)) =
        expectVal (cliqueInitialHamiltonian n) v := by
      rw [expectVal_eq_re_inner, PiLp.inner_apply, Complex.re_sum,
        ← sum_subset (subset_univ (weightLayer n k))]
      · rw [sum_comm, ← sum_neg_distrib]
        refine sum_congr rfl fun z _ => ?_
        rw [cliqueInitialHamiltonian_ofLp, inner_neg_right, Complex.neg_re, inner_sum,
          Complex.re_sum]
        congr 1
        refine sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      · intro z _ hz
        rw [hsupp z hz, inner_zero_left, Complex.zero_re]
    rw [hfirst]
    linarith [hsecond]
  linarith

end DickeStateAndInitialHamiltonian

section CostFunctionsAndDeformedAlgorithm

/-- Vertex subset `{i : Fin n | z i = true}` encoded by an `n`-bit string `z`. -/
def bitSupport {n : ℕ} (z : Fin n → Bool) : Finset (Fin n) :=
  univ.filter (fun i => z i = true)

/-- Cardinality of `bitSupport z` equals `weight z`. -/
theorem card_bitSupport {n : ℕ} (z : Fin n → Bool) : #(bitSupport z) = weight z := by
  rw [weight_eq_sum_toNat]
  have : ∀ i : Fin n, (z i).toNat = if z i = true then 1 else 0 := fun i => by cases z i <;> rfl
  simp [bitSupport, this]

/-- Number of ordered pairs `(hi, lo)` inside a vertex subset `S` equals `#S.choose 2`. -/
theorem card_vertexPairs_in_finset {n : ℕ} (S : Finset (Fin n)) :
    #{e : VertexPair n | e.hi ∈ S ∧ e.lo ∈ S} = (#S).choose 2 := by
  rw [← Finset.card_powersetCard 2 S]
  refine Finset.card_bij (fun e _ => ({e.lo, e.hi} : Finset (Fin n))) ?_ ?_ ?_
  · intro e he
    obtain ⟨hhi, hlo⟩ := (mem_filter.mp he).2
    rw [mem_powersetCard]
    refine ⟨?_, card_pair e.lo_lt_hi.ne⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · intro e₁ _ e₂ _ hEq
    have hlo : e₁.lo ∈ ({e₂.lo, e₂.hi} : Finset (Fin n)) := hEq ▸ mem_insert_self _ _
    have hhi : e₁.hi ∈ ({e₂.lo, e₂.hi} : Finset (Fin n)) :=
      hEq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hlo hhi
    have hlt₁ := e₁.lo_lt_hi
    have hlt₂ := e₂.lo_lt_hi
    rcases hlo with h1 | h1 <;> rcases hhi with h2 | h2
    · exfalso; rw [h1, h2] at hlt₁; exact lt_irrefl _ hlt₁
    · exact VertexPair.ext h2 h1
    · exfalso; rw [h1, h2] at hlt₁; exact lt_asymm hlt₁ hlt₂
    · exfalso; rw [h1, h2] at hlt₁; exact lt_irrefl _ hlt₁
  · intro t ht
    rw [mem_powersetCard] at ht
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp ht.2
    have ha : a ∈ S := ht.1 (mem_insert_self _ _)
    have hb : b ∈ S := ht.1 (mem_insert_of_mem (mem_singleton_self _))
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨⟨b, a, hlt⟩, ?_, rfl⟩
      rw [mem_filter]; exact ⟨mem_univ _, hb, ha⟩
    · refine ⟨⟨a, b, hgt⟩, ?_, pair_comm b a⟩
      rw [mem_filter]; exact ⟨mem_univ _, ha, hb⟩

/-- Childs et al. cost function `h_C(z) = ∑_{i > j} (1 - G_{ij}) z_i z_j`
(`eq: final Hamiltonian adiabatic clique in RG eg equation`, `main.tex:658-667`). -/
def childsCost {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (z : Fin n → Bool) : ℝ :=
  ∑ e : VertexPair n,
    (1 - if G.Adj e.hi e.lo then (1 : ℝ) else 0) * bitVal ℝ (z e.hi) * bitVal ℝ (z e.lo)

/-- Integer count of missing edges among the vertices selected by `z` (equals `h_C(z)`). -/
def childsCostNat {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (z : Fin n → Bool) : ℕ :=
  #{e : VertexPair n | ¬ G.Adj e.hi e.lo ∧ z e.hi = true ∧ z e.lo = true}

/-- `childsCost G z` equals the natural number count `childsCostNat G z` cast to `ℝ`. -/
theorem childsCost_eq_cast_nat {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : Fin n → Bool) :
    childsCost G z = (childsCostNat G z : ℝ) := by
  unfold childsCost childsCostNat
  have hterm : ∀ e : VertexPair n,
      (1 - if G.Adj e.hi e.lo then (1 : ℝ) else 0) * bitVal ℝ (z e.hi) * bitVal ℝ (z e.lo) =
        if ¬ G.Adj e.hi e.lo ∧ z e.hi = true ∧ z e.lo = true then (1 : ℝ) else 0 := by
    intro e
    by_cases hadj : G.Adj e.hi e.lo <;> cases h1 : z e.hi <;> cases h2 : z e.lo <;>
      simp [hadj, bitVal_true, bitVal_false]
  simp_rw [hterm]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]

/-- For `z` of Hamming weight `k`, `childsCostNat G z ≤ C(k, 2)` (`main.tex:672-673`). -/
theorem childsCostNat_le_choose_two {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {z : Fin n → Bool} (hz : z ∈ weightLayer n k) :
    childsCostNat G z ≤ k.choose 2 := by
  unfold childsCostNat
  have hsub : (univ.filter fun e : VertexPair n =>
        ¬ G.Adj e.hi e.lo ∧ z e.hi = true ∧ z e.lo = true) ⊆
      (univ.filter fun e : VertexPair n => e.hi ∈ bitSupport z ∧ e.lo ∈ bitSupport z) := by
    intro e he
    rw [mem_filter] at he ⊢
    exact ⟨mem_univ _, by simp [bitSupport, he.2.2.1], by simp [bitSupport, he.2.2.2]⟩
  calc #{e : VertexPair n | ¬ G.Adj e.hi e.lo ∧ z e.hi = true ∧ z e.lo = true}
      ≤ #{e : VertexPair n | e.hi ∈ bitSupport z ∧ e.lo ∈ bitSupport z} := card_le_card hsub
    _ = (#(bitSupport z)).choose 2 := card_vertexPairs_in_finset (bitSupport z)
    _ = k.choose 2 := by rw [card_bitSupport, mem_weightLayer.mp hz]

/-- Zero-cost characterization: for `z ∈ weightLayer n k`, `h_C(z) = 0` if and only if the
selected vertices form a `k`-clique in `G` (`main.tex:674-675`). -/
theorem childsCost_eq_zero_iff_isNClique {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {z : Fin n → Bool} (hz : z ∈ weightLayer n k) :
    childsCost G z = 0 ↔ G.IsNClique k (bitSupport z) := by
  rw [childsCost_eq_cast_nat, Nat.cast_eq_zero]
  unfold childsCostNat
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff, SimpleGraph.isNClique_iff]
  have hcard : #(bitSupport z) = k := by rw [card_bitSupport, mem_weightLayer.mp hz]
  simp only [hcard, and_true]
  constructor
  · intro hall a ha b hb hab
    have haz : z a = true := (mem_filter.mp ha).2
    have hbz : z b = true := (mem_filter.mp hb).2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · by_contra hnadj
      have hbad := hall (mem_univ ⟨b, a, hlt⟩)
      exact hbad ⟨fun h => hnadj (G.symm.symm b a h), hbz, haz⟩
    · by_contra hnadj
      have hbad := hall (mem_univ ⟨a, b, hgt⟩)
      exact hbad ⟨hnadj, haz, hbz⟩
  · intro hclique e _ ⟨hnadj, hhi, hlo⟩
    have h1 : e.hi ∈ bitSupport z := mem_filter.mpr ⟨mem_univ _, hhi⟩
    have h2 : e.lo ∈ bitSupport z := mem_filter.mpr ⟨mem_univ _, hlo⟩
    exact hnadj (hclique h1 h2 e.lo_lt_hi.ne')

/-- Deformed Boolean cost function `h(z) = (1 + h_C(z) - |1 - h_C(z)|) / 2`
(`eq: final Hamiltonian adiabatic clique in RG eg equation new form`, `main.tex:705-720`). -/
noncomputable def deformedCliqueCost {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : Fin n → Bool) : ℝ :=
  (1 + childsCost G z - |1 - childsCost G z|) / 2

/-- Identity `deformedCliqueCost G z = min (childsCost G z) 1` (`main.tex:721`). -/
theorem deformedCliqueCost_eq_min {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : Fin n → Bool) :
    deformedCliqueCost G z = min (childsCost G z) 1 := by
  unfold deformedCliqueCost
  by_cases h : childsCost G z ≤ 1
  · rw [min_eq_left h, abs_of_nonneg (by linarith)]
    ring
  · push Not at h
    rw [min_eq_right h.le, abs_of_neg (by linarith)]
    ring

/-- The deformed cost function is Boolean-valued: `0` when `h_C(z) = 0` and `1` otherwise
(`main.tex:723-726`). -/
theorem deformedCliqueCost_eq_ite {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : Fin n → Bool) :
    deformedCliqueCost G z = if childsCost G z = 0 then 0 else 1 := by
  rw [deformedCliqueCost_eq_min, childsCost_eq_cast_nat]
  cases h : childsCostNat G z with
  | zero => simp
  | succ m =>
    have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [min_eq_right hge1]
    simp only [hne, ↓reduceIte]

/-- Average of a cost function `h` over the Hamming-weight-`k` subspace `S_k`
(`eq: define average of moments in appendix`, `main.tex:1195-1210`). -/
noncomputable def dickeMean {n : ℕ} (k : ℕ) (h : (Fin n → Bool) → ℝ) : ℝ :=
  ((n.choose k : ℕ) : ℝ)⁻¹ * ∑ z ∈ weightLayer n k, h z

/-- Expectation value of a diagonal cost Hamiltonian in the Dicke state `|Φ₀⟩` equals its
arithmetic average over `S_k` (`main.tex:1192-1210`). -/
theorem expectVal_diagonalCostOp_dicke {n k : ℕ} (hk : k ≤ n) (h : (Fin n → Bool) → ℝ) :
    expectVal (diagonalCostOp h) (dickeState n k) = dickeMean k h := by
  have hcpos : (0 : ℝ) < (n.choose k : ℕ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  rw [expectVal_eq_re_inner, PiLp.inner_apply, Complex.re_sum,
    ← sum_subset (subset_univ (weightLayer n k))]
  · unfold dickeMean
    rw [mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [diagonalCostOp_ofLp, dickeState_ofLp]
    simp only [hz, ↓reduceIte, RCLike.inner_apply, map_inv₀, Complex.conj_ofReal]
    norm_cast
    have hsq : (Real.sqrt ((n.choose k : ℕ) : ℝ))⁻¹ *
        (Real.sqrt ((n.choose k : ℕ) : ℝ))⁻¹ = ((n.choose k : ℕ) : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hcpos.le]
    calc h z * (Real.sqrt ((n.choose k : ℕ) : ℝ))⁻¹ * (Real.sqrt ((n.choose k : ℕ) : ℝ))⁻¹
        = ((Real.sqrt ((n.choose k : ℕ) : ℝ))⁻¹ * (Real.sqrt ((n.choose k : ℕ) : ℝ))⁻¹) *
            h z := by ring
      _ = ((n.choose k : ℕ) : ℝ)⁻¹ * h z := by rw [hsq]
  · intro z _ hz
    rw [dickeState_ofLp]
    simp [hz]

/-- Second moment of a diagonal cost Hamiltonian in the Dicke state `|Φ₀⟩`. -/
theorem expectVal_diagonalCostOp_sq_dicke {n k : ℕ} (hk : k ≤ n) (h : (Fin n → Bool) → ℝ) :
    expectVal (diagonalCostOp h * diagonalCostOp h) (dickeState n k) =
      dickeMean k (fun z => (h z) ^ 2) := by
  rw [diagonalCostOp_mul_self, expectVal_diagonalCostOp_dicke hk]

/-- Exact bijection: the number of weight-`k` strings with `h_C(z) = 0` equals the number `M` of
`k`-cliques in `G`. -/
theorem card_weightLayer_zero_childsCost {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    #{z ∈ weightLayer n k | childsCost G z = 0} = #(G.cliqueFinset k) := by
  refine Finset.card_bij (fun z _ => bitSupport z) ?_ ?_ ?_
  · intro z hz
    rw [mem_filter] at hz
    rw [SimpleGraph.mem_cliqueFinset_iff]
    exact (childsCost_eq_zero_iff_isNClique G hz.1).mp hz.2
  · intro z₁ _ z₂ _ hEq
    ext i
    have hmem : i ∈ bitSupport z₁ ↔ i ∈ bitSupport z₂ := by rw [hEq]
    simp only [bitSupport, mem_filter, mem_univ, true_and] at hmem
    cases h1 : z₁ i <;> cases h2 : z₂ i <;> simp_all
  · intro s hs
    rw [SimpleGraph.mem_cliqueFinset_iff] at hs
    let z : Fin n → Bool := fun i => decide (i ∈ s)
    have hsupp : bitSupport z = s := by
      ext i; simp [bitSupport, z]
    have hz : z ∈ weightLayer n k := by
      rw [mem_weightLayer, ← card_bitSupport, hsupp]
      exact hs.card_eq
    refine ⟨z, ?_, hsupp⟩
    rw [mem_filter]
    exact ⟨hz, (childsCost_eq_zero_iff_isNClique G hz).mpr (hsupp ▸ hs)⟩

/-- Moments of the deformed `k`-clique Hamiltonian on the Dicke state (`main.tex:728-743`):
`h̄ = h²̄ = 1 - M / C(n, k)` where `M = #(G.cliqueFinset k)`. -/
theorem deformedClique_moments {n k : ℕ} (hk : k ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    expectVal (diagonalCostOp (deformedCliqueCost G)) (dickeState n k) =
        1 - (#(G.cliqueFinset k) : ℝ) / ((n.choose k : ℕ) : ℝ) ∧
      SatisfiesMomentsCondition (diagonalCostOp (deformedCliqueCost G)) (dickeState n k) := by
  have hcpos : (0 : ℝ) < (n.choose k : ℕ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hmean : dickeMean k (deformedCliqueCost G) =
      1 - (#(G.cliqueFinset k) : ℝ) / ((n.choose k : ℕ) : ℝ) := by
    unfold dickeMean
    have hsum : ∑ z ∈ weightLayer n k, deformedCliqueCost G z =
        ((n.choose k : ℕ) : ℝ) - (#(G.cliqueFinset k) : ℝ) := by
      simp_rw [deformedCliqueCost_eq_ite]
      rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
      have htot : #{z ∈ weightLayer n k | childsCost G z = 0} +
          #{z ∈ weightLayer n k | ¬ childsCost G z = 0} = #(weightLayer n k) := by
        have h := sum_filter_add_sum_filter_not (weightLayer n k) (fun z => childsCost G z = 0)
          (fun _ => (1 : ℕ))
        simpa using h
      rw [card_weightLayer, card_weightLayer_zero_childsCost] at htot
      have hle : #(G.cliqueFinset k) ≤ n.choose k := by omega
      have hsub : #{z ∈ weightLayer n k | ¬ childsCost G z = 0} =
          n.choose k - #(G.cliqueFinset k) := by omega
      rw [hsub, Nat.cast_sub hle]
    rw [hsum]
    field_simp [hcpos.ne']
  have hsq : dickeMean k (fun z => (deformedCliqueCost G z) ^ 2) =
      dickeMean k (deformedCliqueCost G) := by
    unfold dickeMean
    congr 1
    refine sum_congr rfl fun z _ => ?_
    simp only [deformedCliqueCost_eq_ite]
    split_ifs <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [expectVal_diagonalCostOp_dicke hk, hmean]
  · rw [satisfiesMomentsCondition_iff, expectVal_diagonalCostOp_sq_dicke hk,
      expectVal_diagonalCostOp_dicke hk, hsq]

/-- Exact quantum uncertainty and runtime lower bound `1 / δV_n ≥ √(C(n, k) / M)` for the
deformed `k`-clique adiabatic algorithm
(`eq: lower bound for adiabatic k clique in RG final form asymptotic`, `main.tex:744-750`). -/
theorem deformedClique_quantumUncertainty_and_bound {n k : ℕ} (hk : k ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hpos : 0 < #(G.cliqueFinset k)) (hlt : #(G.cliqueFinset k) < n.choose k) :
    quantumUncertainty (diagonalCostOp (deformedCliqueCost G)) (dickeState n k) =
        Real.sqrt (((#(G.cliqueFinset k) : ℝ) / ((n.choose k : ℕ) : ℝ)) *
          (1 - (#(G.cliqueFinset k) : ℝ) / ((n.choose k : ℕ) : ℝ))) ∧
      Real.sqrt (((n.choose k : ℕ) : ℝ) / (#(G.cliqueFinset k) : ℝ)) ≤
        (quantumUncertainty (diagonalCostOp (deformedCliqueCost G)) (dickeState n k))⁻¹ := by
  have hMpos : (0 : ℝ) < #(G.cliqueFinset k) := Nat.cast_pos.mpr hpos
  have hcpos : (0 : ℝ) < (n.choose k : ℕ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hltR : (#(G.cliqueFinset k) : ℝ) < ((n.choose k : ℕ) : ℝ) := by exact_mod_cast hlt
  have hfrac_pos : 0 < (#(G.cliqueFinset k) : ℝ) / ((n.choose k : ℕ) : ℝ) := div_pos hMpos hcpos
  have hsub_pos : 0 < 1 - (#(G.cliqueFinset k) : ℝ) / ((n.choose k : ℕ) : ℝ) := by
    rw [sub_pos, div_lt_one hcpos]; exact hltR
  obtain ⟨hmean, hmom⟩ := deformedClique_moments hk G
  have hδV : quantumUncertainty (diagonalCostOp (deformedCliqueCost G)) (dickeState n k) =
      Real.sqrt (((#(G.cliqueFinset k) : ℝ) / ((n.choose k : ℕ) : ℝ)) *
        (1 - (#(G.cliqueFinset k) : ℝ) / ((n.choose k : ℕ) : ℝ))) := by
    rw [quantumUncertainty_of_momentsCondition hmom, hmean]
    congr 1
    ring
  refine ⟨hδV, ?_⟩
  rw [hδV]
  have hle : ((#(G.cliqueFinset k) : ℝ) / ((n.choose k : ℕ) : ℝ)) *
      (1 - (#(G.cliqueFinset k) : ℝ) / ((n.choose k : ℕ) : ℝ)) ≤
      (#(G.cliqueFinset k) : ℝ) / ((n.choose k : ℕ) : ℝ) := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (((#(G.cliqueFinset k) : ℝ) / ((n.choose k : ℕ) : ℝ)) *
      (1 - (#(G.cliqueFinset k) : ℝ) / ((n.choose k : ℕ) : ℝ))) :=
    Real.sqrt_pos.mpr (mul_pos hfrac_pos hsub_pos)
  calc Real.sqrt (((n.choose k : ℕ) : ℝ) / (#(G.cliqueFinset k) : ℝ))
      = (Real.sqrt ((#(G.cliqueFinset k) : ℝ) / ((n.choose k : ℕ) : ℝ)))⁻¹ := by
        rw [← Real.sqrt_inv, inv_div]
    _ ≤ (Real.sqrt (((#(G.cliqueFinset k) : ℝ) / ((n.choose k : ℕ) : ℝ)) *
          (1 - (#(G.cliqueFinset k) : ℝ) / ((n.choose k : ℕ) : ℝ))))⁻¹ :=
        inv_anti₀ hsqrt_pos (Real.sqrt_le_sqrt hle)

/-- Asymptotic scaling of the `k`-clique lower bound for fixed `k` and fixed `M > 0`:
`√(C(n, k) / M) = Θ(n^{k/2})` as `n → ∞` (`main.tex:754-759`). -/
theorem clique_lower_bound_isTheta (k : ℕ) {M : ℝ} (hM : 0 < M) :
    (fun n : ℕ => Real.sqrt (((n.choose k : ℕ) : ℝ) / M)) =Θ[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((k : ℝ) / 2)) := by
  have hfac_pos : (0 : ℝ) < (k.factorial : ℕ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hchoose_bounds : ∀ n : ℕ, 2 * k ≤ n →
      (((n : ℝ) / 2) ^ k / (k.factorial : ℝ)) ≤ ((n.choose k : ℕ) : ℝ) ∧
        ((n.choose k : ℕ) : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
    intro n hn
    have hdesc_eq : ((n.choose k : ℕ) : ℝ) * (k.factorial : ℝ) = ((n.descFactorial k : ℕ) : ℝ) := by
      have h : n.choose k * k.factorial = n.descFactorial k := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      exact_mod_cast h
    have hdesc_upper : ((n.descFactorial k : ℕ) : ℝ) ≤ (n : ℝ) ^ k := by
      have : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
      exact_mod_cast this
    have hdesc_lower : ((n : ℝ) / 2) ^ k ≤ ((n.descFactorial k : ℕ) : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      have hpow : ((n : ℝ) / 2) ^ k = ∏ _i ∈ range k, ((n : ℝ) / 2) := by
        rw [prod_const, card_range]
      rw [hpow]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
      rw [mem_range] at hi
      have hle : i ≤ n := by omega
      rw [Nat.cast_sub hle]
      have hiR : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hi.le
      have hnR : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    constructor
    · rw [div_le_iff₀ hfac_pos, hdesc_eq]; exact hdesc_lower
    · rw [le_div_iff₀ hfac_pos, hdesc_eq]; exact hdesc_upper
  have hrpow : ∀ n : ℕ, 0 < n → Real.sqrt ((n : ℝ) ^ k) = (n : ℝ) ^ ((k : ℝ) / 2) := by
    intro n _
    have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_mul hnR]
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨Real.sqrt (1 / ((k.factorial : ℝ) * M)),
      eventually_atTop.mpr ⟨max (2 * k) 1, fun n hn => ?_⟩⟩
    have hn2k : 2 * k ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hup := (hchoose_bounds n hn2k).2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), ← hrpow n (by omega)]
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc ((n.choose k : ℕ) : ℝ) / M
        ≤ ((n : ℝ) ^ k / (k.factorial : ℝ)) / M := by gcongr
      _ = 1 / ((k.factorial : ℝ) * M) * (n : ℝ) ^ k := by ring
  · rw [Asymptotics.isBigO_iff]
    refine ⟨Real.sqrt ((2 : ℝ) ^ k * (k.factorial : ℝ) * M),
      eventually_atTop.mpr ⟨max (2 * k) 1, fun n hn => ?_⟩⟩
    have hn2k : 2 * k ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hlo := (hchoose_bounds n hn2k).1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), ← hrpow n (by omega)]
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc (n : ℝ) ^ k
        = (2 : ℝ) ^ k * (k.factorial : ℝ) * M *
            ((((n : ℝ) / 2) ^ k / (k.factorial : ℝ)) / M) := by
          rw [div_pow]
          field_simp [h2k.ne', hfac_pos.ne', hM.ne']
      _ ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * M * (((n.choose k : ℕ) : ℝ) / M) := by
          gcongr

/-- Specialization to the triangle-finding (`3`-clique) problem: `√(C(n, 3) / M) = Θ(n^{3/2})`
(`main.tex:760-767`). -/
theorem triangle_finding_lower_bound_isTheta {M : ℝ} (hM : 0 < M) :
    (fun n : ℕ => Real.sqrt (((n.choose 3 : ℕ) : ℝ) / M)) =Θ[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  simpa using clique_lower_bound_isTheta 3 hM

end CostFunctionsAndDeformedAlgorithm

section ErdosRenyiAndCombinatorialAnalysis

/-- Edge configuration `ω : VertexPair n → Bool` specifying an undirected graph on `Fin n`. -/
abbrev EdgeConfig (n : ℕ) := VertexPair n → Bool

/-- Undirected `SimpleGraph` on `Fin n` determined by an edge configuration `ω`. -/
@[expose] def graphOf {n : ℕ} (ω : EdgeConfig n) : SimpleGraph (Fin n) where
  Adj i j := (∃ h : j < i, ω ⟨i, j, h⟩ = true) ∨ (∃ h : i < j, ω ⟨j, i, h⟩ = true)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩

instance {n : ℕ} (ω : EdgeConfig n) : DecidableRel (graphOf ω).Adj :=
  fun i j =>
    if h1 : j < i then
      if hω : ω ⟨i, j, h1⟩ = true then isTrue (Or.inl ⟨h1, hω⟩)
      else isFalse (fun h => h.elim (fun ⟨_, h⟩ => hω h) (fun ⟨h2, _⟩ => lt_asymm h1 h2))
    else if h2 : i < j then
      if hω : ω ⟨j, i, h2⟩ = true then isTrue (Or.inr ⟨h2, hω⟩)
      else isFalse (fun h => h.elim (fun ⟨h1', _⟩ => h1 h1') (fun ⟨_, h⟩ => hω h))
    else isFalse (fun h => h.elim (fun ⟨h1', _⟩ => h1 h1') (fun ⟨h2', _⟩ => h2 h2'))

/-- On any `VertexPair n`, adjacency in `graphOf ω` is equivalent to `ω e = true`. -/
theorem graphOf_adj_pair {n : ℕ} (ω : EdgeConfig n) (e : VertexPair n) :
    (graphOf ω).Adj e.hi e.lo ↔ ω e = true := by
  constructor
  · rintro (⟨_, h⟩ | ⟨h2, _⟩)
    · exact h
    · exact absurd e.lo_lt_hi (lt_asymm h2)
  · intro h
    exact Or.inl ⟨e.lo_lt_hi, h⟩

/-- Erdős–Rényi `G(n, p)` probability mass `∏_e p^{ω e} (1 - p)^{1 - ω e}` on `EdgeConfig n`
(Supplemental Material Section S5, `main.tex:1219-1233`). -/
def erWeight {n : ℕ} (p : ℝ) (ω : EdgeConfig n) : ℝ :=
  ∏ e : VertexPair n, if ω e then p else (1 - p)

/-- Expectation `𝔼_{G ~ G(n, p)}[X(G)]` over the finite Erdős–Rényi space `EdgeConfig n`. -/
def erExpect {n : ℕ} (p : ℝ) (X : EdgeConfig n → ℝ) : ℝ :=
  ∑ ω : EdgeConfig n, erWeight p ω * X ω

/-- Product-factorization helper for `erExpect`: for any product functional `∏_e f e (ω e)`,
its expectation equals `∏_e (p * f e true + (1 - p) * f e false)`. -/
theorem erExpect_prod {n : ℕ} (p : ℝ) (f : VertexPair n → Bool → ℝ) :
    erExpect p (fun ω => ∏ e : VertexPair n, f e (ω e)) =
      ∏ e : VertexPair n, (p * f e true + (1 - p) * f e false) := by
  unfold erExpect erWeight
  have hmul : ∀ ω : EdgeConfig n,
      (∏ e : VertexPair n, if ω e then p else (1 - p)) *
          (∏ e : VertexPair n, f e (ω e)) =
        ∏ e : VertexPair n, (if ω e then p else (1 - p)) * f e (ω e) := fun ω =>
    (prod_mul_distrib).symm
  simp_rw [hmul]
  let g : VertexPair n → Bool → ℝ := fun e b => (if b then p else (1 - p)) * f e b
  change (∑ ω : EdgeConfig n, ∏ e : VertexPair n, g e (ω e)) = _
  rw [← Fintype.prod_sum g]
  refine prod_congr rfl fun e _ => ?_
  simp [g]

/-- Total probability mass `∑_ω erWeight p ω = 1`. -/
theorem sum_erWeight {n : ℕ} (p : ℝ) : ∑ ω : EdgeConfig n, erWeight p ω = 1 := by
  have h := erExpect_prod (n := n) p (fun _ _ => (1 : ℝ))
  simp only [erExpect, prod_const_one, mul_one, add_sub_cancel] at h
  exact h

/-- Single-edge expectation `𝔼[G_{ij}] = p` (`eq: average of G`, `main.tex:1231`). -/
theorem erExpect_edge {n : ℕ} (p : ℝ) (e : VertexPair n) :
    erExpect p (fun ω => bitVal ℝ (ω e)) = p := by
  have hfunc : (fun ω : EdgeConfig n => bitVal ℝ (ω e)) =
      (fun ω => ∏ e' : VertexPair n, if e' = e then bitVal ℝ (ω e') else 1) := by
    ext ω
    simp
  rw [hfunc, erExpect_prod (n := n) p (fun e' b => if e' = e then bitVal ℝ b else 1)]
  have hterm : ∀ e' : VertexPair n,
      (p * (if e' = e then bitVal ℝ true else 1) +
        (1 - p) * (if e' = e then bitVal ℝ false else 1)) =
        if e' = e then p else 1 := by
    intro e'
    by_cases h : e' = e
    · simp [h, bitVal_true, bitVal_false]
    · simp [h]
  simp_rw [hterm]
  simp

/-- Diagonal edge-product expectation `𝔼[G_{ij}²] = p` (`main.tex:1417-1424`). -/
theorem erExpect_edge_sq {n : ℕ} (p : ℝ) (e : VertexPair n) :
    erExpect p (fun ω => bitVal ℝ (ω e) * bitVal ℝ (ω e)) = p := by
  have hsq : ∀ ω : EdgeConfig n, bitVal ℝ (ω e) * bitVal ℝ (ω e) = bitVal ℝ (ω e) := by
    intro ω; cases ω e <;> simp [bitVal_true, bitVal_false]
  simp_rw [hsq]
  exact erExpect_edge p e

/-- Independent distinct-edge product expectation `𝔼[G_{i'j'} G_{ij}] = p²` for distinct edges
(`main.tex:1420-1427`). -/
theorem erExpect_edge_mul_of_ne {n : ℕ} (p : ℝ) {e₁ e₂ : VertexPair n} (hne : e₁ ≠ e₂) :
    erExpect p (fun ω => bitVal ℝ (ω e₁) * bitVal ℝ (ω e₂)) = p ^ 2 := by
  have hfunc : (fun ω : EdgeConfig n => bitVal ℝ (ω e₁) * bitVal ℝ (ω e₂)) =
      (fun ω => ∏ e : VertexPair n,
        if e = e₁ then bitVal ℝ (ω e) else if e = e₂ then bitVal ℝ (ω e) else 1) := by
    ext ω
    rw [← mul_prod_erase _ _ (mem_univ e₁)]
    have h1 : (if e₁ = e₁ then bitVal ℝ (ω e₁) else if e₁ = e₂ then bitVal ℝ (ω e₁) else 1) =
        bitVal ℝ (ω e₁) := by simp
    rw [h1]
    congr 1
    have he2 : e₂ ∈ univ.erase e₁ := mem_erase.mpr ⟨hne.symm, mem_univ e₂⟩
    rw [← mul_prod_erase _ _ he2]
    have h2 : (if e₂ = e₁ then bitVal ℝ (ω e₂) else if e₂ = e₂ then bitVal ℝ (ω e₂) else 1) =
        bitVal ℝ (ω e₂) := by simp [hne.symm]
    rw [h2]
    have hrest : ∏ e ∈ (univ.erase e₁).erase e₂,
        (if e = e₁ then bitVal ℝ (ω e) else if e = e₂ then bitVal ℝ (ω e) else 1) = 1 := by
      refine prod_eq_one fun e he => ?_
      have hne2 : e ≠ e₂ := (mem_erase.mp he).1
      have hne1 : e ≠ e₁ := (mem_erase.mp (mem_erase.mp he).2).1
      simp [hne1, hne2]
    rw [hrest, mul_one]
  rw [hfunc, erExpect_prod (n := n) p
    (fun e b => if e = e₁ then bitVal ℝ b else if e = e₂ then bitVal ℝ b else 1)]
  rw [← mul_prod_erase _ _ (mem_univ e₁)]
  have h1 : p * (if e₁ = e₁ then bitVal ℝ true else if e₁ = e₂ then bitVal ℝ true else 1) +
      (1 - p) * (if e₁ = e₁ then bitVal ℝ false else if e₁ = e₂ then bitVal ℝ false else 1) =
      p := by simp [bitVal_true, bitVal_false]
  rw [h1]
  have he2 : e₂ ∈ univ.erase e₁ := mem_erase.mpr ⟨hne.symm, mem_univ e₂⟩
  rw [← mul_prod_erase _ _ he2]
  have h2 : p * (if e₂ = e₁ then bitVal ℝ true else if e₂ = e₂ then bitVal ℝ true else 1) +
      (1 - p) * (if e₂ = e₁ then bitVal ℝ false else if e₂ = e₂ then bitVal ℝ false else 1) =
      p := by simp [hne.symm, bitVal_true, bitVal_false]
  rw [h2]
  have hrest : ∏ e ∈ (univ.erase e₁).erase e₂,
      (p * (if e = e₁ then bitVal ℝ true else if e = e₂ then bitVal ℝ true else 1) +
        (1 - p) * (if e = e₁ then bitVal ℝ false else if e = e₂ then bitVal ℝ false else 1)) =
      1 := by
    refine prod_eq_one fun e he => ?_
    have hne2 : e ≠ e₂ := (mem_erase.mp he).1
    have hne1 : e ≠ e₁ := (mem_erase.mp (mem_erase.mp he).2).1
    simp [hne1, hne2]
  rw [hrest, mul_one, sq]

/-- Rewrite `childsCost (graphOf ω) z` directly in terms of `ω e`. -/
private lemma childsCost_graphOf {n : ℕ} (ω : EdgeConfig n) (z : Fin n → Bool) :
    childsCost (graphOf ω) z =
      ∑ e : VertexPair n,
        (1 - bitVal ℝ (ω e)) * (bitVal ℝ (z e.hi) * bitVal ℝ (z e.lo)) := by
  unfold childsCost
  refine sum_congr rfl fun e _ => ?_
  rw [mul_assoc]
  congr 1
  by_cases h : (graphOf ω).Adj e.hi e.lo
  · have hω : ω e = true := (graphOf_adj_pair ω e).mp h
    simp [h, hω, bitVal_true]
  · have hω : ω e = false := by
      cases hval : ω e
      · rfl
      · exact absurd ((graphOf_adj_pair ω e).mpr hval) h
    simp [h, hω, bitVal_false]

/-- Helper: `∑ e : VertexPair n, bitVal ℝ (z e.hi) * bitVal ℝ (z e.lo) = C(k, 2)` for
`z ∈ weightLayer n k` (`main.tex:1267-1279`). -/
private lemma sum_vertexPair_bitVal {n k : ℕ} {z : Fin n → Bool} (hz : z ∈ weightLayer n k) :
    ∑ e : VertexPair n, bitVal ℝ (z e.hi) * bitVal ℝ (z e.lo) = ((k.choose 2 : ℕ) : ℝ) := by
  have hterm : ∀ e : VertexPair n,
      bitVal ℝ (z e.hi) * bitVal ℝ (z e.lo) =
        if e.hi ∈ bitSupport z ∧ e.lo ∈ bitSupport z then (1 : ℝ) else 0 := by
    intro e
    cases h1 : z e.hi <;> cases h2 : z e.lo <;> simp [bitSupport, bitVal_true, bitVal_false, h1, h2]
  simp_rw [hterm]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, card_vertexPairs_in_finset, card_bitSupport,
    mem_weightLayer.mp hz, nsmul_eq_mul, mul_one]

/-- Mean-field first moment (`eq: average of cost function from the first approach`,
`main.tex:1234-1301`): `𝔼[h̄_C] = (1 - p) L_k` where `L_k = C(k, 2)`. -/
theorem erExpect_childsCost_mean {n k : ℕ} (hk : k ≤ n) (p : ℝ) :
    erExpect p (fun ω : EdgeConfig n => dickeMean k (childsCost (graphOf ω))) =
      (1 - p) * ((k.choose 2 : ℕ) : ℝ) := by
  have hcpos : (0 : ℝ) < (n.choose k : ℕ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  unfold erExpect dickeMean
  simp_rw [childsCost_graphOf]
  have hswap : ∑ ω : EdgeConfig n, erWeight p ω * (((n.choose k : ℕ) : ℝ)⁻¹ *
      ∑ z ∈ weightLayer n k, ∑ e : VertexPair n,
        (1 - bitVal ℝ (ω e)) * (bitVal ℝ (z e.hi) * bitVal ℝ (z e.lo))) =
      ((n.choose k : ℕ) : ℝ)⁻¹ * ∑ z ∈ weightLayer n k, ∑ ω : EdgeConfig n,
        erWeight p ω * ∑ e : VertexPair n,
          (1 - bitVal ℝ (ω e)) * (bitVal ℝ (z e.hi) * bitVal ℝ (z e.lo)) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_left_comm, mul_sum]
  rw [hswap]
  have hinner : ∀ z ∈ weightLayer n k,
      ∑ ω : EdgeConfig n, erWeight p ω *
          ∑ e : VertexPair n, (1 - bitVal ℝ (ω e)) * (bitVal ℝ (z e.hi) * bitVal ℝ (z e.lo)) =
        (1 - p) * ((k.choose 2 : ℕ) : ℝ) := by
    intro z hz
    simp_rw [mul_sum]
    rw [sum_comm]
    have he : ∀ e : VertexPair n,
        ∑ ω : EdgeConfig n,
            erWeight p ω * ((1 - bitVal ℝ (ω e)) * (bitVal ℝ (z e.hi) * bitVal ℝ (z e.lo))) =
          (1 - p) * (bitVal ℝ (z e.hi) * bitVal ℝ (z e.lo)) := by
      intro e
      have hre : ∀ ω : EdgeConfig n,
          erWeight p ω * ((1 - bitVal ℝ (ω e)) * (bitVal ℝ (z e.hi) * bitVal ℝ (z e.lo))) =
            (erWeight p ω - erWeight p ω * bitVal ℝ (ω e)) *
              (bitVal ℝ (z e.hi) * bitVal ℝ (z e.lo)) := fun ω => by ring
      simp_rw [hre]
      rw [← sum_mul, sum_sub_distrib, sum_erWeight]
      have hedge : ∑ ω : EdgeConfig n, erWeight p ω * bitVal ℝ (ω e) = p := erExpect_edge p e
      rw [hedge]
    simp_rw [he]
    rw [← mul_sum, sum_vertexPair_bitVal hz]
  rw [sum_congr rfl hinner, sum_const, card_weightLayer, nsmul_eq_mul]
  field_simp [hcpos.ne']

/-- Mean-field second moment (`eq: average of cost function square from the first approach`,
`main.tex:1303-1470`): `𝔼[h̄_C²] = (1 - p)² L_k² + p (1 - p) L_k` where `L_k = C(k, 2)`. -/
theorem erExpect_childsCost_sq_mean {n k : ℕ} (hk : k ≤ n) (p : ℝ) :
    erExpect p (fun ω : EdgeConfig n => dickeMean k (fun z => (childsCost (graphOf ω) z) ^ 2)) =
      (1 - p) ^ 2 * ((k.choose 2 : ℕ) : ℝ) ^ 2 + p * (1 - p) * ((k.choose 2 : ℕ) : ℝ) := by
  have hcpos : (0 : ℝ) < (n.choose k : ℕ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  unfold erExpect dickeMean
  simp_rw [childsCost_graphOf]
  have hswap : ∑ ω : EdgeConfig n, erWeight p ω * (((n.choose k : ℕ) : ℝ)⁻¹ *
      ∑ z ∈ weightLayer n k, (∑ e : VertexPair n,
        (1 - bitVal ℝ (ω e)) * (bitVal ℝ (z e.hi) * bitVal ℝ (z e.lo))) ^ 2) =
      ((n.choose k : ℕ) : ℝ)⁻¹ * ∑ z ∈ weightLayer n k, ∑ ω : EdgeConfig n,
        erWeight p ω * (∑ e : VertexPair n,
          (1 - bitVal ℝ (ω e)) * (bitVal ℝ (z e.hi) * bitVal ℝ (z e.lo))) ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_left_comm, mul_sum]
  rw [hswap]
  have hinner : ∀ z ∈ weightLayer n k,
      ∑ ω : EdgeConfig n, erWeight p ω *
          (∑ e : VertexPair n,
            (1 - bitVal ℝ (ω e)) * (bitVal ℝ (z e.hi) * bitVal ℝ (z e.lo))) ^ 2 =
        (1 - p) ^ 2 * ((k.choose 2 : ℕ) : ℝ) ^ 2 + p * (1 - p) * ((k.choose 2 : ℕ) : ℝ) := by
    intro z hz
    set b : VertexPair n → ℝ := fun e => bitVal ℝ (z e.hi) * bitVal ℝ (z e.lo)
    have hb_sq : ∀ e : VertexPair n, b e * b e = b e := fun e => by
      simp only [b]; cases z e.hi <;> cases z e.lo <;> simp [bitVal_true, bitVal_false]
    have hb_sum : ∑ e : VertexPair n, b e = ((k.choose 2 : ℕ) : ℝ) := sum_vertexPair_bitVal hz
    have hexpand : ∀ ω : EdgeConfig n,
        erWeight p ω * (∑ e : VertexPair n, (1 - bitVal ℝ (ω e)) * b e) ^ 2 =
          ∑ e₁ : VertexPair n, ∑ e₂ : VertexPair n,
            erWeight p ω * ((1 - bitVal ℝ (ω e₁)) * (1 - bitVal ℝ (ω e₂)) * (b e₁ * b e₂)) := by
      intro ω
      rw [sq, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun e₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun e₂ _ => ?_
      ring
    rw [sum_congr rfl fun ω _ => hexpand ω]
    rw [sum_comm]
    have he1 : ∀ e₁ : VertexPair n,
        ∑ ω : EdgeConfig n, ∑ e₂ : VertexPair n,
            erWeight p ω * ((1 - bitVal ℝ (ω e₁)) * (1 - bitVal ℝ (ω e₂)) * (b e₁ * b e₂)) =
          (1 - p) * b e₁ +
            (1 - p) ^ 2 * (b e₁ * (((k.choose 2 : ℕ) : ℝ) - b e₁)) := by
      intro e₁
      rw [sum_comm, ← add_sum_erase _ _ (mem_univ e₁)]
      have hdiag : ∑ ω : EdgeConfig n,
            erWeight p ω * ((1 - bitVal ℝ (ω e₁)) * (1 - bitVal ℝ (ω e₁)) * (b e₁ * b e₁)) =
          (1 - p) * b e₁ := by
        have hre : ∀ ω : EdgeConfig n,
            erWeight p ω * ((1 - bitVal ℝ (ω e₁)) * (1 - bitVal ℝ (ω e₁)) * (b e₁ * b e₁)) =
              (erWeight p ω - erWeight p ω * bitVal ℝ (ω e₁)) * b e₁ := by
          intro ω
          rw [hb_sq e₁]
          cases ω e₁ <;> simp [bitVal_true, bitVal_false]
        simp_rw [hre]
        rw [← sum_mul, sum_sub_distrib, sum_erWeight]
        have hedge : ∑ ω : EdgeConfig n, erWeight p ω * bitVal ℝ (ω e₁) = p := erExpect_edge p e₁
        rw [hedge]
      have hoff : ∑ e₂ ∈ univ.erase e₁, ∑ ω : EdgeConfig n,
            erWeight p ω * ((1 - bitVal ℝ (ω e₁)) * (1 - bitVal ℝ (ω e₂)) * (b e₁ * b e₂)) =
          (1 - p) ^ 2 * (b e₁ * (((k.choose 2 : ℕ) : ℝ) - b e₁)) := by
        have hterm : ∀ e₂ ∈ univ.erase e₁,
            ∑ ω : EdgeConfig n,
              erWeight p ω * ((1 - bitVal ℝ (ω e₁)) * (1 - bitVal ℝ (ω e₂)) * (b e₁ * b e₂)) =
              (1 - p) ^ 2 * (b e₁ * b e₂) := by
          intro e₂ he₂
          have hne : e₁ ≠ e₂ := (mem_erase.mp he₂).1.symm
          have hre : ∀ ω : EdgeConfig n,
              erWeight p ω * ((1 - bitVal ℝ (ω e₁)) * (1 - bitVal ℝ (ω e₂)) * (b e₁ * b e₂)) =
                (erWeight p ω - erWeight p ω * bitVal ℝ (ω e₁) - erWeight p ω * bitVal ℝ (ω e₂) +
                  erWeight p ω * (bitVal ℝ (ω e₁) * bitVal ℝ (ω e₂))) * (b e₁ * b e₂) :=
            fun ω => by ring
          simp_rw [hre]
          rw [← sum_mul, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_erWeight]
          have h1 : ∑ ω : EdgeConfig n, erWeight p ω * bitVal ℝ (ω e₁) = p := erExpect_edge p e₁
          have h2 : ∑ ω : EdgeConfig n, erWeight p ω * bitVal ℝ (ω e₂) = p := erExpect_edge p e₂
          have h12 : ∑ ω : EdgeConfig n,
              erWeight p ω * (bitVal ℝ (ω e₁) * bitVal ℝ (ω e₂)) = p ^ 2 :=
            erExpect_edge_mul_of_ne p hne
          rw [h1, h2, h12]
          ring
        rw [sum_congr rfl hterm, ← mul_sum, ← mul_sum]
        have herase : ∑ e₂ ∈ univ.erase e₁, b e₂ = ((k.choose 2 : ℕ) : ℝ) - b e₁ := by
          have := add_sum_erase univ b (mem_univ e₁)
          linarith [hb_sum]
        rw [herase]
      rw [hdiag, hoff]
    simp_rw [he1]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hb_sum]
    have hrem : ∑ e₁ : VertexPair n, b e₁ * (((k.choose 2 : ℕ) : ℝ) - b e₁) =
        ((k.choose 2 : ℕ) : ℝ) ^ 2 - ((k.choose 2 : ℕ) : ℝ) := by
      have hterm : ∀ e₁ : VertexPair n,
          b e₁ * (((k.choose 2 : ℕ) : ℝ) - b e₁) = b e₁ * ((k.choose 2 : ℕ) : ℝ) - b e₁ := by
        intro e₁; rw [mul_sub, hb_sq e₁]
      simp_rw [hterm]
      rw [sum_sub_distrib, ← sum_mul, hb_sum, sq]
    rw [hrem]
    ring
  rw [sum_congr rfl hinner, sum_const, card_weightLayer, nsmul_eq_mul]
  field_simp [hcpos.ne']

/-- At `p = 1 / 2`, `𝔼[h̄_C] = L_k / 2` and `𝔼[h̄_C²] = (L_k + 1) L_k / 4` (`main.tex:683-685`). -/
theorem erExpect_childsCost_half {n k : ℕ} (hk : k ≤ n) :
    erExpect (1 / 2 : ℝ) (fun ω : EdgeConfig n => dickeMean k (childsCost (graphOf ω))) =
        ((k.choose 2 : ℕ) : ℝ) / 2 ∧
      erExpect (1 / 2 : ℝ)
          (fun ω : EdgeConfig n => dickeMean k (fun z => (childsCost (graphOf ω) z) ^ 2)) =
        (((k.choose 2 : ℕ) : ℝ) + 1) * ((k.choose 2 : ℕ) : ℝ) / 4 := by
  rw [erExpect_childsCost_mean hk, erExpect_childsCost_sq_mean hk]
  constructor <;> ring

/-- Mean-field quantum uncertainty `√(𝔼[h̄_C²] - (𝔼[h̄_C])²) = √(p (1 - p) L_k)`
(`main.tex:1471-1476`, independent of `n`). -/
theorem meanField_uncertainty {n k : ℕ} (hk : k ≤ n) (p : ℝ) :
    Real.sqrt
        (erExpect p
            (fun ω : EdgeConfig n => dickeMean k (fun z => (childsCost (graphOf ω) z) ^ 2)) -
          (erExpect p (fun ω : EdgeConfig n => dickeMean k (childsCost (graphOf ω)))) ^ 2) =
      Real.sqrt (p * (1 - p) * ((k.choose 2 : ℕ) : ℝ)) := by
  rw [erExpect_childsCost_sq_mean hk, erExpect_childsCost_mean hk]
  congr 1
  ring

/-- Ratio of mean-field lower bounds for `k = 5` and `k = 6`:
`√(1 / L_5) / √(1 / L_6) = √(15 / 10)` (`main.tex:701`). -/
theorem meanField_ratio_five_six :
    Real.sqrt (1 / ((Nat.choose 5 2 : ℕ) : ℝ)) / Real.sqrt (1 / ((Nat.choose 6 2 : ℕ) : ℝ)) =
      Real.sqrt (15 / 10 : ℝ) := by
  have h5 : Nat.choose 5 2 = 10 := by decide
  have h6 : Nat.choose 6 2 = 15 := by decide
  rw [h5, h6, ← Real.sqrt_div (by norm_num)]
  norm_num

/-- Rescaling `h_C(z) ↦ h_C(z) / L_k` yields strictly positive mean-field uncertainty
`√(p(1-p) / L_k)` and inverse `√(L_k / (p(1-p)))` (`main.tex:1487-1495`). -/
theorem meanField_rescaled_uncertainty {n k : ℕ} (hk : k ≤ n) (hk2 : 2 ≤ k)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let L : ℝ := ((k.choose 2 : ℕ) : ℝ)
    let δV : ℝ := Real.sqrt
        (erExpect p
            (fun ω : EdgeConfig n => dickeMean k (fun z => (childsCost (graphOf ω) z / L) ^ 2)) -
          (erExpect p
            (fun ω : EdgeConfig n => dickeMean k (fun z => childsCost (graphOf ω) z / L))) ^ 2)
    0 < δV ∧ δV⁻¹ = Real.sqrt (L / (p * (1 - p))) := by
  intro L δV
  have hLpos : 0 < L := Nat.cast_pos.mpr (Nat.choose_pos hk2)
  have h1 : erExpect p
      (fun ω : EdgeConfig n => dickeMean k (fun z => childsCost (graphOf ω) z / L)) =
      erExpect p (fun ω : EdgeConfig n => dickeMean k (childsCost (graphOf ω))) / L := by
    unfold erExpect dickeMean
    rw [sum_div]
    refine sum_congr rfl fun ω _ => ?_
    simp_rw [div_eq_mul_inv, ← sum_mul]
    ring
  have h2 : erExpect p
      (fun ω : EdgeConfig n => dickeMean k (fun z => (childsCost (graphOf ω) z / L) ^ 2)) =
      erExpect p (fun ω : EdgeConfig n => dickeMean k (fun z => (childsCost (graphOf ω) z) ^ 2)) /
        L ^ 2 := by
    unfold erExpect dickeMean
    rw [sum_div]
    refine sum_congr rfl fun ω _ => ?_
    simp_rw [div_pow, div_eq_mul_inv, ← sum_mul]
    ring
  have hδV : δV = Real.sqrt (p * (1 - p) / L) := by
    simp only [δV, h1, h2, erExpect_childsCost_sq_mean hk, erExpect_childsCost_mean hk]
    congr 1
    field_simp [hLpos.ne']
    ring
  rw [hδV]
  refine ⟨Real.sqrt_pos.mpr (div_pos (mul_pos hp0 (sub_pos.mpr hp1)) hLpos), ?_⟩
  rw [← Real.sqrt_inv, inv_div]

/-- Combinatorial multiplicity `m_α = p^{L_k - α} (1 - p)^α C(L_k, α) C(n, k)`
(Supplemental Material Section S5.2, `main.tex:1510-1513`). -/
def cliqueMultiplicity (n k : ℕ) (p : ℝ) (α : ℕ) : ℝ :=
  p ^ (k.choose 2 - α) * (1 - p) ^ α * (((k.choose 2).choose α : ℕ) : ℝ) *
    ((n.choose k : ℕ) : ℝ)

/-- Probabilistic bridge for Section S5.2: under Erdős–Rényi `G(n, p)`, the expected number of
weight-`k` bit strings with cost `h_C(z) = α` equals `cliqueMultiplicity n k p α`
(`main.tex:1508-1513`). -/
theorem erExpect_card_childsCostNat_eq {n k : ℕ} (p : ℝ) (α : ℕ) :
    erExpect p (fun ω => (#{z ∈ weightLayer n k | childsCostNat (graphOf ω) z = α} : ℝ)) =
      cliqueMultiplicity n k p α := by
  unfold erExpect
  have hcard_sum : ∀ ω : EdgeConfig n,
      (#{z ∈ weightLayer n k | childsCostNat (graphOf ω) z = α} : ℝ) =
        ∑ z ∈ weightLayer n k, if childsCostNat (graphOf ω) z = α then (1 : ℝ) else 0 := fun ω => by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hcard_sum, mul_sum]
  rw [sum_comm]
  have hz_term : ∀ z ∈ weightLayer n k,
      ∑ ω : EdgeConfig n,
          erWeight p ω * (if childsCostNat (graphOf ω) z = α then (1 : ℝ) else 0) =
        p ^ (k.choose 2 - α) * (1 - p) ^ α * (((k.choose 2).choose α : ℕ) : ℝ) := by
    intro z hz
    let Ez : Finset (VertexPair n) :=
      univ.filter (fun e => e.hi ∈ bitSupport z ∧ e.lo ∈ bitSupport z)
    have hEz_card : #Ez = k.choose 2 := by
      rw [card_vertexPairs_in_finset, card_bitSupport, mem_weightLayer.mp hz]
    -- Partition over the exact subset `A ∈ Ez.powersetCard α` of absent edges in `Ez`.
    have hind : ∀ ω : EdgeConfig n,
        (if childsCostNat (graphOf ω) z = α then (1 : ℝ) else 0) =
          ∑ A ∈ Ez.powersetCard α,
            ∏ e : VertexPair n,
              if e ∈ A then (if ω e = false then (1 : ℝ) else 0)
              else if e ∈ Ez then (if ω e = true then (1 : ℝ) else 0)
              else 1 := by
      intro ω
      let B : Finset (VertexPair n) := Ez.filter (fun e => ω e = false)
      have hcostB : childsCostNat (graphOf ω) z = #B := by
        unfold childsCostNat
        congr 1
        ext e
        simp only [B, Ez, mem_filter, mem_univ, true_and, bitSupport, graphOf_adj_pair]
        cases ω e <;> simp
      have hprod_eq : ∀ A ∈ Ez.powersetCard α,
          (∏ e : VertexPair n,
            if e ∈ A then (if ω e = false then (1 : ℝ) else 0)
            else if e ∈ Ez then (if ω e = true then (1 : ℝ) else 0)
            else 1) = if A = B then (1 : ℝ) else 0 := by
        intro A hA
        rw [mem_powersetCard] at hA
        by_cases hAB : A = B
        · subst hAB
          simp only [↓reduceIte]
          refine prod_eq_one fun e _ => ?_
          by_cases heB : e ∈ B
          · have hω : ω e = false := (mem_filter.mp heB).2
            simp [heB, hω]
          · by_cases heEz : e ∈ Ez
            · have hω : ω e = true := by
                cases hval : ω e
                · exact absurd (mem_filter.mpr ⟨heEz, hval⟩) heB
                · rfl
              simp [heB, heEz, hω]
            · simp [heB, heEz]
        · simp only [hAB, ↓reduceIte]
          have hex : ∃ e : VertexPair n, (e ∈ A ∧ ω e = true) ∨ (e ∈ Ez ∧ e ∉ A ∧ ω e = false) := by
            by_contra hall
            push Not at hall
            apply hAB
            ext e
            simp only [B, mem_filter]
            constructor
            · intro heA
              refine ⟨hA.1 heA, ?_⟩
              cases hval : ω e
              · rfl
              · exact absurd hval ((hall e).1 heA)
            · rintro ⟨heEz, hωf⟩
              by_contra heA
              exact (hall e).2 heEz heA hωf
          obtain ⟨e₀, he₀⟩ := hex
          refine prod_eq_zero (mem_univ e₀) ?_
          rcases he₀ with ⟨heA, hωt⟩ | ⟨heEz, heA, hωf⟩
          · simp [heA, hωt]
          · simp [heA, heEz, hωf]
      rw [sum_congr rfl hprod_eq, hcostB]
      by_cases hBc : #B = α
      · have hBmem : B ∈ Ez.powersetCard α :=
          mem_powersetCard.mpr ⟨filter_subset _ _, hBc⟩
        simp [hBc, hBmem]
      · have hBnot : B ∉ Ez.powersetCard α := fun h => hBc (mem_powersetCard.mp h).2
        simp [hBc, hBnot]
    simp_rw [hind, mul_sum]
    rw [sum_comm]
    have hA_term : ∀ A ∈ Ez.powersetCard α,
        ∑ ω : EdgeConfig n, erWeight p ω *
            (∏ e : VertexPair n,
              if e ∈ A then (if ω e = false then (1 : ℝ) else 0)
              else if e ∈ Ez then (if ω e = true then (1 : ℝ) else 0)
              else 1) =
          p ^ (k.choose 2 - α) * (1 - p) ^ α := by
      intro A hA
      have hpr := erExpect_prod (n := n) p (fun e b =>
        if e ∈ A then (if b = false then (1 : ℝ) else 0)
        else if e ∈ Ez then (if b = true then (1 : ℝ) else 0)
        else 1)
      unfold erExpect at hpr
      rw [hpr]
      have hprod_simp : (∏ e : VertexPair n,
          (p * (if e ∈ A then (if true = false then (1 : ℝ) else 0)
              else if e ∈ Ez then (if true = true then (1 : ℝ) else 0) else 1) +
            (1 - p) * (if e ∈ A then (if false = false then (1 : ℝ) else 0)
              else if e ∈ Ez then (if false = true then (1 : ℝ) else 0) else 1))) =
          ∏ e : VertexPair n, if e ∈ A then (1 - p) else if e ∈ Ez then p else 1 := by
        refine prod_congr rfl fun e _ => ?_
        by_cases heA : e ∈ A
        · simp [heA]
        · by_cases heEz : e ∈ Ez <;> simp [heA, heEz]
      rw [hprod_simp]
      rw [mem_powersetCard] at hA
      have hsub_disj : Disjoint A (Ez \ A) := disjoint_sdiff_self_right
      have hunion : A ∪ (Ez \ A) = Ez := union_sdiff_of_subset hA.1
      rw [← prod_subset (subset_univ Ez)]
      · have hsplit : ∏ e ∈ Ez, (if e ∈ A then (1 - p) else if e ∈ Ez then p else 1) =
            (∏ e ∈ A, (if e ∈ A then (1 - p) else if e ∈ Ez then p else 1)) *
              (∏ e ∈ Ez \ A, (if e ∈ A then (1 - p) else if e ∈ Ez then p else 1)) := by
          rw [← prod_union hsub_disj, hunion]
        rw [hsplit]
        have h1 : ∏ e ∈ A, (if e ∈ A then (1 - p) else if e ∈ Ez then p else 1) =
            (1 - p) ^ α := by
          have : ∀ e ∈ A, (if e ∈ A then (1 - p) else if e ∈ Ez then p else 1) = 1 - p :=
            fun e he => by simp [he]
          rw [prod_congr rfl this, prod_const, hA.2]
        have h2 : ∏ e ∈ Ez \ A, (if e ∈ A then (1 - p) else if e ∈ Ez then p else 1) =
            p ^ (k.choose 2 - α) := by
          have : ∀ e ∈ Ez \ A, (if e ∈ A then (1 - p) else if e ∈ Ez then p else 1) = p := by
            intro e he
            rw [Finset.mem_sdiff] at he
            simp [he.1, he.2]
          rw [prod_congr rfl this, prod_const, Finset.card_sdiff,
            Finset.inter_eq_left.mpr hA.1, hEz_card, hA.2]
        rw [h1, h2, mul_comm]
      · intro e _ heEz
        have heA : e ∉ A := fun h => heEz (hA.1 h)
        simp [heA, heEz]
    rw [sum_congr rfl hA_term, sum_const, card_powersetCard, hEz_card, nsmul_eq_mul]
    ring
  rw [sum_congr rfl hz_term, sum_const, card_weightLayer, nsmul_eq_mul]
  unfold cliqueMultiplicity
  ring

/-- Sum of multiplicities `∑_{α=0}^{L_k} m_α = C(n, k)`
(Supplemental Material Section S5.2, `main.tex:1515-1527`). -/
theorem sum_cliqueMultiplicity (n k : ℕ) (p : ℝ) :
    ∑ α ∈ range (k.choose 2 + 1), cliqueMultiplicity n k p α = ((n.choose k : ℕ) : ℝ) := by
  unfold cliqueMultiplicity
  rw [← sum_mul]
  have hbin : ∑ α ∈ range (k.choose 2 + 1),
      p ^ (k.choose 2 - α) * (1 - p) ^ α * (((k.choose 2).choose α : ℕ) : ℝ) = 1 := by
    have h := add_pow (1 - p) p (k.choose 2)
    rw [sub_add_cancel, one_pow] at h
    conv_rhs => rw [h]
    refine sum_congr rfl fun α _ => ?_
    ring
  rw [hbin, one_mul]

/-- Combinatorial first moment (`main.tex:1530-1541`):
`(1 / C(n, k)) ∑_{α=0}^{L_k} m_α α = (1 - p) L_k`. -/
theorem cliqueMultiplicity_first_moment {n k : ℕ} (hk : k ≤ n) (p : ℝ) :
    ((n.choose k : ℕ) : ℝ)⁻¹ *
        ∑ α ∈ range (k.choose 2 + 1), cliqueMultiplicity n k p α * (α : ℝ) =
      (1 - p) * ((k.choose 2 : ℕ) : ℝ) := by
  have hcpos : (0 : ℝ) < (n.choose k : ℕ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  unfold cliqueMultiplicity
  have hcancel : ((n.choose k : ℕ) : ℝ)⁻¹ *
      ∑ α ∈ range (k.choose 2 + 1),
        p ^ (k.choose 2 - α) * (1 - p) ^ α * (((k.choose 2).choose α : ℕ) : ℝ) *
          ((n.choose k : ℕ) : ℝ) * (α : ℝ) =
      ∑ α ∈ range (k.choose 2 + 1),
        p ^ (k.choose 2 - α) * (1 - p) ^ α * (((k.choose 2).choose α : ℕ) : ℝ) * (α : ℝ) := by
    have hre : ∀ α : ℕ,
        p ^ (k.choose 2 - α) * (1 - p) ^ α * (((k.choose 2).choose α : ℕ) : ℝ) *
          ((n.choose k : ℕ) : ℝ) * (α : ℝ) =
        ((n.choose k : ℕ) : ℝ) *
          (p ^ (k.choose 2 - α) * (1 - p) ^ α * (((k.choose 2).choose α : ℕ) : ℝ) * (α : ℝ)) :=
      fun _ => by ring
    simp_rw [hre]
    rw [← mul_sum, inv_mul_cancel_left₀ hcpos.ne']
  rw [hcancel]
  generalize k.choose 2 = L
  cases L with
  | zero => simp
  | succ m =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hterm : ∀ j ∈ range (m + 1),
        p ^ (m + 1 - (j + 1)) * (1 - p) ^ (j + 1) * (((m + 1).choose (j + 1) : ℕ) : ℝ) *
          ((j + 1 : ℕ) : ℝ) =
        (1 - p) * ((m + 1 : ℕ) : ℝ) *
          (p ^ (m - j) * (1 - p) ^ j * ((m.choose j : ℕ) : ℝ)) := by
      intro j _
      have habs : (m + 1).choose (j + 1) * (j + 1) = (m + 1) * m.choose j := by
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq m j).symm
      have habsR : (((m + 1).choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * ((m.choose j : ℕ) : ℝ) := by exact_mod_cast habs
      rw [Nat.succ_sub_succ, pow_succ, mul_assoc (p ^ (m - j) * ((1 - p) ^ j * (1 - p))), habsR]
      ring
    rw [sum_congr rfl hterm, ← mul_sum]
    have hbin : ∑ j ∈ range (m + 1), p ^ (m - j) * (1 - p) ^ j * ((m.choose j : ℕ) : ℝ) = 1 := by
      have h := add_pow (1 - p) p m
      rw [sub_add_cancel, one_pow] at h
      conv_rhs => rw [h]
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [hbin, mul_one]

/-- Combinatorial second moment (`main.tex:1543-1554`):
`(1 / C(n, k)) ∑_{α=0}^{L_k} m_α α² = (1 - p)² L_k² + p (1 - p) L_k`. -/
theorem cliqueMultiplicity_second_moment {n k : ℕ} (hk : k ≤ n) (p : ℝ) :
    ((n.choose k : ℕ) : ℝ)⁻¹ *
        ∑ α ∈ range (k.choose 2 + 1), cliqueMultiplicity n k p α * ((α : ℝ) ^ 2) =
      (1 - p) ^ 2 * ((k.choose 2 : ℕ) : ℝ) ^ 2 + p * (1 - p) * ((k.choose 2 : ℕ) : ℝ) := by
  have hcpos : (0 : ℝ) < (n.choose k : ℕ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  unfold cliqueMultiplicity
  have hcancel : ((n.choose k : ℕ) : ℝ)⁻¹ *
      ∑ α ∈ range (k.choose 2 + 1),
        p ^ (k.choose 2 - α) * (1 - p) ^ α * (((k.choose 2).choose α : ℕ) : ℝ) *
          ((n.choose k : ℕ) : ℝ) * ((α : ℝ) ^ 2) =
      ∑ α ∈ range (k.choose 2 + 1),
        p ^ (k.choose 2 - α) * (1 - p) ^ α * (((k.choose 2).choose α : ℕ) : ℝ) * ((α : ℝ) ^ 2) := by
    have hre : ∀ α : ℕ,
        p ^ (k.choose 2 - α) * (1 - p) ^ α * (((k.choose 2).choose α : ℕ) : ℝ) *
          ((n.choose k : ℕ) : ℝ) * ((α : ℝ) ^ 2) =
        ((n.choose k : ℕ) : ℝ) *
          (p ^ (k.choose 2 - α) * (1 - p) ^ α * (((k.choose 2).choose α : ℕ) : ℝ) *
            ((α : ℝ) ^ 2)) := fun _ => by ring
    simp_rw [hre]
    rw [← mul_sum, inv_mul_cancel_left₀ hcpos.ne']
  rw [hcancel]
  generalize k.choose 2 = L
  -- Helper: `∑_{α=0}^L p^{L-α} (1-p)^α C(L, α) α = (1 - p) L` for every `L`.
  have hfirst : ∀ m : ℕ,
      ∑ α ∈ range (m + 1), p ^ (m - α) * (1 - p) ^ α * ((m.choose α : ℕ) : ℝ) * (α : ℝ) =
        (1 - p) * (m : ℝ) := by
    intro m
    cases m with
    | zero => simp
    | succ r =>
      rw [sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have hterm : ∀ j ∈ range (r + 1),
          p ^ (r + 1 - (j + 1)) * (1 - p) ^ (j + 1) * (((r + 1).choose (j + 1) : ℕ) : ℝ) *
            ((j + 1 : ℕ) : ℝ) =
          (1 - p) * ((r + 1 : ℕ) : ℝ) *
            (p ^ (r - j) * (1 - p) ^ j * ((r.choose j : ℕ) : ℝ)) := by
        intro j _
        have habs : (r + 1).choose (j + 1) * (j + 1) = (r + 1) * r.choose j := by
          simpa [mul_comm] using (Nat.add_one_mul_choose_eq r j).symm
        have habsR : (((r + 1).choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
            ((r + 1 : ℕ) : ℝ) * ((r.choose j : ℕ) : ℝ) := by exact_mod_cast habs
        rw [Nat.succ_sub_succ, pow_succ, mul_assoc (p ^ (r - j) * ((1 - p) ^ j * (1 - p))), habsR]
        ring
      rw [sum_congr rfl hterm, ← mul_sum]
      have hbin : ∑ j ∈ range (r + 1), p ^ (r - j) * (1 - p) ^ j * ((r.choose j : ℕ) : ℝ) = 1 := by
        have h := add_pow (1 - p) p r
        rw [sub_add_cancel, one_pow] at h
        conv_rhs => rw [h]
        refine sum_congr rfl fun j _ => ?_
        ring
      rw [hbin, mul_one]
  cases L with
  | zero => simp
  | succ m =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    have hterm : ∀ j ∈ range (m + 1),
        p ^ (m + 1 - (j + 1)) * (1 - p) ^ (j + 1) * (((m + 1).choose (j + 1) : ℕ) : ℝ) *
          (((j + 1 : ℕ) : ℝ) ^ 2) =
        (1 - p) * ((m + 1 : ℕ) : ℝ) *
          (p ^ (m - j) * (1 - p) ^ j * ((m.choose j : ℕ) : ℝ) * (j : ℝ) +
            p ^ (m - j) * (1 - p) ^ j * ((m.choose j : ℕ) : ℝ)) := by
      intro j _
      have habs : (m + 1).choose (j + 1) * (j + 1) = (m + 1) * m.choose j := by
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq m j).symm
      have habsR : (((m + 1).choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * ((m.choose j : ℕ) : ℝ) := by exact_mod_cast habs
      rw [Nat.succ_sub_succ, pow_succ, sq, ← mul_assoc,
        mul_assoc (p ^ (m - j) * ((1 - p) ^ j * (1 - p))), habsR]
      push_cast
      ring
    rw [sum_congr rfl hterm, ← mul_sum, sum_add_distrib, hfirst m]
    have hbin : ∑ j ∈ range (m + 1), p ^ (m - j) * (1 - p) ^ j * ((m.choose j : ℕ) : ℝ) = 1 := by
      have h := add_pow (1 - p) p m
      rw [sub_add_cancel, one_pow] at h
      conv_rhs => rw [h]
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [hbin]
    push_cast
    ring

end ErdosRenyiAndCombinatorialAnalysis

end Papers.arxiv_2207_01604
