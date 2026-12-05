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

public import Papers.arxiv_2205_04535.SpectralBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Repeated Averages on Graphs: Sharp `L¹` Upper Bound on the Complete Graph

Self-contained elementary proof under standard Lean axioms of the sharp asymptotic `L¹` mixing-time
upper bound on the complete graph `K_n` (`⊤ : SimpleGraph V`), used in the proof of Corollary
`cor: fastest L1` of Movassagh–Szegedy–Wang (`arXiv:2205.04535`, Section 3.2.1 & Section 6.3):

- `connected_top`, `card_edgeFinset_top`, `algebraicConnectivity_top`, `gammaParam_top`:
  exact spectral and combinatorial parameters of `K_n` (`|E(K_n)| = n(n-1)/2`, `λ₂(K_n) = n`,
  `γ(K_n) = (n - 1) / 2`).
- `rpowPotential`, `singleStep_rpowPotential_top_le`, `expect_rpowPotential_top_le`:
  one-step contraction and explicit time-`t` bound for the `S_p(v) = ∑ᵢ vᵢᵖ` (`1 < p < 2`)
  potential on `K_n`.
- `mixingTimeL1_top_le_of_rpow`: explicit non-asymptotic upper bound on `mixingTimeL1 (⊤) hE ε`
  via `S_p`-truncation at threshold `M / n` followed by an `L² → L¹` spectral finishing phase.
- `completeGraph_mixingTimeL1_asymptotic_upper`: letting `p → 1⁺`, for every `ε > 0` and `η > 0`,
  eventually `(2 log 2) t_{ε, 1}(K_n) / (n log n) ≤ 1 + η`.
-/

namespace Papers.arxiv_2205_04535

open scoped BigOperators Matrix

public section

variable {V : Type*}

/-! ### Spectral and combinatorial parameters of the complete graph `K_n` -/

/-- The complete graph `⊤` on any nonempty vertex type is connected. -/
theorem connected_top [Nonempty V] : (⊤ : SimpleGraph V).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  by_cases h : u = v
  · subst h; exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable (show (⊤ : SimpleGraph V).Adj u v by simp [h])

/-- Edge count identity `2 |E(K_n)| = n (n - 1)` for the complete graph. -/
theorem card_edgeFinset_top [Fintype V] [DecidableEq V] :
    2 * (⊤ : SimpleGraph V).edgeFinset.card = Fintype.card V * (Fintype.card V - 1) := by
  have hdeg := (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges
  have hreg : ∀ v : V, (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := fun v ↦
    SimpleGraph.IsRegularOfDegree.top.degree_eq v
  simp_rw [hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hdeg
  exact hdeg.symm

/-- Real-valued edge count `|E(K_n)| = n (n - 1) / 2` for nonempty `V`. -/
theorem card_edgeFinset_top_real [Fintype V] [DecidableEq V] [Nonempty V] :
    ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
  have hnat := card_edgeFinset_top (V := V)
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hcast : (2 : ℝ) * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have h := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast [Nat.cast_sub h1] at h
    exact h
  linarith

/-- On `K_n`, every mean-zero vector `u` is an eigenvector of `L(K_n)` with eigenvalue `n`. -/
theorem lapMatrix_top_mulVec_of_sum_eq_zero [Fintype V] [DecidableEq V] {u : V → ℝ}
    (hu : ∑ i : V, u i = 0) :
    (⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ u = (Fintype.card V : ℝ) • u := by
  funext i
  rw [SimpleGraph.lapMatrix_mulVec_apply]
  have hdeg : ((⊤ : SimpleGraph V).degree i : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [SimpleGraph.IsRegularOfDegree.top.degree_eq i, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩),
      Nat.cast_one]
  have hnb : (⊤ : SimpleGraph V).neighborFinset i = Finset.univ.erase i := by
    ext j; simp [ne_comm]
  have hsum : ∑ j ∈ Finset.univ.erase i, u j = -u i := by
    have hadd := Finset.add_sum_erase Finset.univ u (Finset.mem_univ i)
    linarith
  rw [hdeg, hnb, hsum]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Algebraic connectivity of the complete graph `K_n` (`n ≥ 2`) is `n`. -/
theorem algebraicConnectivity_top [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).algebraicConnectivity = (Fintype.card V : ℝ) := by
  classical
  obtain ⟨u, hu1, hu0, heig⟩ :=
    SimpleGraph.exists_unit_eigenvector_algebraicConnectivity (⊤ : SimpleGraph V)
  have hLu := lapMatrix_top_mulVec_of_sum_eq_zero hu0
  rw [hLu] at heig
  have hdot : u ⬝ᵥ ((Fintype.card V : ℝ) • u) =
      u ⬝ᵥ ((⊤ : SimpleGraph V).algebraicConnectivity • u) := congrArg (dotProduct u) heig
  have huu : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu1
  simp only [dotProduct_smul, smul_eq_mul, huu, mul_one] at hdot
  exact hdot.symm

/-- Spectral parameter `γ(K_n) = (n - 1) / 2` for `n ≥ 2`. -/
theorem gammaParam_top [Fintype V] [DecidableEq V] [Nontrivial V] :
    gammaParam (⊤ : SimpleGraph V) = ((Fintype.card V : ℝ) - 1) / 2 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [gammaParam_def, card_edgeFinset_top_real, algebraicConnectivity_top]
  field_simp [hn]

/-! ### Elementary `S_p` inequalities (`1 < p < 2`) -/

private lemma rpow_add_le_of_pos_le_one {α a b : ℝ} (hα1 : α ≤ 1)
    (ha : 0 < a) (hb : 0 < b) :
    (a + b) ^ α ≤ a ^ α + b ^ α := by
  have hab : 0 < a + b := add_pos ha hb
  have ha_le : a / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have hb_le : b / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have h1 : a / (a + b) ≤ a ^ α / (a + b) ^ α := by
    rw [← Real.div_rpow ha.le hab.le α]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos ha hab) ha_le hα1
  have h2 : b / (a + b) ≤ b ^ α / (a + b) ^ α := by
    rw [← Real.div_rpow hb.le hab.le α]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hb hab) hb_le hα1
  have hone : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
  have hsum : (1 : ℝ) ≤ (a ^ α + b ^ α) / (a + b) ^ α := by
    linarith [add_div (a ^ α) (b ^ α) ((a + b) ^ α)]
  have hden : 0 < (a + b) ^ α := Real.rpow_pos_of_pos hab α
  have hmul := mul_le_mul_of_nonneg_right hsum hden.le
  rw [one_mul, div_mul_cancel₀ _ hden.ne'] at hmul
  exact hmul

/-- Elementary subadditive-product inequality for `p ∈ (1, 2)` and `a, b ≥ 0`:
`(a + b)^p ≤ a^p + b^p + a b^{p-1} + b a^{p-1}`. -/
theorem rpow_add_le_of_one_lt_lt_two {p a b : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ a ^ p + b ^ p + a * b ^ (p - 1) + b * a ^ (p - 1) := by
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hp0.ne', Real.zero_rpow hpm1.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow hp0.ne', Real.zero_rpow hpm1.ne']
  have hab : 0 < a + b := add_pos ha_pos hb_pos
  have hsub := rpow_add_le_of_pos_le_one (by linarith : p - 1 ≤ 1) ha_pos hb_pos
  have hexp_ab : (a + b) ^ p = (a + b) * (a + b) ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hab, Real.rpow_one]
  have hexp_a : a * a ^ (p - 1) = a ^ p := by
    conv_rhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add ha_pos, Real.rpow_one]
  have hexp_b : b * b ^ (p - 1) = b ^ p := by
    conv_rhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hb_pos, Real.rpow_one]
  calc (a + b) ^ p
      = (a + b) * (a + b) ^ (p - 1) := hexp_ab
    _ ≤ (a + b) * (a ^ (p - 1) + b ^ (p - 1)) := mul_le_mul_of_nonneg_left hsub hab.le
    _ = a * a ^ (p - 1) + b * b ^ (p - 1) + a * b ^ (p - 1) + b * a ^ (p - 1) := by ring
    _ = a ^ p + b ^ p + a * b ^ (p - 1) + b * a ^ (p - 1) := by rw [hexp_a, hexp_b]

/-- Power-mean / Jensen bound: for `p ∈ (1, 2)` and any probability vector `v` on finite nonempty
`V`, `∑ᵢ vᵢ^{p - 1} ≤ |V|^{2 - p}`. -/
theorem sum_rpow_sub_one_le [Fintype V] [Nonempty V] {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {v : V → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∑ i : V, v i = 1) :
    ∑ i : V, v i ^ (p - 1) ≤ (Fintype.card V : ℝ) ^ (2 - p) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (p - 1)) :=
    Real.concaveOn_rpow (by linarith) (by linarith)
  have hw0 : ∀ i ∈ (Finset.univ : Finset V), (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ :=
    fun _ _ ↦ by positivity
  have hw1 : ∑ _i ∈ (Finset.univ : Finset V), (Fintype.card V : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  have hjensen := hconc.le_map_sum hw0 hw1 (fun i _ ↦ Set.mem_Ici.mpr (hv0 i))
  simp only [smul_eq_mul, ← Finset.mul_sum, hv1, mul_one] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hn_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
  have hrhs : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ)⁻¹) ^ (p - 1) =
      (Fintype.card V : ℝ) ^ (2 - p) := by
    rw [Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
    nth_rw 1 [← Real.rpow_one (Fintype.card V : ℝ)]
    rw [← Real.rpow_add hn_pos]
    congr 1; ring
  exact hmul.trans_eq hrhs

/-! ### `S_p` potential and one-step contraction on `K_n` -/

/-- Separable `p`-th moment potential `S_p(v) = ∑ᵢ vᵢᵖ` on nonnegative vectors `v : V → ℝ`. -/
noncomputable def rpowPotential [Fintype V] (p : ℝ) (v : V → ℝ) : ℝ :=
  ∑ i : V, v i ^ p

lemma rpowPotential_def [Fintype V] (p : ℝ) (v : V → ℝ) :
    rpowPotential p v = ∑ i : V, v i ^ p := by rfl

lemma rpowPotential_stdBasis [Fintype V] [DecidableEq V] {p : ℝ} (hp : 0 < p) (i : V) :
    rpowPotential p (stdBasis i) = 1 := by
  rw [rpowPotential_def]
  have hterm : ∀ j : V, (stdBasis i j) ^ p = if j = i then 1 else 0 := by
    intro j
    by_cases hji : j = i
    · simp [hji]
    · simp [hji, Real.zero_rpow hp.ne']
  simp_rw [hterm]
  simp

private lemma rpowPotential_avgStep_sub_le [Fintype V] [DecidableEq V] {p : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) {v : V → ℝ} (hv0 : ∀ k, 0 ≤ v k) {i j : V} (hij : i ≠ j) :
    rpowPotential p (avgStep s(i, j) v) - rpowPotential p v ≤
      -(1 - (2 : ℝ) ^ (1 - p)) * (v i ^ p + v j ^ p) +
        (2 : ℝ) ^ (1 - p) * (v i * v j ^ (p - 1) + v j * v i ^ (p - 1)) := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  have h1 : rpowPotential p (avgStep s(i, j) v) =
      avgStep s(i, j) v i ^ p + avgStep s(i, j) v j ^ p +
      ∑ k ∈ (Finset.univ.erase i).erase j, avgStep s(i, j) v k ^ p := by
    rw [rpowPotential_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hj, add_assoc]
  have h2 : rpowPotential p v =
      v i ^ p + v j ^ p + ∑ k ∈ (Finset.univ.erase i).erase j, v k ^ p := by
    rw [rpowPotential_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hj, add_assoc]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, avgStep s(i, j) v k ^ p =
      ∑ k ∈ (Finset.univ.erase i).erase j, v k ^ p := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    rw [avgStep_mk_of_ne hk.2.1 hk.1 v]
  rw [h1, h2, hrest, avgStep_mk_left, avgStep_mk_right]
  have htwo : 2 * ((v i + v j) / 2) ^ p = (2 : ℝ) ^ (1 - p) * (v i + v j) ^ p := by
    rw [Real.div_rpow (add_nonneg (hv0 i) (hv0 j)) (by norm_num : (0 : ℝ) ≤ 2),
      div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul : (2 : ℝ) * (2 : ℝ) ^ (-p) = (2 : ℝ) ^ (1 - p) := by
      nth_rw 1 [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]
    calc 2 * ((v i + v j) ^ p * (2 : ℝ) ^ (-p))
        = (2 * (2 : ℝ) ^ (-p)) * (v i + v j) ^ p := by ring
      _ = (2 : ℝ) ^ (1 - p) * (v i + v j) ^ p := by rw [hmul]
  have hineq := rpow_add_le_of_one_lt_lt_two hp1 hp2 (hv0 i) (hv0 j)
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - p) := Real.rpow_nonneg (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_left hineq h2pos
  linarith

/-- One-step expected contraction of `S_p` (`1 < p < 2`) on the complete graph `K_n` (`n ≥ 2`). -/
theorem singleStep_rpowPotential_top_le [Fintype V] [DecidableEq V] [Nontrivial V]
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {v : V → ℝ}
    (hv0 : ∀ k, 0 ≤ v k) (hv1 : ∑ k : V, v k = 1) :
    ((⊤ : SimpleGraph V).edgeFinset.card : ℝ)⁻¹ *
        ∑ e : (⊤ : SimpleGraph V).edgeFinset, rpowPotential p (avgStep e.1 v) ≤
      (1 - 2 * (1 - (2 : ℝ) ^ (1 - p)) / (Fintype.card V : ℝ)) * rpowPotential p v +
        (2 : ℝ) ^ (2 - p) * (Fintype.card V : ℝ) ^ (2 - p) /
          ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  have hnm1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
  have hEcard := card_edgeFinset_top_real (V := V)
  have hEpos : (0 : ℝ) < ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) := by
    rw [hEcard]; positivity
  let F : V → V → ℝ := fun a b ↦ rpowPotential p (avgStep s(a, b) v) - rpowPotential p v
  have hsymm : ∀ a b, F a b = F b a := fun a b ↦ by simp only [F, Sym2.eq_swap]
  have hlift : ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      (rpowPotential p (avgStep e v) - rpowPotential p v) =
      ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, Sym2.lift ⟨F, hsymm⟩ e := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ a b => rfl
  have hdouble := two_mul_sum_edgeFinset_sym2Lift (⊤ : SimpleGraph V) F hsymm
  rw [← hlift] at hdouble
  let c₁ : ℝ := 1 - (2 : ℝ) ^ (1 - p)
  let c₂ : ℝ := (2 : ℝ) ^ (1 - p)
  have hc₂_nn : 0 ≤ c₂ := Real.rpow_nonneg (by norm_num) _
  have hsum_le : 2 * ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      (rpowPotential p (avgStep e v) - rpowPotential p v) ≤
      -c₁ * (2 * ((Fintype.card V : ℝ) - 1) * rpowPotential p v) +
        c₂ * (2 * (Fintype.card V : ℝ) ^ (2 - p)) := by
    rw [hdouble]
    have hpt : ∀ i j : V,
        (if (⊤ : SimpleGraph V).Adj i j then F i j else 0) ≤
          (if i ≠ j then -c₁ * (v i ^ p + v j ^ p) else 0) +
          (if i ≠ j then c₂ * (v i * v j ^ (p - 1) + v j * v i ^ (p - 1)) else 0) := by
      intro i j
      by_cases hij : i = j
      · simp [hij]
      · have hadj : (⊤ : SimpleGraph V).Adj i j := by simp [hij]
        simp only [hadj, hij, ne_eq, not_false_eq_true, ↓reduceIte]
        exact rpowPotential_avgStep_sub_le hp1 hp2 hv0 hij
    calc ∑ i : V, ∑ j : V, (if (⊤ : SimpleGraph V).Adj i j then F i j else 0)
        ≤ ∑ i : V, ∑ j : V,
            ((if i ≠ j then -c₁ * (v i ^ p + v j ^ p) else 0) +
              (if i ≠ j then c₂ * (v i * v j ^ (p - 1) + v j * v i ^ (p - 1)) else 0)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
      _ = (∑ i : V, ∑ j : V, if i ≠ j then -c₁ * (v i ^ p + v j ^ p) else 0) +
          (∑ i : V, ∑ j : V, if i ≠ j then c₂ * (v i * v j ^ (p - 1) + v j * v i ^ (p - 1))
            else 0) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ -c₁ * (2 * ((Fintype.card V : ℝ) - 1) * rpowPotential p v) +
          c₂ * (2 * (Fintype.card V : ℝ) ^ (2 - p)) := by
          have hpart1 : (∑ i : V, ∑ j : V, if i ≠ j then -c₁ * (v i ^ p + v j ^ p) else 0) =
              -c₁ * (2 * ((Fintype.card V : ℝ) - 1) * rpowPotential p v) := by
            have h1 : ∀ i : V,
                (∑ j : V, if i ≠ j then -c₁ * (v i ^ p + v j ^ p) else 0) =
                -c₁ * (((Fintype.card V : ℝ) - 1) * v i ^ p +
                  (rpowPotential p v - v i ^ p)) := by
              intro i
              have herase : (∑ j : V, if i ≠ j then -c₁ * (v i ^ p + v j ^ p) else 0) =
                  ∑ j ∈ Finset.univ.erase i, (-c₁ * (v i ^ p + v j ^ p)) := by
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ ↦ rfl
                ext j; simp [ne_comm]
              rw [herase, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
                Nat.cast_sub Fintype.card_pos, Nat.cast_one]
              have hsum_er : ∑ j ∈ Finset.univ.erase i, v j ^ p = rpowPotential p v - v i ^ p := by
                have := Finset.add_sum_erase Finset.univ (fun j : V ↦ v j ^ p) (Finset.mem_univ i)
                rw [← rpowPotential_def] at this
                linarith
              rw [hsum_er]
            simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← rpowPotential_def]
            ring
          have hpart2 :
              (∑ i : V, ∑ j : V,
                if i ≠ j then c₂ * (v i * v j ^ (p - 1) + v j * v i ^ (p - 1)) else 0) ≤
              c₂ * (2 * (Fintype.card V : ℝ) ^ (2 - p)) := by
            have hdrop :
                (∑ i : V, ∑ j : V,
                  if i ≠ j then c₂ * (v i * v j ^ (p - 1) + v j * v i ^ (p - 1)) else 0) ≤
                ∑ i : V, ∑ j : V, c₂ * (v i * v j ^ (p - 1) + v j * v i ^ (p - 1)) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              split_ifs
              · exact le_rfl
              · exact mul_nonneg hc₂_nn (add_nonneg
                  (mul_nonneg (hv0 i) (Real.rpow_nonneg (hv0 j) _))
                  (mul_nonneg (hv0 j) (Real.rpow_nonneg (hv0 i) _)))
            have hfactor :
                (∑ i : V, ∑ j : V, c₂ * (v i * v j ^ (p - 1) + v j * v i ^ (p - 1))) =
                c₂ * (2 * ∑ j : V, v j ^ (p - 1)) := by
              simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
              have hA : (∑ i : V, ∑ j : V, v i * v j ^ (p - 1)) = ∑ j : V, v j ^ (p - 1) := by
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hv1, one_mul]
              have hB : (∑ i : V, ∑ j : V, v j * v i ^ (p - 1)) = ∑ i : V, v i ^ (p - 1) := by
                rw [Finset.sum_comm]
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hv1, one_mul]
              rw [hA, hB]; ring
            calc _ ≤ c₂ * (2 * ∑ j : V, v j ^ (p - 1)) := hdrop.trans_eq hfactor
              _ ≤ c₂ * (2 * (Fintype.card V : ℝ) ^ (2 - p)) := by
                  gcongr; exact sum_rpow_sub_one_le hp1 hp2 hv0 hv1
          linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_coe_sort (⊤ : SimpleGraph V).edgeFinset (fun e ↦ rpowPotential p (avgStep e v))]
    at hsum_le
  have h2pow : (2 : ℝ) * c₂ = (2 : ℝ) ^ (2 - p) := by
    dsimp only [c₂]; nth_rw 1 [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hdiv := mul_le_mul_of_nonneg_left hsum_le
    (by positivity : (0 : ℝ) ≤ (2 * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ))⁻¹)
  have hlhs : (2 * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ))⁻¹ *
      (2 * ((∑ e : (⊤ : SimpleGraph V).edgeFinset, rpowPotential p (avgStep e.1 v)) -
        ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) * rpowPotential p v)) =
      ((⊤ : SimpleGraph V).edgeFinset.card : ℝ)⁻¹ *
        (∑ e : (⊤ : SimpleGraph V).edgeFinset, rpowPotential p (avgStep e.1 v)) -
        rpowPotential p v := by field_simp [hEpos.ne']
  have hrhs : (2 * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ))⁻¹ *
      (-c₁ * (2 * ((Fintype.card V : ℝ) - 1) * rpowPotential p v) +
        c₂ * (2 * (Fintype.card V : ℝ) ^ (2 - p))) =
      -(2 * c₁ / (Fintype.card V : ℝ)) * rpowPotential p v +
        (2 : ℝ) ^ (2 - p) * (Fintype.card V : ℝ) ^ (2 - p) /
          ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
    rw [hEcard, show c₂ * (2 * (Fintype.card V : ℝ) ^ (2 - p)) =
      (2 : ℝ) ^ (2 - p) * (Fintype.card V : ℝ) ^ (2 - p) by rw [← h2pow]; ring]
    field_simp [hn_pos.ne', hnm1_pos.ne']
  rw [hlhs, hrhs] at hdiv; dsimp only [c₁] at hdiv; linarith

private lemma affine_recurrence_le {α B : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 0 ≤ B)
    {x : ℕ → ℝ} (hx0 : x 0 ≤ 1) (hstep : ∀ t, x (t + 1) ≤ (1 - α) * x t + B) (t : ℕ) :
    x t ≤ (1 - α) ^ t + B / α := by
  induction t with
  | zero =>
    have hba : 0 ≤ B / α := div_nonneg hB hα0.le
    simpa using add_le_add hx0 hba
  | succ t ih =>
    have h1m : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    calc x (t + 1)
        ≤ (1 - α) * x t + B := hstep t
      _ ≤ (1 - α) * ((1 - α) ^ t + B / α) + B := by gcongr
      _ = (1 - α) ^ (t + 1) + B / α := by field_simp [hα0.ne']; ring

/-- Explicit time-`t` upper bound on `𝔼[S_p(v(t))]` on `K_n` starting from any standard basis
corner `stdBasis i`. -/
theorem expect_rpowPotential_top_le [Fintype V] [DecidableEq V] [Nontrivial V]
    (hE : (⊤ : SimpleGraph V).edgeFinset.Nonempty) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (i : V) (t : ℕ) :
    avgExpect (⊤ : SimpleGraph V) hE
        (fun ω ↦ rpowPotential p (avgWalk (⊤ : SimpleGraph V) (stdBasis i) t ω)) ≤
      (1 - 2 * (1 - (2 : ℝ) ^ (1 - p)) / (Fintype.card V : ℝ)) ^ t +
        ((2 : ℝ) ^ (2 - p) / (1 - (2 : ℝ) ^ (1 - p))) * (Fintype.card V : ℝ) ^ (1 - p) := by
  have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  have hnm1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
  have h2pow_lt : (2 : ℝ) ^ (1 - p) < 1 := by
    rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by simp]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have h2pow_gt : (2 : ℝ)⁻¹ < (2 : ℝ) ^ (1 - p) := by
    rw [show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by simp [Real.rpow_neg_one]]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hc1_pos : 0 < 1 - (2 : ℝ) ^ (1 - p) := sub_pos.mpr h2pow_lt
  have hc1_lt : 1 - (2 : ℝ) ^ (1 - p) < 1 / 2 := by linarith
  let α : ℝ := 2 * (1 - (2 : ℝ) ^ (1 - p)) / (Fintype.card V : ℝ)
  let B : ℝ := (2 : ℝ) ^ (2 - p) * (Fintype.card V : ℝ) ^ (2 - p) /
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
  have hα0 : 0 < α := by dsimp only [α]; positivity
  have hα1 : α ≤ 1 := by dsimp only [α]; rw [div_le_one hn_pos]; linarith
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  let x : ℕ → ℝ := fun s ↦
    avgExpect (⊤ : SimpleGraph V) hE
      (fun ω ↦ rpowPotential p (avgWalk (⊤ : SimpleGraph V) (stdBasis i) s ω))
  have hx0 : x 0 ≤ 1 := by
    dsimp only [x]
    rw [avgExpect_state_zero, rpowPotential_stdBasis (by linarith)]
  have hstep : ∀ s : ℕ, x (s + 1) ≤ (1 - α) * x s + B := by
    intro s
    dsimp only [x]
    rw [avgExpect_state_succ_last (⊤ : SimpleGraph V) hE (stdBasis i) s (rpowPotential p)]
    have hpre : avgExpect (⊤ : SimpleGraph V) hE
        (fun ω ↦ ((⊤ : SimpleGraph V).edgeFinset.card : ℝ)⁻¹ *
          ∑ e : (⊤ : SimpleGraph V).edgeFinset,
            rpowPotential p (avgStep e.1 (avgWalk (⊤ : SimpleGraph V) (stdBasis i) s ω))) ≤
        avgExpect (⊤ : SimpleGraph V) hE (fun ω ↦
          (1 - α) * rpowPotential p (avgWalk (⊤ : SimpleGraph V) (stdBasis i) s ω) + B) := by
      rw [avgExpect_state_eq_finset_avg (⊤ : SimpleGraph V) hE (stdBasis i) s
        (fun w ↦ ((⊤ : SimpleGraph V).edgeFinset.card : ℝ)⁻¹ *
          ∑ e : (⊤ : SimpleGraph V).edgeFinset, rpowPotential p (avgStep e.1 w)),
        avgExpect_state_eq_finset_avg (⊤ : SimpleGraph V) hE (stdBasis i) s
          (fun w ↦ (1 - α) * rpowPotential p w + B)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_) (by positivity)
      let ω : ℕ → (⊤ : SimpleGraph V).edgeFinset :=
        fun k ↦ if hk : k < s then σ ⟨k, hk⟩ else ⟨hE.choose, hE.choose_spec⟩
      have hσ : avgWalkFin (⊤ : SimpleGraph V) (stdBasis i) σ =
          avgWalk (⊤ : SimpleGraph V) (stdBasis i) s ω := by
        rw [avgWalk_eq_avgWalkFin]; congr 1; funext j; simp [ω, j.isLt]
      rw [hσ]
      exact singleStep_rpowPotential_top_le hp1 hp2
        (avgWalk_nonneg _ (fun k ↦ by by_cases h : k = i <;> simp [h]) s ω)
        (by rw [sum_avgWalk]; simp [stdBasis_apply])
    calc _ ≤ avgExpect (⊤ : SimpleGraph V) hE (fun ω ↦
            (1 - α) * rpowPotential p (avgWalk (⊤ : SimpleGraph V) (stdBasis i) s ω) + B) := hpre
      _ = (1 - α) * x s + B := by
          rw [avgExpect_state_add (⊤ : SimpleGraph V) hE (stdBasis i) s
            (fun w ↦ (1 - α) * rpowPotential p w) (fun _ ↦ B),
            avgExpect_state_smul, avgExpect_const]
  have hrec := affine_recurrence_le hα0 hα1 hB0 hx0 hstep t
  have hBA : B / α ≤
      ((2 : ℝ) ^ (2 - p) / (1 - (2 : ℝ) ^ (1 - p))) * (Fintype.card V : ℝ) ^ (1 - p) := by
    have hba_eq : B / α =
        ((2 : ℝ) ^ (2 - p) / (1 - (2 : ℝ) ^ (1 - p))) *
          ((Fintype.card V : ℝ) ^ (2 - p) / (2 * ((Fintype.card V : ℝ) - 1))) := by
      dsimp only [α, B]; field_simp [hn_pos.ne', hnm1_pos.ne', hc1_pos.ne']
    rw [hba_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hrpow : (Fintype.card V : ℝ) ^ (2 - p) / (Fintype.card V : ℝ) =
        (Fintype.card V : ℝ) ^ (1 - p) := by
      conv_lhs => rw [div_eq_mul_inv, ← Real.rpow_neg_one (Fintype.card V : ℝ),
        ← Real.rpow_add hn_pos]
      congr 1; ring
    exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le _) hn_pos
      (by linarith)).trans_eq hrpow
  linarith [hrec, hBA]

/-! ### Truncation + `L² → L¹` finishing phase and asymptotic `K_n` upper bound -/

private lemma top_finishing_phase_bound [Fintype V] [DecidableEq V] [Nontrivial V]
    (hE : (⊤ : SimpleGraph V).edgeFinset.Nonempty) {p ε M : ℝ} (hp1 : 1 < p)
    (hε : 0 < ε) (hM_pos : 0 < M) {v : V → ℝ}
    (hv0 : ∀ k, 0 ≤ v k) (hv1 : ∑ k : V, v k = 1) :
    let n : ℝ := (Fintype.card V : ℝ)
    let t₂ : ℕ := ⌈2 * (n - 1) * Real.log (2 * Real.sqrt M / ε)⌉₊
    avgExpect (⊤ : SimpleGraph V) hE
        (fun ω' ↦ l1Norm (avgWalk (⊤ : SimpleGraph V) v t₂ ω' - vecMean v)) ≤
      ε / 2 + 2 * (n / M) ^ (p - 1) * rpowPotential p v := by
  intro n t₂
  have hn2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast Fintype.one_lt_card
  have hn_pos : (0 : ℝ) < n := by linarith
  have hnm1_pos : (0 : ℝ) < n - 1 := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  let c : ℝ := M / n
  have hc_pos : 0 < c := div_pos hM_pos hn_pos
  let wLow : V → ℝ := fun k ↦ min (v k) c
  let wHigh : V → ℝ := fun k ↦ max (v k - c) 0
  have hsplit : v = wLow + wHigh := by
    funext k; simp only [Pi.add_apply, wLow, wHigh]
    by_cases h : v k ≤ c
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · push Not at h; rw [min_eq_right h.le, max_eq_left (by linarith)]; ring
  have hHigh_nn : ∀ k, 0 ≤ wHigh k := fun k ↦ le_max_right _ _
  have hHigh_l1 : l1Norm wHigh ≤ (n / M) ^ (p - 1) * rpowPotential p v := by
    rw [l1Norm_def, rpowPotential_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [abs_of_nonneg (hHigh_nn k)]
    by_cases h : v k ≤ c
    · dsimp only [wHigh]; rw [max_eq_right (by linarith)]
      exact mul_nonneg (Real.rpow_nonneg (div_nonneg hn_pos.le hM_pos.le) _)
        (Real.rpow_nonneg (hv0 k) _)
    · push Not at h
      have hvk_pos : 0 < v k := lt_trans hc_pos h
      have hratio : 1 ≤ (n / M) * v k := by
        have : c * (n / M) = 1 := by dsimp only [c]; field_simp [hn_pos.ne', hM_pos.ne']
        linarith [mul_le_mul_of_nonneg_right h.le (div_nonneg hn_pos.le hM_pos.le)]
      have hrpow_ge : 1 ≤ ((n / M) * v k) ^ (p - 1) := Real.one_le_rpow hratio hpm1.le
      rw [Real.mul_rpow (div_nonneg hn_pos.le hM_pos.le) hvk_pos.le] at hrpow_ge
      have hvk_le : v k ≤ (n / M) ^ (p - 1) * v k ^ p := by
        have hmul := mul_le_mul_of_nonneg_right hrpow_ge hvk_pos.le
        have hpow : v k ^ (p - 1) * v k = v k ^ p := by
          conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hvk_pos, Real.rpow_one]
        rw [one_mul, mul_assoc, hpow] at hmul; exact hmul
      have hw_le : wHigh k ≤ v k := by dsimp only [wHigh]; rw [max_eq_left (by linarith)]; linarith
      exact hw_le.trans hvk_le
  have hLow_l2sq : l2NormSq wLow ≤ M / n := by
    rw [l2NormSq_def]
    calc ∑ k : V, wLow k ^ 2
        ≤ ∑ k : V, c * v k := Finset.sum_le_sum fun k _ ↦ by
          nlinarith [le_min (hv0 k) hc_pos.le, min_le_right (v k) c, min_le_left (v k) c]
      _ = M / n := by rw [← Finset.mul_sum, hv1, mul_one]
  have hLow_exp : avgExpect (⊤ : SimpleGraph V) hE
      (fun ω' ↦ l1Norm (avgWalk (⊤ : SimpleGraph V) wLow t₂ ω' - vecMean wLow)) ≤ ε / 2 := by
    have hspec := l21_convergence_upper (connected_top (V := V)) hE wLow t₂
    rw [gammaParam_top, show 2 * (((Fintype.card V : ℝ) - 1) / 2) = n - 1 by dsimp only [n]; ring]
      at hspec
    have hrate0 : 0 ≤ 1 - (n - 1)⁻¹ := by
      linarith [inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ n - 1 by linarith)]
    have hexp_base : (1 - (n - 1)⁻¹) ^ ((t₂ : ℝ) / 2) ≤
        Real.exp (-(t₂ : ℝ) / (2 * (n - 1))) := by
      have h1 : 1 - (n - 1)⁻¹ ≤ Real.exp (-(n - 1)⁻¹) := by
        linarith [Real.add_one_le_exp (-(n - 1)⁻¹)]
      calc (1 - (n - 1)⁻¹) ^ ((t₂ : ℝ) / 2)
          ≤ (Real.exp (-(n - 1)⁻¹)) ^ ((t₂ : ℝ) / 2) :=
            Real.rpow_le_rpow hrate0 h1 (by positivity)
        _ = Real.exp (-(n - 1)⁻¹ * ((t₂ : ℝ) / 2)) := (Real.exp_mul _ _).symm
        _ = Real.exp (-(t₂ : ℝ) / (2 * (n - 1))) := by congr 1; field_simp [hnm1_pos.ne']
    have hl2_bound : Real.sqrt n * l2Norm (wLow - vecMean wLow) ≤ Real.sqrt M := by
      have h1 : l2Norm (wLow - vecMean wLow) ≤ Real.sqrt (M / n) :=
        (l2Norm_sub_vecMean_le wLow).trans (by rw [l2Norm_def]; exact Real.sqrt_le_sqrt hLow_l2sq)
      calc Real.sqrt n * l2Norm (wLow - vecMean wLow)
          ≤ Real.sqrt n * Real.sqrt (M / n) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ = Real.sqrt (n * (M / n)) := (Real.sqrt_mul hn_pos.le _).symm
        _ = Real.sqrt M := by rw [mul_div_cancel₀ _ hn_pos.ne']
    have hexp_t2 : Real.exp (-(t₂ : ℝ) / (2 * (n - 1))) * Real.sqrt M ≤ ε / 2 := by
      have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
      have ht2_ge : 2 * (n - 1) * Real.log (2 * Real.sqrt M / ε) ≤ (t₂ : ℝ) := Nat.le_ceil _
      have harg : -(t₂ : ℝ) / (2 * (n - 1)) ≤ Real.log (ε / (2 * Real.sqrt M)) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n - 1))]
        have hlinv : Real.log (2 * Real.sqrt M / ε) = -Real.log (ε / (2 * Real.sqrt M)) := by
          rw [← Real.log_inv]; congr 1; field_simp [hε.ne', hsqrtM_pos.ne']
        nlinarith
      calc Real.exp (-(t₂ : ℝ) / (2 * (n - 1))) * Real.sqrt M
          ≤ Real.exp (Real.log (ε / (2 * Real.sqrt M))) * Real.sqrt M :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) hsqrtM_pos.le
        _ = ε / 2 := by rw [Real.exp_log (by positivity)]; field_simp [hsqrtM_pos.ne']
    calc avgExpect (⊤ : SimpleGraph V) hE
          (fun ω' ↦ l1Norm (avgWalk (⊤ : SimpleGraph V) wLow t₂ ω' - vecMean wLow))
        ≤ (1 - (n - 1)⁻¹) ^ ((t₂ : ℝ) / 2) * (Real.sqrt n * l2Norm (wLow - vecMean wLow)) := by
          linarith [hspec]
      _ ≤ Real.exp (-(t₂ : ℝ) / (2 * (n - 1))) * Real.sqrt M :=
          mul_le_mul hexp_base hl2_bound
            (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _)) (Real.exp_nonneg _)
      _ ≤ ε / 2 := hexp_t2
  have hHigh_pt : ∀ ω' : ℕ → (⊤ : SimpleGraph V).edgeFinset,
      l1Norm (avgWalk (⊤ : SimpleGraph V) wHigh t₂ ω' - vecMean wHigh) ≤ 2 * l1Norm wHigh := by
    intro ω'
    have h1 : l1Norm (avgWalk (⊤ : SimpleGraph V) wHigh t₂ ω' - vecMean wHigh) ≤
        l1Norm (avgWalk (⊤ : SimpleGraph V) wHigh t₂ ω') + l1Norm (vecMean wHigh) := by
      rw [sub_eq_add_neg]
      simpa [l1Norm_neg] using
        l1Norm_add_le (avgWalk (⊤ : SimpleGraph V) wHigh t₂ ω') (-vecMean wHigh)
    have hwalk_nn := avgWalk_nonneg (⊤ : SimpleGraph V) hHigh_nn t₂ ω'
    have hsum_abs : l1Norm wHigh = ∑ k : V, wHigh k := by
      rw [l1Norm_def]; exact Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (hHigh_nn k)
    have hA : l1Norm (avgWalk (⊤ : SimpleGraph V) wHigh t₂ ω') = l1Norm wHigh := by
      rw [l1Norm_def, hsum_abs, ← sum_avgWalk (⊤ : SimpleGraph V) wHigh t₂ ω']
      exact Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (hwalk_nn k)
    have hB : l1Norm (vecMean wHigh) = l1Norm wHigh := by
      have hsum_nn : 0 ≤ ∑ k : V, wHigh k := Finset.sum_nonneg fun k _ ↦ hHigh_nn k
      rw [l1Norm_def, hsum_abs]
      have heq1 : ∑ k : V, |vecMean wHigh k| = ∑ k : V, vecMean wHigh k :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [vecMean_apply]; exact abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le) hsum_nn)
      rw [heq1]; simp only [vecMean_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    linarith
  have hE_tri : avgExpect (⊤ : SimpleGraph V) hE
      (fun ω' ↦ l1Norm (avgWalk (⊤ : SimpleGraph V) v t₂ ω' - vecMean v)) ≤
      avgExpect (⊤ : SimpleGraph V) hE
        (fun ω' ↦ l1Norm (avgWalk (⊤ : SimpleGraph V) wLow t₂ ω' - vecMean wLow) +
          2 * l1Norm wHigh) := by
    rw [avgExpect_state_eq_finset_avg (⊤ : SimpleGraph V) hE v t₂ (fun u ↦ l1Norm (u - vecMean v)),
      avgExpect_state_eq_finset_avg (⊤ : SimpleGraph V) hE wLow t₂
        (fun u ↦ l1Norm (u - vecMean wLow) + 2 * l1Norm wHigh)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_) (by positivity)
    let ω' : ℕ → (⊤ : SimpleGraph V).edgeFinset :=
      fun k ↦ if hk : k < t₂ then σ ⟨k, hk⟩ else ⟨hE.choose, hE.choose_spec⟩
    have hσ1 : avgWalkFin (⊤ : SimpleGraph V) v σ = avgWalk (⊤ : SimpleGraph V) v t₂ ω' := by
      rw [avgWalk_eq_avgWalkFin]; congr 1; funext j; simp [ω', j.isLt]
    have hσ2 : avgWalkFin (⊤ : SimpleGraph V) wLow σ = avgWalk (⊤ : SimpleGraph V) wLow t₂ ω' := by
      rw [avgWalk_eq_avgWalkFin]; congr 1; funext j; simp [ω', j.isLt]
    rw [hσ1, hσ2]
    have heq : avgWalk (⊤ : SimpleGraph V) v t₂ ω' - vecMean v =
        (avgWalk (⊤ : SimpleGraph V) wLow t₂ ω' - vecMean wLow) +
        (avgWalk (⊤ : SimpleGraph V) wHigh t₂ ω' - vecMean wHigh) := by
      conv_lhs => rw [hsplit, avgWalk_add, vecMean_add]
      abel
    rw [heq]
    linarith [l1Norm_add_le (avgWalk (⊤ : SimpleGraph V) wLow t₂ ω' - vecMean wLow)
      (avgWalk (⊤ : SimpleGraph V) wHigh t₂ ω' - vecMean wHigh), hHigh_pt ω']
  rw [avgExpect_state_add (⊤ : SimpleGraph V) hE wLow t₂
    (fun u ↦ l1Norm (u - vecMean wLow)) (fun _ ↦ 2 * l1Norm wHigh), avgExpect_const] at hE_tri
  linarith [hE_tri, hLow_exp, hHigh_l1]

/-- Explicit non-asymptotic `L¹` mixing-time upper bound on the complete graph `K_n` (`n ≥ 2`) for
any `p ∈ (1, 2)` and `ε > 0`, via `S_p`-truncation followed by `L² → L¹` spectral decay. -/
theorem mixingTimeL1_top_le_of_rpow [Fintype V] [DecidableEq V] [Nontrivial V]
    (hE : (⊤ : SimpleGraph V).edgeFinset.Nonempty) {p ε : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hε : 0 < ε) :
    let C : ℝ := (2 : ℝ) ^ (2 - p) / (1 - (2 : ℝ) ^ (1 - p))
    let M : ℝ := (4 * (1 + C) / ε) ^ (p - 1)⁻¹
    let n : ℝ := (Fintype.card V : ℝ)
    mixingTimeL1 (⊤ : SimpleGraph V) hE ε ≤
      ⌈(p - 1) * n * Real.log n / (2 * (1 - (2 : ℝ) ^ (1 - p)))⌉₊ +
      ⌈2 * (n - 1) * Real.log (2 * Real.sqrt M / ε)⌉₊ := by
  intro C M n
  have hn2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast Fintype.one_lt_card
  have hn_pos : (0 : ℝ) < n := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have h2pow_lt : (2 : ℝ) ^ (1 - p) < 1 := by
    rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by simp]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have h2pow_gt : (2 : ℝ)⁻¹ < (2 : ℝ) ^ (1 - p) := by
    rw [show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by simp [Real.rpow_neg_one]]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hc1_pos : 0 < 1 - (2 : ℝ) ^ (1 - p) := sub_pos.mpr h2pow_lt
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hM_pow : M ^ (p - 1) = 4 * (1 + C) / ε := by
    dsimp only [M]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hpm1.ne', Real.rpow_one]
  set t₁ : ℕ := ⌈(p - 1) * n * Real.log n / (2 * (1 - (2 : ℝ) ^ (1 - p)))⌉₊
  set t₂ : ℕ := ⌈2 * (n - 1) * Real.log (2 * Real.sqrt M / ε)⌉₊
  rw [mixingTimeL1_eq_sInf_corners]
  refine Nat.sInf_le fun i ↦ ?_
  rw [avgExpect_state_split (⊤ : SimpleGraph V) hE (stdBasis i) t₁ t₂
    (fun w ↦ l1Norm (w - vecMean (stdBasis i)))]
  have houter : avgExpect (⊤ : SimpleGraph V) hE
      (fun ω ↦ avgExpect (⊤ : SimpleGraph V) hE
        (fun ω' ↦ l1Norm (avgWalk (⊤ : SimpleGraph V)
          (avgWalk (⊤ : SimpleGraph V) (stdBasis i) t₁ ω) t₂ ω' - vecMean (stdBasis i)))) ≤
      avgExpect (⊤ : SimpleGraph V) hE
        (fun ω ↦ ε / 2 + 2 * (n / M) ^ (p - 1) *
          rpowPotential p (avgWalk (⊤ : SimpleGraph V) (stdBasis i) t₁ ω)) := by
    rw [avgExpect_state_eq_finset_avg (⊤ : SimpleGraph V) hE (stdBasis i) t₁
        (fun u ↦ avgExpect (⊤ : SimpleGraph V) hE
          (fun ω' ↦ l1Norm (avgWalk (⊤ : SimpleGraph V) u t₂ ω' - vecMean (stdBasis i)))),
      avgExpect_state_eq_finset_avg (⊤ : SimpleGraph V) hE (stdBasis i) t₁
        (fun u ↦ ε / 2 + 2 * (n / M) ^ (p - 1) * rpowPotential p u)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_) (by positivity)
    let ω : ℕ → (⊤ : SimpleGraph V).edgeFinset :=
      fun k ↦ if hk : k < t₁ then σ ⟨k, hk⟩ else ⟨hE.choose, hE.choose_spec⟩
    have hσ : avgWalkFin (⊤ : SimpleGraph V) (stdBasis i) σ =
        avgWalk (⊤ : SimpleGraph V) (stdBasis i) t₁ ω := by
      rw [avgWalk_eq_avgWalkFin]; congr 1; funext j; simp [ω, j.isLt]
    rw [hσ, ← vecMean_avgWalk (⊤ : SimpleGraph V) (stdBasis i) t₁ ω]
    exact top_finishing_phase_bound hE hp1 hε hM_pos
      (avgWalk_nonneg _ (fun k ↦ by by_cases h : k = i <;> simp [h]) t₁ ω)
      (by rw [sum_avgWalk]; simp [stdBasis_apply])
  rw [avgExpect_state_add (⊤ : SimpleGraph V) hE (stdBasis i) t₁ (fun _ ↦ ε / 2)
    (fun w ↦ 2 * (n / M) ^ (p - 1) * rpowPotential p w),
    avgExpect_const, avgExpect_state_smul] at houter
  have hSp_t1 := expect_rpowPotential_top_le hE hp1 hp2 i t₁
  have hpow_t1 : (1 - 2 * (1 - (2 : ℝ) ^ (1 - p)) / n) ^ t₁ ≤ n ^ (1 - p) := by
    let α : ℝ := 2 * (1 - (2 : ℝ) ^ (1 - p)) / n
    have hα0 : 0 < α := by dsimp only [α]; positivity
    have h1m : 0 ≤ 1 - α := sub_nonneg.mpr (by dsimp only [α]; rw [div_le_one hn_pos]; linarith)
    have hbase : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
    have harg : -(t₁ : ℝ) * α ≤ (1 - p) * Real.log n := by
      have hmul := mul_le_mul_of_nonneg_right
        (Nat.le_ceil ((p - 1) * n * Real.log n / (2 * (1 - (2 : ℝ) ^ (1 - p))))) hα0.le
      have hsimp : (p - 1) * n * Real.log n / (2 * (1 - (2 : ℝ) ^ (1 - p))) * α =
          (p - 1) * Real.log n := by dsimp only [α]; field_simp [hn_pos.ne', hc1_pos.ne']
      linarith
    calc (1 - α) ^ t₁
        ≤ (Real.exp (-α)) ^ t₁ := pow_le_pow_left₀ h1m hbase t₁
      _ = Real.exp (-(t₁ : ℝ) * α) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp ((1 - p) * Real.log n) := Real.exp_le_exp.mpr harg
      _ = n ^ (1 - p) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  have hSp_bound : avgExpect (⊤ : SimpleGraph V) hE
      (fun ω ↦ rpowPotential p (avgWalk (⊤ : SimpleGraph V) (stdBasis i) t₁ ω)) ≤
      (1 + C) * n ^ (1 - p) := by linarith [hSp_t1, hpow_t1]
  have hcancel : 2 * (n / M) ^ (p - 1) * ((1 + C) * n ^ (1 - p)) = ε / 2 := by
    rw [Real.div_rpow hn_pos.le hM_pos.le, hM_pow]
    have hn_cancel : n ^ (p - 1) * n ^ (1 - p) = 1 := by
      rw [← Real.rpow_add hn_pos, show (p - 1) + (1 - p) = 0 by ring, Real.rpow_zero]
    have h1C : (1 + C) ≠ 0 := by linarith
    calc 2 * (n ^ (p - 1) / (4 * (1 + C) / ε)) * ((1 + C) * n ^ (1 - p))
        = (2 * (1 + C) / (4 * (1 + C) / ε)) * (n ^ (p - 1) * n ^ (1 - p)) := by ring
      _ = ε / 2 := by rw [hn_cancel, mul_one]; field_simp [hε.ne', h1C]; ring
  linarith [houter, mul_le_mul_of_nonneg_left hSp_bound (by positivity : 0 ≤ 2 * (n / M) ^ (p - 1)),
    hcancel]

/-- Sharp asymptotic `L¹` mixing-time upper bound on `K_n` (matching Chatterjee–Diaconis–Sly–Zhang):
for every `ε > 0` and `η > 0`, eventually `(2 log 2) t_{ε, 1}(K_n) / (n log n) ≤ 1 + η`. -/
theorem completeGraph_mixingTimeL1_asymptotic_upper {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ), N ≤ n →
      ∀ (hE : (⊤ : SimpleGraph (Fin n)).edgeFinset.Nonempty),
        (2 * Real.log 2) * (mixingTimeL1 (⊤ : SimpleGraph (Fin n)) hE ε : ℝ) /
            ((n : ℝ) * Real.log (n : ℝ)) ≤ 1 + η := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ : ℝ := min (1 / 2) (η / (2 * Real.log 2))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  let p : ℝ := 1 + δ
  have hp1 : 1 < p := by dsimp only [p]; linarith
  have hp2 : p < 2 := by dsimp only [p]; linarith [min_le_left (1 / 2) (η / (2 * Real.log 2))]
  have hc1_pos : 0 < 1 - (2 : ℝ) ^ (1 - p) := sub_pos.mpr <| by
    rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by simp]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hlead : (2 * Real.log 2) * ((p - 1) / (2 * (1 - (2 : ℝ) ^ (1 - p)))) ≤ 1 + η / 2 := by
    let x : ℝ := (p - 1) * Real.log 2
    have hx_le : x ≤ η / 2 := by
      have hmul := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (η / (2 * Real.log 2))) hlog2.le
      have hrhs : η / (2 * Real.log 2) * Real.log 2 = η / 2 := by field_simp [hlog2.ne']
      dsimp only [x, p]; linarith
    have hexp_eq : (2 : ℝ) ^ (1 - p) = Real.exp (-x) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; dsimp only [x]; ring
    have hone_sub : x ≤ (1 + x) * (1 - Real.exp (-x)) := by
      have h2 := mul_le_mul_of_nonneg_right
        (show 1 + x ≤ Real.exp x by linarith [Real.add_one_le_exp x]) (Real.exp_pos (-x)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2; nlinarith
    have hdiv : x / (1 - Real.exp (-x)) ≤ 1 + x := by
      rw [div_le_iff₀ (by rwa [← hexp_eq])]; linarith
    have hlhs : (2 * Real.log 2) * ((p - 1) / (2 * (1 - (2 : ℝ) ^ (1 - p)))) =
        x / (1 - Real.exp (-x)) := by
      rw [← hexp_eq]; dsimp only [x]; field_simp [hc1_pos.ne']
    rw [hlhs]; linarith
  let C : ℝ := (2 : ℝ) ^ (2 - p) / (1 - (2 : ℝ) ^ (1 - p))
  let M : ℝ := (4 * (1 + C) / ε) ^ (p - 1)⁻¹
  let K : ℝ := 2 + 2 * max (Real.log (2 * Real.sqrt M / ε)) 0
  let N : ℕ := max 2 (⌈Real.exp (4 * Real.log 2 * K / η)⌉₊ + 1)
  refine ⟨N, le_max_left _ _, fun n hn hE ↦ ?_⟩
  have hn2_nat : 2 ≤ n := (le_max_left _ _).trans hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have _ : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have hub := mixingTimeL1_top_le_of_rpow (V := Fin n) hE hp1 hp2 hε
  simp only [Fintype.card_fin] at hub
  have hceil1 : (⌈(p - 1) * (n : ℝ) * Real.log (n : ℝ) / (2 * (1 - (2 : ℝ) ^ (1 - p)))⌉₊ : ℝ) ≤
      (p - 1) * (n : ℝ) * Real.log (n : ℝ) / (2 * (1 - (2 : ℝ) ^ (1 - p))) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hceil2 : (⌈2 * ((n : ℝ) - 1) * Real.log (2 * Real.sqrt M / ε)⌉₊ : ℝ) ≤
      2 * (n : ℝ) * max (Real.log (2 * Real.sqrt M / ε)) 0 + 1 := by
    have hle : 2 * ((n : ℝ) - 1) * Real.log (2 * Real.sqrt M / ε) ≤
        2 * (n : ℝ) * max (Real.log (2 * Real.sqrt M / ε)) 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (le_max_right _ _))
    exact (Nat.cast_le.mpr (Nat.ceil_mono hle)).trans (Nat.ceil_lt_add_one (by positivity)).le
  have hcast_ub : (mixingTimeL1 (⊤ : SimpleGraph (Fin n)) hE ε : ℝ) ≤
      ((p - 1) / (2 * (1 - (2 : ℝ) ^ (1 - p)))) * ((n : ℝ) * Real.log (n : ℝ)) + K * (n : ℝ) := by
    have hcast : (mixingTimeL1 (⊤ : SimpleGraph (Fin n)) hE ε : ℝ) ≤
        (⌈(p - 1) * (n : ℝ) * Real.log (n : ℝ) / (2 * (1 - (2 : ℝ) ^ (1 - p)))⌉₊ : ℝ) +
        (⌈2 * ((n : ℝ) - 1) * Real.log (2 * Real.sqrt M / ε)⌉₊ : ℝ) := by exact_mod_cast hub
    have hrew : (p - 1) * (n : ℝ) * Real.log (n : ℝ) / (2 * (1 - (2 : ℝ) ^ (1 - p))) =
        ((p - 1) / (2 * (1 - (2 : ℝ) ^ (1 - p)))) * ((n : ℝ) * Real.log (n : ℝ)) := by ring
    dsimp only [K]; linarith [hcast, hceil1, hceil2, hrew, hn2]
  have hlogn_big : 4 * Real.log 2 * K / η ≤ Real.log (n : ℝ) := by
    have hN2 : ⌈Real.exp (4 * Real.log 2 * K / η)⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
    have hceil_le : (⌈Real.exp (4 * Real.log 2 * K / η)⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : ⌈Real.exp (4 * Real.log 2 * K / η)⌉₊ ≤ n)
    calc 4 * Real.log 2 * K / η
        = Real.log (Real.exp (4 * Real.log 2 * K / η)) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans hceil_le)
  have hrem : (2 * Real.log 2) * K / Real.log (n : ℝ) ≤ η / 2 := by
    rw [div_le_iff₀ hlogn_pos]
    have hmul := mul_le_mul_of_nonneg_left hlogn_big (by positivity : (0 : ℝ) ≤ η / 2)
    have hsimp : η / 2 * (4 * Real.log 2 * K / η) = 2 * Real.log 2 * K := by
      field_simp [hη.ne']; ring
    linarith
  have hden_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hlogn_pos
  calc (2 * Real.log 2) * (mixingTimeL1 (⊤ : SimpleGraph (Fin n)) hE ε : ℝ) /
        ((n : ℝ) * Real.log (n : ℝ))
      ≤ (2 * Real.log 2) *
          (((p - 1) / (2 * (1 - (2 : ℝ) ^ (1 - p)))) * ((n : ℝ) * Real.log (n : ℝ)) +
            K * (n : ℝ)) / ((n : ℝ) * Real.log (n : ℝ)) := by gcongr
    _ = (2 * Real.log 2) * ((p - 1) / (2 * (1 - (2 : ℝ) ^ (1 - p)))) +
          (2 * Real.log 2) * K / Real.log (n : ℝ) := by field_simp [hn_pos.ne', hlogn_pos.ne']
    _ ≤ (1 + η / 2) + η / 2 := add_le_add hlead hrem
    _ = 1 + η := by ring

end

end Papers.arxiv_2205_04535
