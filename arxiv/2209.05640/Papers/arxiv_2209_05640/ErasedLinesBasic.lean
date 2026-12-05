module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanxu Hou, Mario Blaum, "On MDS Condition
   and Erased Lines Recovery of Generalized Expanded-Blaum-Roth Codes and Generalized Blaum-Roth
   Codes", arXiv:2209.05640 (v1), https://arxiv.org/abs/2209.05640. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2209_05640.Defs
public import Papers.arxiv_2209_05640.LinearSystem

/-!
# Basic Line-Polynomial Machinery and Recovery Matrices for Section IV.B

Formalizes the foundational line-polynomial calculus, coset group-sum identities, slope-offset
sets, shifted-sum divisibility identities, and recovery-matrix definitions from Section IV.B
(`\label{sec:erased}`, lines 895–1298) of Hanxu Hou and Mario Blaum,
*"On MDS Condition and Erased Lines Recovery of Generalized Expanded-Blaum-Roth Codes and
Generalized Blaum-Roth Codes"* (`arXiv:2209.05640v1`).

## Main Definitions and Results

- `slopeLinePoly`: The polynomial
  $\bar{s}_\ell(x) = \sum_{j=0}^{k+r-1} s_{(\ell - i j) \bmod p\tau, j} x^j$ representing the
  $k + r$ symbols in line $\ell \in \mathbb{Z}_{p\tau}$ of slope $i \in \mathbb{Z}_{p\tau}$
  (lines 933–942 and 1146–1154).
- `sum_slopeLinePoly_group_eq_zero`, `sum_slopeLinePoly_filter_mod_eq_zero`: For each group
  $\mu \in \{0, 1, \ldots, \tau - 1\}$, the sum of the $p$ slope-$i$ line polynomials in group
  $\mu$ vanishes (Example 4, Eqs. (8)–(9); Theorem 7, Eq. (20) `\label{eq:rec-row}`).
- `unique_slopeLinePoly_of_distinct_groups`: One-by-one group recovery when $t \le \tau$ erased
  lines lie in $t$ distinct groups modulo $\tau$ (lines 1113–1115).
- `slopeBadOffsets`, `slopeGoodOffsets`, `card_slopeGoodOffsets_ge`: The index sets $\mathcal{I}$
  and $\bar{\mathcal{I}}$ and the cardinality bound
  $|\bar{\mathcal{I}}| \ge r - \lceil r / p \rceil$ (lines 1102–1107).
- `mul_neg_inv_add_one_eq_zero`, `gebr_shifted_sum_slopeLinePoly_dvd`,
  `gbr_shifted_sum_slopeLinePoly_dvd`: Equation (17) and the shifted-sum
  identities in Equation (18) (`\label{eq:rec-key}`, lines 1165–1204) for GEBR and GBR codes.
- `dvd_of_isCoprime_det_of_dvd_mulVec`, `sum_erased_eq_sum_univ_of_eq_outside`: Cramér-adjugate
  divisibility and erased-index summation identities used in recovery proofs.
- `gebrLineRecoveryMatrix`, `gbrLineRecoveryMatrix`: The $t \times t$ recovery matrices for
  Theorem 7 and Theorem 8.
-/

public section

namespace Papers.arxiv_2209_05640

open Polynomial BigOperators Matrix

variable {F : Type*}

/-! ## Section IV.B.1: Slope-$i$ Line Polynomials $\bar{s}_\ell(x)$ -/

private theorem poly_finset_sum_coeff [Semiring F] {ι : Type*} (s : Finset ι)
    (f : ι → F[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

/-- The slope-$i$ line polynomial
$$\bar{s}_\ell(x) = \sum_{j=0}^{k+r-1} s_{(\ell - i j) \bmod p\tau, j} x^j$$
representing the $k + r$ symbols along toroidal line $\ell \in \mathbb{Z}_{p\tau}$ of slope
$i \in \mathbb{Z}_{p\tau}$ (Section IV.B, lines 935–939 and 1146–1154). -/
noncomputable def slopeLinePoly [Semiring F] (p τ k r : ℕ) (s : Fin (k + r) → F[X])
    (i ℓ : ZMod (p * τ)) : F[X] :=
  ∑ j : Fin (k + r), C ((s j).coeff (ℓ - i * (j : ZMod (p * τ))).val) * X ^ (j : ℕ)

theorem slopeLinePoly_def [Semiring F] (p τ k r : ℕ) (s : Fin (k + r) → F[X])
    (i ℓ : ZMod (p * τ)) :
    slopeLinePoly p τ k r s i ℓ =
      ∑ j : Fin (k + r), C ((s j).coeff (ℓ - i * (j : ZMod (p * τ))).val) * X ^ (j : ℕ) := by
  rfl

@[simp]
theorem slopeLinePoly_zero [Semiring F] (p τ k r : ℕ) (i ℓ : ZMod (p * τ)) :
    slopeLinePoly p τ k r (0 : Fin (k + r) → F[X]) i ℓ = 0 := by
  simp [slopeLinePoly]

theorem slopeLinePoly_add [Semiring F] (p τ k r : ℕ) (s₁ s₂ : Fin (k + r) → F[X])
    (i ℓ : ZMod (p * τ)) :
    slopeLinePoly p τ k r (s₁ + s₂) i ℓ =
      slopeLinePoly p τ k r s₁ i ℓ + slopeLinePoly p τ k r s₂ i ℓ := by
  unfold slopeLinePoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [add_mul]

theorem slopeLinePoly_sub [Ring F] (p τ k r : ℕ) (s₁ s₂ : Fin (k + r) → F[X])
    (i ℓ : ZMod (p * τ)) :
    slopeLinePoly p τ k r (s₁ - s₂) i ℓ =
      slopeLinePoly p τ k r s₁ i ℓ - slopeLinePoly p τ k r s₂ i ℓ := by
  unfold slopeLinePoly
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [sub_mul]

theorem coeff_slopeLinePoly_eq [Semiring F] (p τ k r : ℕ) (s : Fin (k + r) → F[X])
    (i ℓ : ZMod (p * τ)) (d : ℕ) :
    (slopeLinePoly p τ k r s i ℓ).coeff d =
      if hd : d < k + r then
        (s ⟨d, hd⟩).coeff (ℓ - i * (d : ZMod (p * τ))).val
      else 0 := by
  unfold slopeLinePoly
  rw [poly_finset_sum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hd
  · rw [Finset.sum_eq_single ⟨d, hd⟩]
    · simp
    · intro j _ hne
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne (Fin.ext h.symm))
    · intro habs
      exact False.elim (habs (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hd (h ▸ j.isLt))

@[simp]
theorem coeff_slopeLinePoly [Semiring F] (p τ k r : ℕ) (s : Fin (k + r) → F[X])
    (i ℓ : ZMod (p * τ)) (j : Fin (k + r)) :
    (slopeLinePoly p τ k r s i ℓ).coeff (j : ℕ) =
      (s j).coeff (ℓ - i * (j : ZMod (p * τ))).val := by
  rw [coeff_slopeLinePoly_eq]
  split_ifs with hd
  · rfl
  · exact False.elim (hd j.isLt)

theorem coeff_slopeLinePoly_of_ge [Semiring F] (p τ k r : ℕ) (s : Fin (k + r) → F[X])
    (i ℓ : ZMod (p * τ)) {d : ℕ} (hd : k + r ≤ d) :
    (slopeLinePoly p τ k r s i ℓ).coeff d = 0 := by
  rw [coeff_slopeLinePoly_eq, dite_eq_right_iff.mpr fun h ↦ False.elim ((not_lt.mpr hd) h)]

/-- Every slope-$i$ line polynomial $\bar{s}_\ell(x)$ has degree strictly less than $k + r$
(Section IV.B, lines 1150–1154). -/
theorem degree_slopeLinePoly_lt [Semiring F] (p τ k r : ℕ) (s : Fin (k + r) → F[X])
    (i ℓ : ZMod (p * τ)) :
    (slopeLinePoly p τ k r s i ℓ).degree < ((k + r : ℕ) : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro d hd
  exact coeff_slopeLinePoly_of_ge p τ k r s i ℓ hd

/-- When $k + r \le (p - 1)\tau$, every slope-$i$ line polynomial $\bar{s}_\ell(x)$ has degree
strictly less than $(p - 1)\tau$, so its last $\tau$ coefficients at degrees
$(p - 1)\tau, \ldots, p\tau - 1$ are zero (Section IV.B, lines 1033–1037 and 1259–1260). -/
theorem degree_slopeLinePoly_lt_pred_mul [Semiring F] {p τ k r : ℕ}
    (hkr : k + r ≤ (p - 1) * τ) (s : Fin (k + r) → F[X]) (i ℓ : ZMod (p * τ)) :
    (slopeLinePoly p τ k r s i ℓ).degree < (((p - 1) * τ : ℕ) : WithBot ℕ) :=
  lt_of_lt_of_le (degree_slopeLinePoly_lt p τ k r s i ℓ) (WithBot.coe_le_coe.mpr hkr)

theorem coeff_slopeLinePoly_eq_zero_of_last_tau [Semiring F] {p τ k r : ℕ}
    (hkr : k + r ≤ (p - 1) * τ) (s : Fin (k + r) → F[X]) (i ℓ : ZMod (p * τ))
    {d : ℕ} (hd : (p - 1) * τ ≤ d) :
    (slopeLinePoly p τ k r s i ℓ).coeff d = 0 :=
  coeff_slopeLinePoly_of_ge p τ k r s i ℓ (le_trans hkr hd)

/-- Recovering all slope-$i$ line polynomials $\bar{s}_\ell(x)$ ($\ell \in \mathbb{Z}_{p\tau}$)
uniquely recovers all $k + r$ column polynomials $s_0(x), \ldots, s_{k+r-1}(x)$ of degree strictly
less than $p\tau$ (Section IV.B, lines 940–942 and 1146–1151). -/
theorem eq_of_forall_slopeLinePoly_eq [Semiring F] {p τ k r : ℕ}
    {s₁ s₂ : Fin (k + r) → F[X]} (i : ZMod (p * τ))
    (hs₁ : ∀ j : Fin (k + r), (s₁ j).degree < ((p * τ : ℕ) : WithBot ℕ))
    (hs₂ : ∀ j : Fin (k + r), (s₂ j).degree < ((p * τ : ℕ) : WithBot ℕ))
    (h : ∀ ℓ : ZMod (p * τ), slopeLinePoly p τ k r s₁ i ℓ = slopeLinePoly p τ k r s₂ i ℓ) :
    s₁ = s₂ := by
  ext j m
  by_cases hm : m < p * τ
  · let ℓ : ZMod (p * τ) := (m : ZMod (p * τ)) + i * (j : ZMod (p * τ))
    have hcoeff := congr_arg (fun f : F[X] ↦ f.coeff (j : ℕ)) (h ℓ)
    simp only [coeff_slopeLinePoly] at hcoeff
    have hsub : ℓ - i * (j : ZMod (p * τ)) = (m : ZMod (p * τ)) := add_sub_cancel_right _ _
    rw [hsub, ZMod.val_natCast_of_lt hm] at hcoeff
    exact hcoeff
  · have hm' : p * τ ≤ m := le_of_not_gt hm
    have h₁ : (s₁ j).coeff m = 0 :=
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (hs₁ j) (WithBot.coe_le_coe.mpr hm'))
    have h₂ : (s₂ j).coeff m = 0 :=
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (hs₂ j) (WithBot.coe_le_coe.mpr hm'))
    rw [h₁, h₂]

/-! ## Section IV.B.2: Group Sums of Line Polynomials and One-by-One Group Recovery -/

private theorem val_add_mul_tau_shift {p τ c : ℕ} (hp : 0 < p) (hτ : 0 < τ)
    [NeZero (p * τ)] (δ : ZMod (p * τ)) :
    (((c * τ : ℕ) : ZMod (p * τ)) + δ).val =
      ((c + δ.val / τ) % p) * τ + δ.val % τ := by
  set q₀ := δ.val / τ
  set μ' := δ.val % τ
  have hμ' : μ' < τ := Nat.mod_lt δ.val hτ
  have hδ : δ.val = q₀ * τ + μ' := by
    dsimp [q₀, μ']
    rw [mul_comm (δ.val / τ) τ]
    exact (Nat.div_add_mod δ.val τ).symm
  have hcast_δ : δ = ((q₀ * τ + μ' : ℕ) : ZMod (p * τ)) := by
    rw [← hδ, ZMod.natCast_zmod_val]
  have hmod_lt : ((c + q₀) % p) * τ + μ' < p * τ := by
    have h1 : (c + q₀) % p + 1 ≤ p := Nat.succ_le_of_lt (Nat.mod_lt _ hp)
    calc ((c + q₀) % p) * τ + μ' < ((c + q₀) % p) * τ + τ := Nat.add_lt_add_left hμ' _
      _ = ((c + q₀) % p + 1) * τ := by ring
      _ ≤ p * τ := Nat.mul_le_mul_right τ h1
  have hdiv : (c + q₀) * τ + μ' =
      (p * τ) * ((c + q₀) / p) + (((c + q₀) % p) * τ + μ') := by
    have h2 : c + q₀ = p * ((c + q₀) / p) + (c + q₀) % p := (Nat.div_add_mod (c + q₀) p).symm
    calc (c + q₀) * τ + μ' = (p * ((c + q₀) / p) + (c + q₀) % p) * τ + μ' := by
          rw [← h2]
      _ = (p * τ) * ((c + q₀) / p) + (((c + q₀) % p) * τ + μ') := by ring
  have hzmod_eq :
      ((c * τ : ℕ) : ZMod (p * τ)) + δ =
        ((((c + q₀) % p) * τ + μ' : ℕ) : ZMod (p * τ)) := by
    rw [hcast_δ, ← Nat.cast_add]
    have hadd : c * τ + (q₀ * τ + μ') = (c + q₀) * τ + μ' := by ring
    rw [hadd, hdiv, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  rw [hzmod_eq, ZMod.val_natCast_of_lt hmod_lt]

private theorem sum_range_shift_mod {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : 0 < p)
    (q₀ : ℕ) (f : ℕ → M) :
    ∑ c ∈ Finset.range p, f ((c + q₀) % p) = ∑ c' ∈ Finset.range p, f c' := by
  have : NeZero p := ⟨hp.ne'⟩
  refine Finset.sum_bij (fun c _ ↦ (c + q₀) % p) ?_ ?_ ?_ ?_
  · intro c _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp)
  · intro c₁ hc₁ c₂ hc₂ heq
    rw [Finset.mem_range] at hc₁ hc₂
    have h1 : (c₁ : ZMod p) + (q₀ : ZMod p) = (c₂ : ZMod p) + (q₀ : ZMod p) := by
      have hcast := congr_arg (fun n : ℕ ↦ (n : ZMod p)) heq
      simpa [ZMod.natCast_mod] using hcast
    have h2 : (c₁ : ZMod p) = (c₂ : ZMod p) := add_right_cancel h1
    have hval := congr_arg ZMod.val h2
    rwa [ZMod.val_natCast_of_lt hc₁, ZMod.val_natCast_of_lt hc₂] at hval
  · intro c' hc'
    rw [Finset.mem_range] at hc'
    refine ⟨(c' + p - q₀ % p) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
    have hcast :
        (((((c' + p - q₀ % p) % p + q₀) % p : ℕ)) : ZMod p) = (c' : ZMod p) := by
      have hle : q₀ % p ≤ c' + p := le_trans (le_of_lt (Nat.mod_lt q₀ hp)) (Nat.le_add_left _ _)
      simp [ZMod.natCast_mod, Nat.cast_sub hle]
    have hval := congr_arg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp), ZMod.val_natCast_of_lt hc'] at hval
  · intro _ _
    rfl

/-- **Group sum identity for slope-$i$ line polynomials**
(Example 4, Eqs. (8)–(9) `\label{eq:exm-col0}`–`\label{eq:exm-col1}`; Section IV.B, lines 1058–1100
and Eq. (20) `\label{eq:rec-row}`, lines 1228–1245):
For any group index $\mu \in \{0, 1, \ldots, \tau - 1\}$, if every column polynomial $s_j(x)$
belongs to $\mathcal{C}_{p\tau}(g(x), \tau, q, d)$, then the sum of the $p$ slope-$i$ line
polynomials in group $\mu$ is zero:
$$\sum_{c=0}^{p-1} \bar{s}_{c\tau + \mu}(x) = 0.$$ -/
theorem sum_slopeLinePoly_group_eq_zero [CommRing F] [CharP F 2]
    {p τ k r μ : ℕ} {g : F[X]} {s : Fin (k + r) → F[X]}
    (hp : 0 < p) (hμ : μ < τ) (hs : ∀ j : Fin (k + r), MemColumnPolyCode p τ g (s j))
    (i : ZMod (p * τ)) :
    ∑ c ∈ Finset.range p, slopeLinePoly p τ k r s i ((c * τ + μ : ℕ) : ZMod (p * τ)) = 0 := by
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.zero_le μ) hμ
  have : NeZero (p * τ) := ⟨(Nat.mul_pos hp hτ).ne'⟩
  ext d
  rw [poly_finset_sum_coeff, coeff_zero]
  by_cases hd : d < k + r
  · let j : Fin (k + r) := ⟨d, hd⟩
    have hrew :
        (∑ c ∈ Finset.range p,
          (slopeLinePoly p τ k r s i ((c * τ + μ : ℕ) : ZMod (p * τ))).coeff d) =
        ∑ c ∈ Finset.range p,
          (s j).coeff (((c * τ : ℕ) : ZMod (p * τ)) +
            (((μ : ℕ) : ZMod (p * τ)) - i * (j : ZMod (p * τ)))).val := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change (slopeLinePoly p τ k r s i ((c * τ + μ : ℕ) : ZMod (p * τ))).coeff (j : ℕ) = _
      rw [coeff_slopeLinePoly, Nat.cast_add, add_sub_assoc]
    rw [hrew]
    set δ : ZMod (p * τ) := ((μ : ℕ) : ZMod (p * τ)) - i * (j : ZMod (p * τ))
    have hval :
        (∑ c ∈ Finset.range p, (s j).coeff (((c * τ : ℕ) : ZMod (p * τ)) + δ).val) =
          ∑ c ∈ Finset.range p,
            (s j).coeff (((c + δ.val / τ) % p) * τ + δ.val % τ) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [val_add_mul_tau_shift hp hτ δ]
    rw [hval, sum_range_shift_mod hp (δ.val / τ) (fun c' ↦ (s j).coeff (c' * τ + δ.val % τ))]
    exact sum_coeff_arith_prog_eq_zero hp (Nat.mod_lt δ.val hτ) (hs j)
  · refine Finset.sum_eq_zero fun c _ ↦ ?_
    exact coeff_slopeLinePoly_of_ge p τ k r s i _ (le_of_not_gt hd)

/-- Filtered-sum formulation of `sum_slopeLinePoly_group_eq_zero` over all lines
$\ell \in \mathbb{Z}_{p\tau}$ in group $\mu$ ($\ell.\mathrm{val} \bmod \tau = \mu$). -/
theorem sum_slopeLinePoly_filter_mod_eq_zero [CommRing F] [CharP F 2]
    {p τ k r μ : ℕ} [NeZero (p * τ)] {g : F[X]} {s : Fin (k + r) → F[X]}
    (hp : 0 < p) (hμ : μ < τ) (hs : ∀ j : Fin (k + r), MemColumnPolyCode p τ g (s j))
    (i : ZMod (p * τ)) :
    (∑ ℓ : ZMod (p * τ) with ℓ.val % τ = μ, slopeLinePoly p τ k r s i ℓ) = 0 := by
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.zero_le μ) hμ
  rw [← sum_slopeLinePoly_group_eq_zero hp hμ hs i]
  symm
  refine Finset.sum_bij (fun (c : ℕ) _ ↦ ((c * τ + μ : ℕ) : ZMod (p * τ))) ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_range] at hc
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hlt : c * τ + μ < p * τ := by
      have h1 : c + 1 ≤ p := Nat.succ_le_of_lt hc
      calc c * τ + μ < c * τ + τ := Nat.add_lt_add_left hμ _
        _ = (c + 1) * τ := by ring
        _ ≤ p * τ := Nat.mul_le_mul_right τ h1
    rw [ZMod.val_natCast_of_lt hlt, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hμ]
  · intro c₁ hc₁ c₂ hc₂ heq
    rw [Finset.mem_range] at hc₁ hc₂
    have hlt₁ : c₁ * τ + μ < p * τ := by
      calc c₁ * τ + μ < c₁ * τ + τ := Nat.add_lt_add_left hμ _
        _ = (c₁ + 1) * τ := by ring
        _ ≤ p * τ := Nat.mul_le_mul_right τ (Nat.succ_le_of_lt hc₁)
    have hlt₂ : c₂ * τ + μ < p * τ := by
      calc c₂ * τ + μ < c₂ * τ + τ := Nat.add_lt_add_left hμ _
        _ = (c₂ + 1) * τ := by ring
        _ ≤ p * τ := Nat.mul_le_mul_right τ (Nat.succ_le_of_lt hc₂)
    have hval := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    have hmul : c₁ * τ = c₂ * τ := Nat.add_right_cancel hval
    exact Nat.eq_of_mul_eq_mul_right hτ hmul
  · intro ℓ hℓ
    rw [Finset.mem_filter] at hℓ
    have hdiv_lt : ℓ.val / τ < p :=
      (Nat.div_lt_iff_lt_mul hτ).mpr ℓ.val_lt
    refine ⟨ℓ.val / τ, Finset.mem_range.mpr hdiv_lt, ?_⟩
    have hdecomp : (ℓ.val / τ) * τ + μ = ℓ.val := by
      rw [← hℓ.2, mul_comm (ℓ.val / τ) τ, Nat.div_add_mod]
    rw [hdecomp, ZMod.natCast_zmod_val]
  · intro _ _
    rfl

/-- **One-by-one group recovery when erased lines lie in distinct groups**
(Section IV.B, lines 1113–1115): If $t \le \tau$ erased lines $e_1, \ldots, e_t$ of slope $i$ lie
in $t$ distinct groups modulo $\tau$ (so $\eta = t$), then each erased line polynomial
$\bar{s}_{e_h}(x)$ is equal to the sum of the non-erased line polynomials in its group:
$$\bar{s}_{e_h}(x) = \sum_{\substack{\ell \in \mathbb{Z}_{p\tau} \setminus \{e_1, \ldots, e_t\} \\
\ell \equiv e_h \pmod \tau}} \bar{s}_\ell(x).$$ -/
theorem unique_slopeLinePoly_of_distinct_groups [CommRing F] [CharP F 2]
    {p τ k r t : ℕ} [NeZero (p * τ)] {g : F[X]} {s : Fin (k + r) → F[X]}
    (hp : 0 < p) (hτ : 0 < τ) (hs : ∀ j : Fin (k + r), MemColumnPolyCode p τ g (s j))
    (i : ZMod (p * τ)) (e : Fin t → ZMod (p * τ))
    (hdistinct : ∀ h₁ h₂ : Fin t, h₁ ≠ h₂ → (e h₁).val % τ ≠ (e h₂).val % τ)
    (h : Fin t) :
    slopeLinePoly p τ k r s i (e h) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : ZMod (p * τ) ↦
          ℓ.val % τ = (e h).val % τ ∧ ∀ h' : Fin t, ℓ ≠ e h'),
        slopeLinePoly p τ k r s i ℓ := by
  have hμ : (e h).val % τ < τ := Nat.mod_lt _ hτ
  have hsum := sum_slopeLinePoly_filter_mod_eq_zero hp hμ hs i
  have hfilt :
      Finset.univ.filter (fun ℓ : ZMod (p * τ) ↦ ℓ.val % τ = (e h).val % τ) =
        insert (e h)
          (Finset.univ.filter (fun ℓ : ZMod (p * τ) ↦
            ℓ.val % τ = (e h).val % τ ∧ ∀ h' : Fin t, ℓ ≠ e h')) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hmod
      by_cases hne : ℓ = e h
      · exact Or.inl hne
      · refine Or.inr ⟨hmod, fun h' heq ↦ ?_⟩
        by_cases hh' : h' = h
        · exact hne (hh' ▸ heq)
        · exact hdistinct h' h hh' (heq ▸ hmod)
    · rintro (rfl | ⟨hmod, _⟩)
      · rfl
      · exact hmod
  have hnotMem :
      e h ∉ Finset.univ.filter (fun ℓ : ZMod (p * τ) ↦
        ℓ.val % τ = (e h).val % τ ∧ ∀ h' : Fin t, ℓ ≠ e h') := by
    rw [Finset.mem_filter]
    rintro ⟨_, _, hall⟩
    exact hall h rfl
  rw [hfilt, Finset.sum_insert hnotMem] at hsum
  exact CharTwo.add_eq_zero.mp hsum

/-! ## Section IV.B.3: Index Sets $\mathcal{I}$ and $\bar{\mathcal{I}}$ and Cardinality Bound -/

/-- The set $\mathcal{I}$ of parity row indices $\ell \in \{0, 1, \ldots, r - 1\}$ for which
$p \mid (i - \ell)$ (Section IV.B, lines 1102–1104). -/
def slopeBadOffsets (p r : ℕ) (i : ℤ) : Finset ℕ :=
  (Finset.range r).filter fun (ℓ : ℕ) ↦ (p : ℤ) ∣ (i - (ℓ : ℤ))

theorem slopeBadOffsets_def (p r : ℕ) (i : ℤ) :
    slopeBadOffsets p r i = (Finset.range r).filter fun (ℓ : ℕ) ↦ (p : ℤ) ∣ (i - (ℓ : ℤ)) := by
  rfl

@[simp]
theorem mem_slopeBadOffsets {p r ℓ : ℕ} {i : ℤ} :
    ℓ ∈ slopeBadOffsets p r i ↔ ℓ < r ∧ (p : ℤ) ∣ (i - (ℓ : ℤ)) := by
  simp [slopeBadOffsets]

/-- The set $\bar{\mathcal{I}}$ of parity row indices $\ell \in \{0, 1, \ldots, r - 1\}$ for which
$p \nmid (i - \ell)$ (Section IV.B, lines 1104–1106). -/
def slopeGoodOffsets (p r : ℕ) (i : ℤ) : Finset ℕ :=
  (Finset.range r).filter fun (ℓ : ℕ) ↦ ¬ ((p : ℤ) ∣ (i - (ℓ : ℤ)))

theorem slopeGoodOffsets_def (p r : ℕ) (i : ℤ) :
    slopeGoodOffsets p r i =
      (Finset.range r).filter fun (ℓ : ℕ) ↦ ¬ ((p : ℤ) ∣ (i - (ℓ : ℤ))) := by
  rfl

@[simp]
theorem mem_slopeGoodOffsets {p r ℓ : ℕ} {i : ℤ} :
    ℓ ∈ slopeGoodOffsets p r i ↔ ℓ < r ∧ ¬ ((p : ℤ) ∣ (i - (ℓ : ℤ))) := by
  simp [slopeGoodOffsets]

theorem card_slopeBadOffsets_add_card_slopeGoodOffsets (p r : ℕ) (i : ℤ) :
    (slopeBadOffsets p r i).card + (slopeGoodOffsets p r i).card = r := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range r)
    (p := fun (ℓ : ℕ) ↦ (p : ℤ) ∣ (i - (ℓ : ℤ)))
  simpa [slopeBadOffsets, slopeGoodOffsets] using h

/-- At most $\lceil r / p \rceil = (r + p - 1) / p$ offsets $\ell \in \{0, \ldots, r - 1\}$ satisfy
$p \mid (i - \ell)$. -/
theorem card_slopeBadOffsets_le {p : ℕ} (hp : 0 < p) (r : ℕ) (i : ℤ) :
    (slopeBadOffsets p r i).card ≤ (r + p - 1) / p := by
  have : NeZero p := ⟨hp.ne'⟩
  have hle :
      (slopeBadOffsets p r i).card ≤ (Finset.range ((r + p - 1) / p)).card := by
    refine Finset.card_le_card_of_injOn (fun ℓ ↦ ℓ / p) ?_ ?_
    · intro ℓ hℓ
      rw [Finset.mem_coe, mem_slopeBadOffsets] at hℓ
      rw [Finset.mem_coe, Finset.mem_range, Nat.div_lt_iff_lt_mul hp]
      have hdiv := Nat.div_add_mod (r + p - 1) p
      have hrem : (r + p - 1) % p < p := Nat.mod_lt _ hp
      have hcomm : p * ((r + p - 1) / p) = ((r + p - 1) / p) * p := mul_comm _ _
      omega
    · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hdiv_eq
      dsimp only at hdiv_eq
      rw [Finset.mem_coe, mem_slopeBadOffsets] at hℓ₁ hℓ₂
      have hdvd : (p : ℤ) ∣ ((ℓ₂ : ℤ) - (ℓ₁ : ℤ)) := by
        have hsub := dvd_sub hℓ₁.2 hℓ₂.2
        have hring : (i - (ℓ₁ : ℤ)) - (i - (ℓ₂ : ℤ)) = (ℓ₂ : ℤ) - (ℓ₁ : ℤ) := by ring
        rwa [hring] at hsub
      have hmod_eq : ℓ₁ % p = ℓ₂ % p := by
        rcases hdvd with ⟨k, hk⟩
        have hcast := congr_arg (Int.cast : ℤ → ZMod p) hk
        simp only [Int.cast_sub, Int.cast_natCast, Int.cast_mul, ZMod.natCast_self,
          zero_mul, sub_eq_zero] at hcast
        have hval := congr_arg ZMod.val hcast.symm
        simpa [ZMod.val_natCast] using hval
      calc ℓ₁ = p * (ℓ₁ / p) + ℓ₁ % p := (Nat.div_add_mod ℓ₁ p).symm
        _ = p * (ℓ₂ / p) + ℓ₂ % p := by rw [hdiv_eq, hmod_eq]
        _ = ℓ₂ := Nat.div_add_mod ℓ₂ p
  simpa using hle

/-- **Cardinality lower bound for $\bar{\mathcal{I}}$** (Section IV.B, line 1107):
$$|\bar{\mathcal{I}}| \ge r - \left\lceil \frac{r}{p} \right\rceil.$$ -/
theorem card_slopeGoodOffsets_ge {p : ℕ} (hp : 0 < p) (r : ℕ) (i : ℤ) :
    r ≤ (slopeGoodOffsets p r i).card + (r + p - 1) / p := by
  have hsum := card_slopeBadOffsets_add_card_slopeGoodOffsets p r i
  have hbad := card_slopeBadOffsets_le hp r i
  omega

/-! ## Section IV.B.4: Shifted-Sum Identities Eqs. (17)–(18) -/

/-- **Equation (17)** (`\label{eq:slope-i}`, Section IV.B, lines 1166–1170 and 1196–1198):
If $w$ is the multiplicative inverse of $-g \equiv p\tau - g \pmod{p\tau}$ in a commutative ring,
then $g w + 1 = 0$. -/
theorem mul_neg_inv_add_one_eq_zero {R : Type*} [CommRing R] {g w : R} (hw : w * (-g) = 1) :
    g * w + 1 = 0 := by
  calc g * w + 1 = -(w * (-g)) + 1 := by ring
    _ = -1 + 1 := by rw [hw]
    _ = 0 := by ring

/-- Specialized form of Equation (17) (`\label{eq:slope-i}`, lines 1196–1198) for $g = i - u$:
if $w \cdot (-(i - u)) = 1$, then $(i - u) w + 1 = 0$ and $i w + 1 = u w$. -/
theorem slope_diff_mul_neg_inv_add_one_eq_zero {R : Type*} [CommRing R] {i u w : R}
    (hw : w * (-(i - u)) = 1) :
    (i - u) * w + 1 = 0 ∧ i * w + 1 = u * w := by
  have h1 : (i - u) * w + 1 = 0 := mul_neg_inv_add_one_eq_zero hw
  refine ⟨h1, ?_⟩
  calc i * w + 1 = ((i - u) * w + 1) + u * w := by ring
    _ = 0 + u * w := by rw [h1]
    _ = u * w := zero_add _

/-- Key cyclic coefficient formula for the shifted line-polynomial sum
$\sum_{\ell \in \mathbb{Z}_{p\tau}} x^{(\ell w) \bmod p\tau} \bar{s}_\ell(x)$ in the proof of
Theorem 7 (lines 1173–1204): when $(i - u) w + 1 = 0$ in $\mathbb{Z}_{p\tau}$, its $a$-th cyclic
coefficient is the toroidal slope-$u$ sum starting at $\ell_0 = a (u - i)$. -/
theorem cyclicCoeff_shifted_sum_slopeLinePoly [CommRing F]
    {p τ k r : ℕ} [NeZero (p * τ)] (s : Fin (k + r) → F[X])
    (i u w : ZMod (p * τ)) (hw : (i - u) * w + 1 = 0) (a : ZMod (p * τ)) :
    cyclicCoeff (p * τ)
        (∑ ℓ : ZMod (p * τ), X ^ (ℓ * w).val * slopeLinePoly p τ k r s i ℓ) a =
      ∑ j : Fin (k + r),
        (s j).coeff (a * (u - i) - u * (j : ZMod (p * τ))).val := by
  rw [cyclicCoeff_finset_sum]
  have hexpand :
      (∑ ℓ : ZMod (p * τ),
        cyclicCoeff (p * τ) (X ^ (ℓ * w).val * slopeLinePoly p τ k r s i ℓ) a) =
      ∑ ℓ : ZMod (p * τ), ∑ j : Fin (k + r),
        if ℓ * w + (j : ZMod (p * τ)) = a then
          (s j).coeff (ℓ - i * (j : ZMod (p * τ))).val
        else 0 := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    unfold slopeLinePoly
    rw [Finset.mul_sum, cyclicCoeff_finset_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul :
        (X : F[X]) ^ (ℓ * w).val *
            (C ((s j).coeff (ℓ - i * (j : ZMod (p * τ))).val) * X ^ (j : ℕ)) =
          C ((s j).coeff (ℓ - i * (j : ZMod (p * τ))).val) *
            X ^ ((ℓ * w).val + (j : ℕ)) := by
      rw [← mul_assoc, X_pow_mul, mul_assoc, ← pow_add]
    rw [hmul, cyclicCoeff_C_mul_X_pow]
    congr 1
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
  rw [hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let ℓ₀ : ZMod (p * τ) := (a - (j : ZMod (p * τ))) * (u - i)
  rw [Finset.sum_eq_single ℓ₀]
  · have hhit : ℓ₀ * w + (j : ZMod (p * τ)) = a := by
      dsimp [ℓ₀]
      calc (a - (j : ZMod (p * τ))) * (u - i) * w + (j : ZMod (p * τ))
          = a - (a - (j : ZMod (p * τ))) * ((i - u) * w + 1) := by ring
        _ = a - (a - (j : ZMod (p * τ))) * 0 := by rw [hw]
        _ = a := by ring
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hhit)]
    congr 2
    dsimp [ℓ₀]
    ring
  · intro ℓ _ hne
    refine ite_eq_right_iff.mpr fun h ↦ False.elim (hne ?_)
    dsimp [ℓ₀]
    calc ℓ = ℓ * ((i - u) * w + 1) + (ℓ * w + (j : ZMod (p * τ)) - a) * (u - i) +
            (a - (j : ZMod (p * τ))) * (u - i) := by ring
      _ = ℓ * 0 + (a - a) * (u - i) + (a - (j : ZMod (p * τ))) * (u - i) := by rw [hw, h]
      _ = (a - (j : ZMod (p * τ))) * (u - i) := by ring
  · intro habs
    exact False.elim (habs (Finset.mem_univ _))

/-- **Equation (18) (`\label{eq:rec-key}`, Section IV.B, lines 1173–1204)**:
For any codeword $s = (s_0(x), \ldots, s_{k+r-1}(x))$ of $\textsf{GEBR}(p, \tau, k, r, q, g(x))$,
any parity row $u \in \{0, 1, \ldots, r - 1\}$, and any $w \in \mathbb{Z}_{p\tau}$ satisfying
$(i - u) w + 1 = 0$ in $\mathbb{Z}_{p\tau}$ (i.e. $w \equiv (p\tau - (i - u))^{-1} \pmod{p\tau}$),
$$\sum_{\ell=0}^{p\tau - 1} x^{(\ell w) \bmod p\tau} \bar{s}_\ell(x)
  \equiv 0 \pmod{1 + x^{p\tau}}.$$
-/
theorem gebr_shifted_sum_slopeLinePoly_dvd [CommRing F] [CharP F 2]
    {p τ k r : ℕ} [NeZero (p * τ)] {g : F[X]} {s : Fin (k + r) → F[X]}
    (hs : IsGEBRCodeword p τ k r g s) (u : Fin r) (i w : ZMod (p * τ))
    (hw : (i - (u : ZMod (p * τ))) * w + 1 = 0) :
    1 + X ^ (p * τ) ∣
      ∑ ℓ : ZMod (p * τ), X ^ (ℓ * w).val * slopeLinePoly p τ k r s i ℓ := by
  rw [one_add_X_pow_dvd_iff_forall_cyclicCoeff_eq_zero]
  intro a
  rw [cyclicCoeff_shifted_sum_slopeLinePoly s i (u : ZMod (p * τ)) w hw a]
  simpa [Nat.cast_mul] using
    gebr_toroidal_slope_sum_eq_zero hs u (a * ((u : ZMod (p * τ)) - i))

/-- If $0 < \tau$ and $(1 + x^\tau) f(x) = 0$ in $F[x]$, then $f(x) = 0$. -/
private theorem eq_zero_of_one_add_X_pow_mul_eq_zero [CommRing F] {τ : ℕ} (hτ : 0 < τ)
    {f : F[X]} (h : (1 + X ^ τ) * f = 0) :
    f = 0 := by
  have hshift : ∀ m k : ℕ, f.coeff m = (-1 : F) ^ k * f.coeff (m + k * τ) := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih]
      have h0 : ((1 + X ^ τ) * f).coeff (m + k * τ + τ) = 0 := by rw [h, coeff_zero]
      rw [add_mul, one_mul, coeff_add, X_pow_mul, coeff_mul_X_pow',
        ite_eq_left_iff.mpr fun hle ↦ False.elim (hle (Nat.le_add_left τ (m + k * τ))),
        Nat.add_sub_cancel] at h0
      have heq : f.coeff (m + k * τ) = -f.coeff (m + k * τ + τ) := eq_neg_of_add_eq_zero_right h0
      rw [heq, Nat.add_mul, one_mul, ← add_assoc, pow_succ]
      ring
  ext m
  rw [coeff_zero, hshift m (f.natDegree + 1),
    coeff_eq_zero_of_natDegree_lt (by nlinarith), mul_zero]

/-- Characterization of divisibility by $\Phi_{p,\tau}(x) = 1 + x^\tau + \cdots + x^{(p-1)\tau}$
in characteristic $2$: for $0 < \tau$, $\Phi_{p,\tau}(x) \mid f(x)$ if and only if
$\mathrm{cyclicCoeff}_{p\tau}(f, \ell)$ is periodic with period $\tau$. -/
theorem geomSumPoly_dvd_iff_forall_cyclicCoeff_sub_tau_eq [CommRing F] [CharP F 2]
    {p τ : ℕ} (hτ : 0 < τ) [NeZero (p * τ)] (f : F[X]) :
    geomSumPoly F p τ ∣ f ↔
      ∀ ℓ : ZMod (p * τ),
        cyclicCoeff (p * τ) f (ℓ - (τ : ZMod (p * τ))) = cyclicCoeff (p * τ) f ℓ := by
  have h1 :
      geomSumPoly F p τ ∣ f ↔ 1 + X ^ (p * τ) ∣ (1 + X ^ τ) * f := by
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨q, ?_⟩
      rw [← mul_assoc, one_add_X_pow_mul_geomSumPoly]
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [← one_add_X_pow_mul_geomSumPoly (F := F) p τ, mul_assoc] at hq
      have hsub : (1 + X ^ τ) * (f - geomSumPoly F p τ * q) = 0 := by
        rw [mul_sub, hq, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_one_add_X_pow_mul_eq_zero hτ hsub)
  rw [h1, one_add_X_pow_dvd_iff_forall_cyclicCoeff_eq_zero]
  refine forall_congr' fun ℓ ↦ ?_
  rw [add_mul, one_mul, cyclicCoeff_add, cyclicCoeff_X_pow_mul, add_comm, CharTwo.add_eq_zero]

/-- Any polynomial $f(x)$ of degree strictly less than $(p - 1)\tau$ that is divisible by
$\Phi_{p,\tau}(x) = 1 + x^\tau + \cdots + x^{(p-1)\tau}$ must be the zero polynomial
(Section IV.B, lines 1259–1264). -/
theorem eq_zero_of_geomSumPoly_dvd_of_degree_lt [CommRing F] [CharP F 2]
    {p τ : ℕ} (hp : 0 < p) (hτ : 0 < τ) {f : F[X]}
    (hdvd : geomSumPoly F p τ ∣ f)
    (hdeg : f.degree < (((p - 1) * τ : ℕ) : WithBot ℕ)) :
    f = 0 := by
  rcases hdvd with ⟨q, hq⟩
  have h1 : (1 + X ^ τ) * f = (1 + X ^ (p * τ)) * q := by
    rw [hq, ← mul_assoc, one_add_X_pow_mul_geomSumPoly]
  have hdvd_mul : 1 + X ^ (p * τ) ∣ (1 + X ^ τ) * f := ⟨q, h1⟩
  have hdeg_mul : ((1 + X ^ τ) * f).degree < ((p * τ : ℕ) : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro d hd
    have hd1 : (p - 1) * τ ≤ d :=
      le_trans (Nat.mul_le_mul_right τ (Nat.sub_le p 1)) hd
    have hd2 : (p - 1) * τ + τ ≤ d := by
      have hp1 : (p - 1) * τ + τ = p * τ := by
        calc (p - 1) * τ + τ = (p - 1 + 1) * τ := by ring
          _ = p * τ := by congr 1; omega
      omega
    rw [add_mul, one_mul, coeff_add, X_pow_mul, coeff_mul_X_pow']
    have hf1 : f.coeff d = 0 :=
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr hd1))
    have hf2 : f.coeff (d - τ) = 0 :=
      coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr (Nat.le_sub_of_add_le hd2)))
    rw [hf1, zero_add]
    split_ifs
    · exact hf2
    · rfl
  have : NeZero (p * τ) := ⟨(Nat.mul_pos hp hτ).ne'⟩
  have hmul_zero : (1 + X ^ τ) * f = 0 := by
    ext m
    rw [coeff_zero]
    by_cases hm : m < p * τ
    · have hcyc := cyclicCoeff_eq_zero_of_one_add_X_pow_dvd hdvd_mul (m : ZMod (p * τ))
      rw [cyclicCoeff_of_degree_lt hdeg_mul, ZMod.val_natCast_of_lt hm] at hcyc
      exact hcyc
    · exact coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hdeg_mul (WithBot.coe_le_coe.mpr (le_of_not_gt hm)))
  exact eq_zero_of_one_add_X_pow_mul_eq_zero hτ hmul_zero

/-- Degree upper bound $\mathrm{natDegree}(\Phi_{p,\tau}(x)) \le (p - 1)\tau$. -/
theorem natDegree_geomSumPoly_le [Semiring F] (p τ : ℕ) :
    (geomSumPoly F p τ).natDegree ≤ (p - 1) * τ := by
  rw [geomSumPoly_def]
  refine le_trans (natDegree_sum_le (Finset.range p) (fun ℓ ↦ (X : F[X]) ^ (ℓ * τ))) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun ℓ hℓ ↦ ?_⟩
  rw [Finset.mem_range] at hℓ
  refine le_trans (natDegree_X_pow_le (ℓ * τ)) ?_
  exact Nat.mul_le_mul_right τ (Nat.le_sub_one_of_lt hℓ)

/-- **Shifted-sum identity for GBR codes** (Section IV.B, Theorem 8, lines 1275–1298):
For any codeword $s = (s_0(x), \ldots, s_{k+r-1}(x))$ of $\textsf{GBR}(p, \tau, k, r, q, 1)$
(with parity-check polynomial $\Phi_{p,\tau}(x) = 1 + x^\tau + \cdots + x^{(p-1)\tau}$), any parity
row $u \in \{0, 1, \ldots, r - 1\}$, and any $w \in \mathbb{Z}_{p\tau}$ satisfying
$(i - u) w + 1 = 0$ in $\mathbb{Z}_{p\tau}$,
$$\Phi_{p,\tau}(x) \;\Big|\;
  \sum_{\ell=0}^{p\tau - 1} x^{(\ell w) \bmod p\tau} \bar{s}_\ell(x).$$ -/
theorem gbr_shifted_sum_slopeLinePoly_dvd [CommRing F] [CharP F 2]
    {p τ k r : ℕ} (hτ : 0 < τ) [NeZero (p * τ)]
    {s : Fin (k + r) → F[X]} (hs : IsGBRCodeword k r (geomSumPoly F p τ) s)
    (u : Fin r) (i w : ZMod (p * τ)) (hw : (i - (u : ZMod (p * τ))) * w + 1 = 0) :
    geomSumPoly F p τ ∣
      ∑ ℓ : ZMod (p * τ), X ^ (ℓ * w).val * slopeLinePoly p τ k r s i ℓ := by
  rw [isGBRCodeword_iff] at hs
  rw [geomSumPoly_dvd_iff_forall_cyclicCoeff_sub_tau_eq hτ]
  have hdeg_lt : ∀ j : Fin (k + r), (s j).degree < ((p * τ : ℕ) : WithBot ℕ) := by
    intro j
    refine lt_of_lt_of_le (hs.1 j) (WithBot.coe_le_coe.mpr ?_)
    refine le_trans (natDegree_geomSumPoly_le p τ) ?_
    exact Nat.mul_le_mul_right τ (Nat.sub_le p 1)
  let P_u : F[X] := ∑ j : Fin (k + r), X ^ ((u : ℕ) * (j : ℕ)) * s j
  have hPu_per :
      ∀ ℓ₀ : ZMod (p * τ),
        cyclicCoeff (p * τ) P_u (ℓ₀ - (τ : ZMod (p * τ))) = cyclicCoeff (p * τ) P_u ℓ₀ :=
    (geomSumPoly_dvd_iff_forall_cyclicCoeff_sub_tau_eq hτ P_u).mp (hs.2 u)
  have hPu_mult :
      ∀ (n : ℕ) (ℓ₀ : ZMod (p * τ)),
        cyclicCoeff (p * τ) P_u (ℓ₀ - (n : ZMod (p * τ)) * (τ : ZMod (p * τ))) =
          cyclicCoeff (p * τ) P_u ℓ₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro ℓ₀
      have hstep :
          ℓ₀ - ((n + 1 : ℕ) : ZMod (p * τ)) * (τ : ZMod (p * τ)) =
            (ℓ₀ - (n : ZMod (p * τ)) * (τ : ZMod (p * τ))) - (τ : ZMod (p * τ)) := by
        push_cast
        ring
      rw [hstep, hPu_per, ih]
  have hPu_eval :
      ∀ ℓ₀ : ZMod (p * τ),
        (∑ j : Fin (k + r),
          (s j).coeff (ℓ₀ - (u : ZMod (p * τ)) * (j : ZMod (p * τ))).val) =
        cyclicCoeff (p * τ) P_u ℓ₀ := by
    intro ℓ₀
    dsimp [P_u]
    rw [cyclicCoeff_finset_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cyclicCoeff_X_pow_mul_of_degree_lt (hdeg_lt j), Nat.cast_mul]
  intro a
  rw [cyclicCoeff_shifted_sum_slopeLinePoly s i (u : ZMod (p * τ)) w hw,
    cyclicCoeff_shifted_sum_slopeLinePoly s i (u : ZMod (p * τ)) w hw,
    hPu_eval, hPu_eval]
  have hshift :
      (a - (τ : ZMod (p * τ))) * ((u : ZMod (p * τ)) - i) =
        a * ((u : ZMod (p * τ)) - i) -
          ((((u : ZMod (p * τ)) - i).val : ℕ) : ZMod (p * τ)) * (τ : ZMod (p * τ)) := by
    rw [ZMod.natCast_zmod_val]
    ring
  rw [hshift, hPu_mult]

/-! ## Section IV.B.5: Recovery Matrix Definitions and Cramér-Adjugate Helpers -/

/-- General Cramér-adjugate divisibility lemma: if $\det(M)$ is coprime to $f$ in a commutative
ring $R$ and $f$ divides every entry of $M u$, then $f$ divides every entry of $u$. -/
theorem dvd_of_isCoprime_det_of_dvd_mulVec {R : Type*} [CommRing R] {t : ℕ}
    {M : Matrix (Fin t) (Fin t) R} {f : R} {u : Fin t → R}
    (hcop : IsCoprime M.det f) (hdvd : ∀ a : Fin t, f ∣ M.mulVec u a) (h : Fin t) :
    f ∣ u h := by
  have hdet_dvd : f ∣ M.det * u h := by
    have hadj : M.det * u h = ∑ a : Fin t, M.adjugate h a * M.mulVec u a := by
      have h1 := congr_fun (congr_arg (fun A : Matrix (Fin t) (Fin t) R ↦ A.mulVec u)
        (Matrix.adjugate_mul M)) h
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at h1
      exact h1.symm
    rw [hadj]
    refine Finset.dvd_sum fun a _ ↦ dvd_mul_of_dvd_right (hdvd a) _
  rcases hcop with ⟨c₁, c₂, hc⟩
  have hu : u h = c₁ * (M.det * u h) + c₂ * u h * f := by
    calc u h = (c₁ * M.det + c₂ * f) * u h := by rw [hc, one_mul]
      _ = c₁ * (M.det * u h) + c₂ * u h * f := by ring
  rw [hu]
  exact dvd_add (dvd_mul_of_dvd_right hdet_dvd c₁) (dvd_mul_left f (c₂ * u h))

/-- The $t \times t$ GEBR line-recovery matrix $\mathbf{G}_{t \times t}$ ($t = \eta + m$) from
Equation (14) (`\label{eq:thm-rec}`, Theorem 7, Section IV.B, lines 1124–1135), whose top $\eta$
rows are the group indicator vectors $\mathbf{v}_0, \ldots, \mathbf{v}_{\eta-1}$ for groups
$\theta_0, \ldots, \theta_{\eta-1}$ and whose bottom $m = |\bar{\mathcal{I}}|$ rows have $(s, h)$
entry $x^{(e_h w_s) \bmod p\tau}$. -/
noncomputable def gebrLineRecoveryMatrix (F : Type*) [Semiring F] {p τ η m : ℕ}
    (e : Fin (η + m) → ZMod (p * τ)) (θ : Fin η → ℕ) (w : Fin m → ZMod (p * τ)) :
    Matrix (Fin (η + m)) (Fin (η + m)) F[X] :=
  Matrix.of <| Fin.addCases
    (fun (g : Fin η) (h : Fin (η + m)) ↦ if (e h).val % τ = θ g then (1 : F[X]) else 0)
    (fun (s : Fin m) (h : Fin (η + m)) ↦ (X : F[X]) ^ (e h * w s).val)

theorem gebrLineRecoveryMatrix_def (F : Type*) [Semiring F] {p τ η m : ℕ}
    (e : Fin (η + m) → ZMod (p * τ)) (θ : Fin η → ℕ) (w : Fin m → ZMod (p * τ)) :
    gebrLineRecoveryMatrix F e θ w =
      Matrix.of (Fin.addCases
        (fun (g : Fin η) (h : Fin (η + m)) ↦ if (e h).val % τ = θ g then (1 : F[X]) else 0)
        (fun (s : Fin m) (h : Fin (η + m)) ↦ (X : F[X]) ^ (e h * w s).val)) := by
  rfl

@[simp]
theorem gebrLineRecoveryMatrix_castAdd [Semiring F] {p τ η m : ℕ}
    (e : Fin (η + m) → ZMod (p * τ)) (θ : Fin η → ℕ) (w : Fin m → ZMod (p * τ))
    (g : Fin η) (h : Fin (η + m)) :
    gebrLineRecoveryMatrix F e θ w (Fin.castAdd m g) h =
      if (e h).val % τ = θ g then (1 : F[X]) else 0 := by
  simp [gebrLineRecoveryMatrix]

@[simp]
theorem gebrLineRecoveryMatrix_natAdd [Semiring F] {p τ η m : ℕ}
    (e : Fin (η + m) → ZMod (p * τ)) (θ : Fin η → ℕ) (w : Fin m → ZMod (p * τ))
    (s : Fin m) (h : Fin (η + m)) :
    gebrLineRecoveryMatrix F e θ w (Fin.natAdd η s) h =
      (X : F[X]) ^ (e h * w s).val := by
  simp [gebrLineRecoveryMatrix]

/-- The $t \times t$ GBR line-recovery matrix from Theorem 8 (`\label{thm:reco-tau2}`,
Section IV.B, lines 1285–1293), whose $(s, h)$ entry is $x^{(e_h w_s) \bmod p\tau}$. -/
noncomputable def gbrLineRecoveryMatrix (F : Type*) [Semiring F] {p τ t : ℕ}
    (e w : Fin t → ZMod (p * τ)) :
    Matrix (Fin t) (Fin t) F[X] :=
  Matrix.of fun s h ↦ (X : F[X]) ^ (e h * w s).val

theorem gbrLineRecoveryMatrix_def (F : Type*) [Semiring F] {p τ t : ℕ}
    (e w : Fin t → ZMod (p * τ)) :
    gbrLineRecoveryMatrix F e w = Matrix.of fun s h ↦ (X : F[X]) ^ (e h * w s).val := by
  rfl

@[simp]
theorem gbrLineRecoveryMatrix_apply [Semiring F] {p τ t : ℕ}
    (e w : Fin t → ZMod (p * τ)) (s h : Fin t) :
    gbrLineRecoveryMatrix F e w s h = (X : F[X]) ^ (e h * w s).val := by
  rfl

/-- Summing a function supported on an injective erased-index image over the erased indices equals
summing it over the entire ambient type. -/
theorem sum_erased_eq_sum_univ_of_eq_outside {M : Type*} [AddCommMonoid M]
    {α : Type*} [Fintype α] {t : ℕ}
    (e : Fin t → α) (he : Function.Injective e) (f : α → M)
    (houtside : ∀ ℓ : α, (∀ h : Fin t, ℓ ≠ e h) → f ℓ = 0) :
    ∑ h : Fin t, f (e h) = ∑ ℓ : α, f ℓ := by
  classical
  rw [← Finset.sum_image (f := f) (g := e) (fun _ _ _ _ h ↦ he h)]
  refine Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hnotMem ↦ ?_
  refine houtside ℓ fun h heq ↦ hnotMem ?_
  exact Finset.mem_image.mpr ⟨h, Finset.mem_univ h, heq.symm⟩

/-- An element `toPolyQuot f d` is a unit in `F[x] / (f(x))` if and only if `IsCoprime d f`. -/
theorem isUnit_toPolyQuot_iff_isCoprime [CommRing F] {f d : F[X]} :
    IsUnit (toPolyQuot f d) ↔ IsCoprime d f := by
  constructor
  · intro hu
    rcases isUnit_iff_exists_inv.mp hu with ⟨y, hy⟩
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmul : toPolyQuot f (d * u) = toPolyQuot f 1 := by
      rw [map_mul, map_one]
      simpa only [toPolyQuot_def] using hy
    rcases toPolyQuot_eq_iff.mp hmul with ⟨v, hv⟩
    refine ⟨u, -v, ?_⟩
    calc u * d + (-v) * f = d * u - f * v := by ring
      _ = d * u - (d * u - 1) := by rw [← hv]
      _ = 1 := by ring
  · rintro ⟨u, v, huv⟩
    refine isUnit_iff_exists_inv.mpr ⟨toPolyQuot f u, ?_⟩
    rw [← map_mul]
    have hdiff : f ∣ d * u - 1 := ⟨-v, by rw [← huv]; ring⟩
    exact (toPolyQuot_eq_iff.mpr hdiff).trans (map_one _)

/-- A square matrix `M` over `F[x]` becomes invertible over `F[x] / (f(x))` if and only if its
determinant is coprime to `f(x)` (`main.tex:1137`, `1294`). -/
theorem isUnit_mapMatrix_toPolyQuot_iff_isCoprime_det [CommRing F] {t : ℕ}
    {f : F[X]} {M : Matrix (Fin t) (Fin t) F[X]} :
    IsUnit ((toPolyQuot f).mapMatrix M) ↔ IsCoprime M.det f := by
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_toPolyQuot_iff_isCoprime]

/-- In characteristic $2$, if $a \equiv b \pmod m$ then $1 + x^m \mid x^a - x^b$. -/
theorem one_add_X_pow_dvd_X_pow_sub_X_pow_of_zmod_eq [CommRing F] [CharP F 2] {m a b : ℕ}
    (hab : (a : ZMod m) = (b : ZMod m)) :
    1 + (X : F[X]) ^ m ∣ X ^ a - X ^ b := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have hzab : (a : ℤ) = (b : ℤ) := by simpa using hab
    have heq : a = b := Int.ofNat.inj hzab
    subst heq
    rw [sub_self]
    exact dvd_zero _
  · have hmod : a ≡ b [MOD m] := (ZMod.natCast_eq_natCast_iff a b m).mp hab
    have hdvd_pow : ∀ {u v : ℕ}, u ≤ v → m ∣ v - u →
        1 + (X : F[X]) ^ m ∣ X ^ v - X ^ u := by
      intro u v huv ⟨k, hk⟩
      have hv : v = u + m * k := by omega
      rw [hv, pow_add, pow_mul, CharTwo.sub_eq_add]
      have hfact : (X : F[X]) ^ u * (X ^ m) ^ k + X ^ u = X ^ u * ((X ^ m) ^ k - 1) := by
        rw [CharTwo.sub_eq_add]; ring
      rw [hfact, show 1 + (X : F[X]) ^ m = X ^ m - 1 by rw [CharTwo.sub_eq_add, add_comm]]
      exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one _ k) _
    rcases le_total a b with hle | hle
    · have h1 := hdvd_pow hle ((Nat.modEq_iff_dvd' hle).mp hmod)
      rw [CharTwo.sub_eq_add ((X : F[X]) ^ b) (X ^ a), add_comm ((X : F[X]) ^ b) (X ^ a)] at h1
      rwa [CharTwo.sub_eq_add]
    · exact hdvd_pow hle ((Nat.modEq_iff_dvd' hle).mp hmod.symm)

/-- Replacing modular exponents `(e h * w s).val` in `gebrLineRecoveryMatrix` with unreduced integer
exponents `eNat h * wNat s` leaves the matrix over `F[x] / (\Phi_{p,\tau}(x))` unchanged
(`main.tex:1129-1133`, `1138-1139`). -/
theorem toPolyQuot_geomSumPoly_mapMatrix_eq_unreduced [CommRing F] [CharP F 2]
    {p τ η m : ℕ} [NeZero (p * τ)] (e : Fin (η + m) → ZMod (p * τ)) (θ : Fin η → ℕ)
    (w : Fin m → ZMod (p * τ)) (eNat : Fin (η + m) → ℕ) (wNat : Fin m → ℕ)
    (he : ∀ h, (eNat h : ZMod (p * τ)) = e h) (hw : ∀ s, (wNat s : ZMod (p * τ)) = w s) :
    (toPolyQuot (geomSumPoly F p τ)).mapMatrix
        (Matrix.of <| Fin.addCases
          (fun (g : Fin η) (h : Fin (η + m)) ↦ if (e h).val % τ = θ g then (1 : F[X]) else 0)
          (fun (s : Fin m) (h : Fin (η + m)) ↦ (X : F[X]) ^ (eNat h * wNat s))) =
      (toPolyQuot (geomSumPoly F p τ)).mapMatrix (gebrLineRecoveryMatrix F e θ w) := by
  ext r c
  refine Fin.addCases (fun g ↦ ?_) (fun s ↦ ?_) r
  · simp [gebrLineRecoveryMatrix_castAdd]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      gebrLineRecoveryMatrix_natAdd, Fin.addCases_right]
    refine toPolyQuot_eq_iff.mpr (dvd_trans ⟨1 + X ^ τ, ?_⟩
      (one_add_X_pow_dvd_X_pow_sub_X_pow_of_zmod_eq (F := F) (m := p * τ) ?_))
    · rw [mul_comm (geomSumPoly F p τ) (1 + X ^ τ), one_add_X_pow_mul_geomSumPoly]
    · rw [Nat.cast_mul, he c, hw s, ZMod.natCast_zmod_val]

/-- Replacing modular exponents `(e h * w s).val` in `gbrLineRecoveryMatrix` with unreduced integer
exponents `eNat h * wNat s` leaves the matrix over `F[x] / (\Phi_{p,\tau}(x))` unchanged
(`main.tex:1286-1296`). -/
theorem toPolyQuot_geomSumPoly_mapMatrix_gbr_eq_unreduced [CommRing F] [CharP F 2]
    {p τ t : ℕ} [NeZero (p * τ)] (e w : Fin t → ZMod (p * τ)) (eNat wNat : Fin t → ℕ)
    (he : ∀ h, (eNat h : ZMod (p * τ)) = e h) (hw : ∀ s, (wNat s : ZMod (p * τ)) = w s) :
    (toPolyQuot (geomSumPoly F p τ)).mapMatrix
        (Matrix.of fun s h ↦ (X : F[X]) ^ (eNat h * wNat s)) =
      (toPolyQuot (geomSumPoly F p τ)).mapMatrix (gbrLineRecoveryMatrix F e w) := by
  ext s h
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    gbrLineRecoveryMatrix_apply]
  refine toPolyQuot_eq_iff.mpr (dvd_trans ⟨1 + X ^ τ, ?_⟩
    (one_add_X_pow_dvd_X_pow_sub_X_pow_of_zmod_eq (F := F) (m := p * τ) ?_))
  · rw [mul_comm (geomSumPoly F p τ) (1 + X ^ τ), one_add_X_pow_mul_geomSumPoly]
  · rw [Nat.cast_mul, he h, hw s, ZMod.natCast_zmod_val]

end Papers.arxiv_2209_05640

end
