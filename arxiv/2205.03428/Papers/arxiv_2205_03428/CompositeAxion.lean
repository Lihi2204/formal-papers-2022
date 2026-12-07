module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessandro Podo and Filippo Revello, "Integer solutions to the anomaly equations for a class of
chiral gauge theories", arXiv:2205.03428 (v3), https://arxiv.org/abs/2205.03428. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03428.ConcreteReps
public import Papers.arxiv_2205_03428.AdjointRep
public import Papers.arxiv_2205_03428.TwoFlavor
public import Papers.arxiv_2205_03428.ThreeFlavor

/-!
# Composite QCD Axion Models and Peccei--Quinn Violating Operators

Formalizes Section 5 (`\label{sec:composite_axions}`, lines 479–680) of Podo and Revello
(`arXiv:2205.03428v3`), under standard Lean axioms (see `GeneralQuality.lean` for general
`ν ≥ 3` generic operator neutrality `\label{eq:ng}`–`\label{eq:clm2}` and constructive maximal
quality existence):

1. **Effective dimension & single-insertion PQ neutrality** (`\label{eq:smi}`, eq. (732)):
`nonlocalEffDim`, `nonlocalEffDim_lower_bound`,
   `nonlocalEffDim_ge_of_four_le`, `IsSingleInsertionNeutral`, `singleInsertionDim`, and
   `IsMinimalSingleInsertionDim`.
2. **Two-flavor composite axions & Table 2** (`\label{eq:PQviolating_nf2}`,
   eqs. (552)–(611)): `twoFlavor_local_pq_ratio`, `twoFlavor_local_min_dim`,
   `twoFlavor_local_min_dim_gt_six`, suboperator bounds (`twoFlavor_subop_same_flavor_excluded`,
   `twoFlavor_subop_cross_neutral_iff`, `twoFlavor_subop_single_cross_excluded`,
   `twoFlavor_subop_O1_dim_lower_bound`, `twoFlavor_nonlocal_effDim_bound`), all 11 rows of Table 2
   (`table2_all_rows_verified`), and concrete `UnitaryRep`/`ChiralMultiplet 2` realizations
   (`table2_concrete_chiral_multiplets`).
3. **Three-flavor and general `n_f` single-insertion models & Table 3** (`\label{eq:pqntr}`–
   `\label{tab:nf3}`): `general_pq_neutral_iff`, `general_pq_neutral_reduced_iff`,
   `threeFlavor_pq_neutral_iff`, Bézout parametrization (`threeFlavor_pq_bezout_sound`,
   `threeFlavor_pq_bezout_complete`), `threeFlavor_pq_dim_upper_bound`, `su5_gut_1_5bar_10_min_dim`,
   and all 7 rows of Table 3 (`table3_all_rows_verified`, `table3_concrete_reps`).

## Source correspondence

- `integers.tex`, Section 5 (`\label{sec:composite_axions}`,
  lines 479–680).
- Note on Table 2 (`\label{tab:nf2}`, line 603): row 8 (`SU(5)_GUT`, `5 ⊕ m 1`, `2(5 ⊕ m 1)`)
  prints `3 + m` and `2(3 + m)` in the `d₁, d₂` columns; the true dimensions `5 + m` and
  `2(5 + m)` are verified here. The `(k/ℓ)_min` entries `14/9`, `5/2`, and `10/9` equal
  `(Δ_PQ^max - 5)(d₂ - d₁) / (3 d₂)`, ensuring `Δ(𝒪₁) > Δ_PQ^max - 5` (`Δ(𝒪₁) ≥ Δ_PQ^max - 3`).

## Formalization Notes

- Table 2 (`\label{tab:nf2}`, lines 596–609): the printed `(k/ℓ)_min` bounds `14/9`, `5/2`, `10/9`
  give `Δ(𝒪₁) ≥ Δ_PQ^max - 3` rather than full local/nonlocal dominance; see `Errata.lean` and
  `Papers/arxiv_2205_03428/README.md` (`## Formalization Notes`, also covering Section 5.2
  eqs. (710)–(725), (744)).
-/

public section

namespace Papers.arxiv_2205_03428

open scoped BigOperators

/-! ### Private `Fin` indexing and integer divisibility helpers -/

private abbrev finCast₁ {ν : ℕ} (i : Fin (ν - 1)) : Fin ν := ⟨i.1, by omega⟩
private abbrev finCast₂ {ν : ℕ} (i : Fin (ν - 2)) : Fin ν := ⟨i.1, by omega⟩
private abbrev finCast₁₂ {ν : ℕ} (i : Fin (ν - 2)) : Fin (ν - 1) := ⟨i.1, by omega⟩
private abbrev finLast₁ {ν : ℕ} (hν : 0 < ν) : Fin ν := ⟨ν - 1, by omega⟩
private abbrev finPenult₁ {ν : ℕ} (hν : 0 < ν) : Fin ν := ⟨ν - 2, by omega⟩
private abbrev finLastSub₁ {ν : ℕ} (hν : 2 ≤ ν) : Fin (ν - 1) := ⟨ν - 2, by omega⟩

private lemma sum_fin_split_last₁ {ν : ℕ} (hν : 0 < ν) (f : Fin ν → ℤ) :
    (∑ i : Fin ν, f i) = (∑ i : Fin (ν - 1), f (finCast₁ i)) + f (finLast₁ hν) := by
  rcases Nat.exists_eq_succ_of_ne_zero hν.ne' with ⟨m, rfl⟩; rw [Fin.sum_univ_castSucc]; rfl

private lemma sum_fin_sub_split_last {ν : ℕ} (hν : 2 ≤ ν) (f : Fin (ν - 1) → ℤ) :
    (∑ i : Fin (ν - 1), f i) =
      (∑ i : Fin (ν - 2), f (finCast₁₂ i)) + f (finLastSub₁ hν) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hν; have hν_eq : ν = m + 2 := by omega
  subst hν_eq; exact Fin.sum_univ_castSucc f

private lemma int_coprime_ratio_dvd {a b x y : ℤ} (ha : 0 < a)
    (hcop : a.natAbs.Coprime b.natAbs) (heq : x * b = y * a) : a ∣ x ∧ b ∣ y := by
  have ha_eq : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha.le
  have hdvd : a.natAbs ∣ x.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp (by rw [ha_eq, heq]; exact dvd_mul_left a y)
  rcases (ha_eq ▸ Int.ofNat_dvd_left.mpr (hcop.dvd_of_dvd_mul_right hdvd)) with ⟨t, rfl⟩
  exact ⟨⟨t, rfl⟩, ⟨t, mul_left_cancel₀ ha.ne' (by linarith)⟩⟩

private lemma pos_pair_reduced_gcd {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    let g : ℤ := (Int.gcd a b : ℤ)
    0 < g ∧ g ∣ a ∧ g ∣ b ∧ 0 < a / g ∧ 0 < b / g ∧ (a / g).natAbs.Coprime (b / g).natAbs := by
  intro g; have hg_pos : 0 < g := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left b ha.ne')
  have hg_a := Int.gcd_dvd_left a b; have hg_b := Int.gcd_dvd_right a b
  have hne : Nat.gcd a.natAbs b.natAbs ≠ 0 :=
    Nat.gcd_ne_zero_left (Int.natAbs_ne_zero.mpr ha.ne')
  have hdiv : ∀ {x : ℤ}, g ∣ x → (x / g).natAbs = x.natAbs / Nat.gcd a.natAbs b.natAbs :=
    fun {x} hx ↦ Nat.eq_div_of_mul_eq_right hne
      (by have h2 := congrArg Int.natAbs (Int.mul_ediv_cancel' hx); rwa [Int.natAbs_mul] at h2)
  refine ⟨hg_pos, hg_a, hg_b, Int.ediv_pos_of_pos_of_dvd ha hg_pos.le hg_a,
    Int.ediv_pos_of_pos_of_dvd hb hg_pos.le hg_b, ?_⟩
  rw [hdiv hg_a, hdiv hg_b]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ha.ne'))

private lemma ternary_min_l1 (a b c : ℤ) (M : ℕ) (hc : c ≠ 0)
    (hok : ∀ i j : Fin (2 * M + 1), let x : ℤ := (i.1 : ℤ) - M; let y : ℤ := (j.1 : ℤ) - M
      (|x| + |y| ≤ (M : ℤ) → x * a + y * b = 0 → x = 0 ∧ y = 0) ∧
      ((x * a + y * b) % c = 0 → x * a + y * b ≠ 0 →
        (M : ℤ) < |x| + |y| + |(x * a + y * b) / c|))
    (κ : Fin 3 → ℤ) (hκ_ne : κ ≠ 0) (heq : κ 0 * a + κ 1 * b + κ 2 * c = 0) :
    3 * ((M : ℤ) + 1) ≤ 3 * (|κ 0| + |κ 1| + |κ 2|) := by
  by_contra hlt; have hsum : |κ 0| + |κ 1| + |κ 2| ≤ M := by omega
  have hb0 := abs_le.mp (by have := abs_nonneg (κ 1); have := abs_nonneg (κ 2); omega : |κ 0| ≤ M)
  have hb1 := abs_le.mp (by have := abs_nonneg (κ 0); have := abs_nonneg (κ 2); omega : |κ 1| ≤ M)
  let i₀ : Fin (2 * M + 1) := ⟨(κ 0 + M).toNat, by omega⟩
  let j₀ : Fin (2 * M + 1) := ⟨(κ 1 + M).toNat, by omega⟩
  have hi₀ : (i₀.1 : ℤ) - M = κ 0 := by
    have := Int.toNat_of_nonneg (by linarith : 0 ≤ κ 0 + M); dsimp only [i₀]; linarith
  have hj₀ : (j₀.1 : ℤ) - M = κ 1 := by
    have := Int.toNat_of_nonneg (by linarith : 0 ≤ κ 1 + M); dsimp only [j₀]; linarith
  rcases hok i₀ j₀ with ⟨h0, hnz⟩; rw [hi₀, hj₀] at h0 hnz
  by_cases hs : κ 0 * a + κ 1 * b = 0
  · obtain ⟨hk0, hk1⟩ := h0 (by have := abs_nonneg (κ 2); omega) hs
    have hk2 : κ 2 = 0 := (mul_eq_zero.mp (by linarith : κ 2 * c = 0)).resolve_right hc
    apply hκ_ne; ext r; fin_cases r <;> simp [hk0, hk1, hk2]
  · have hq : (κ 0 * a + κ 1 * b) / c = -κ 2 := by
      rw [show κ 0 * a + κ 1 * b = c * (-κ 2) from by linarith, Int.mul_ediv_cancel_left _ hc]
    have hgt := hnz (Int.emod_eq_zero_of_dvd ⟨-κ 2, by linarith⟩) hs
    rw [hq, abs_neg] at hgt; omega

/-! ### 1. Effective dimension and single-insertion PQ neutrality -/

section EffectiveDimAndNeutrality

/-- Effective scaling dimension `Δ_eff = ∑_{i=1}^N Δ_i - 4(N - 1)` (`\label{eq:smi}`, eq. (524)). -/
def nonlocalEffDim (dims : List ℤ) : ℤ := dims.sum - 4 * ((dims.length : ℤ) - 1)

@[simp, grind =]
theorem nonlocalEffDim_apply (dims : List ℤ) :
    nonlocalEffDim dims = dims.sum - 4 * ((dims.length : ℤ) - 1) := by rw [nonlocalEffDim]

/-- Lower bound `N * (Δ₀ - 4) + 4 ≤ nonlocalEffDim dims` (eq. (732)) for `dims ≠ []`. -/
theorem nonlocalEffDim_lower_bound {dims : List ℤ} {Δ₀ : ℤ}
    (hne : dims ≠ []) (hΔ : ∀ d ∈ dims, Δ₀ ≤ d) :
    (dims.length : ℤ) * (Δ₀ - 4) + 4 ≤ nonlocalEffDim dims := by
  have hsum : (dims.length : ℤ) * Δ₀ ≤ dims.sum := by
    induction dims with
    | nil => exact absurd rfl hne
    | cons x xs ih =>
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons]
      have hx := hΔ x List.mem_cons_self
      rcases xs with _ | ⟨y, ys⟩
      · simp [hx]
      · have ih' := ih (List.cons_ne_nil y ys) (fun d hd ↦ hΔ d (List.mem_cons_of_mem x hd))
        linarith
  rw [nonlocalEffDim_apply]; linarith

/-- Corollary (eq. (732)): `Δ₀ ≤ nonlocalEffDim dims` when `dims ≠ []`, `4 ≤ Δ₀`, and
`∀ d ∈ dims, Δ₀ ≤ d`. -/
theorem nonlocalEffDim_ge_of_four_le {dims : List ℤ} {Δ₀ : ℤ}
    (hne : dims ≠ []) (h4 : 4 ≤ Δ₀) (hΔ : ∀ d ∈ dims, Δ₀ ≤ d) : Δ₀ ≤ nonlocalEffDim dims := by
  have hlb := nonlocalEffDim_lower_bound hne hΔ
  have hlen : (1 : ℤ) ≤ (dims.length : ℤ) := by exact_mod_cast List.length_pos_of_ne_nil hne
  nlinarith

/-- `U(1)` gauge neutrality (`\label{eq:pqv}`, eq. (536)) of `∏_{i=1}^ν (ψ_i χ_i)^{κ_i}`. -/
def IsSingleInsertionNeutral {ν : ℕ} (p q κ : Fin ν → ℤ) : Prop :=
  ∑ i : Fin ν, κ i * (p i + q i) = 0

@[simp, grind =]
theorem isSingleInsertionNeutral_iff {ν : ℕ} (p q κ : Fin ν → ℤ) :
    IsSingleInsertionNeutral p q κ ↔ ∑ i : Fin ν, κ i * (p i + q i) = 0 := by
  rw [IsSingleInsertionNeutral]

/-- Classical scaling dimension `Δ_s(κ) = 3 ∑_{i=1}^ν |κ_i|` (`\label{eq:mind}`, eq. (540)). -/
def singleInsertionDim {ν : ℕ} (κ : Fin ν → ℤ) : ℤ := 3 * ∑ i : Fin ν, |κ i|

@[simp, grind =]
theorem singleInsertionDim_apply {ν : ℕ} (κ : Fin ν → ℤ) :
    singleInsertionDim κ = 3 * ∑ i : Fin ν, |κ i| := by rw [singleInsertionDim]

theorem singleInsertionDim_nonneg {ν : ℕ} (κ : Fin ν → ℤ) : 0 ≤ singleInsertionDim κ := by
  rw [singleInsertionDim_apply]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem singleInsertionDim_pos_of_ne_zero {ν : ℕ} {κ : Fin ν → ℤ} (hκ : κ ≠ 0) :
    0 < singleInsertionDim κ := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, κ i ≠ 0 :=
    by_contra fun h ↦ hκ (funext fun i ↦ not_not.mp fun hi ↦ h ⟨i, hi⟩)
  have hle := Finset.single_le_sum (f := fun i : Fin ν ↦ |κ i|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ i₀)
  have := abs_pos.mpr hi₀; rw [singleInsertionDim_apply]; linarith

/-- Minimal single-insertion PQ-violating dimension (`\label{eq:mind}`, eq. (540)). -/
def IsMinimalSingleInsertionDim {ν : ℕ} (p q : Fin ν → ℤ) (Δs : ℤ) : Prop :=
  (∃ κ : Fin ν → ℤ, κ ≠ 0 ∧ IsSingleInsertionNeutral p q κ ∧ singleInsertionDim κ = Δs) ∧
  (∀ κ : Fin ν → ℤ, κ ≠ 0 → IsSingleInsertionNeutral p q κ → Δs ≤ singleInsertionDim κ)

/-- Equivalence unfolding `IsMinimalSingleInsertionDim`. -/
@[simp, grind =]
theorem isMinimalSingleInsertionDim_iff {ν : ℕ} (p q : Fin ν → ℤ) (Δs : ℤ) :
    IsMinimalSingleInsertionDim p q Δs ↔
      (∃ κ : Fin ν → ℤ, κ ≠ 0 ∧ IsSingleInsertionNeutral p q κ ∧ singleInsertionDim κ = Δs) ∧
      (∀ κ : Fin ν → ℤ, κ ≠ 0 → IsSingleInsertionNeutral p q κ → Δs ≤ singleInsertionDim κ) := by
  rw [IsMinimalSingleInsertionDim]

theorem IsMinimalSingleInsertionDim.unique {ν : ℕ} {p q : Fin ν → ℤ} {Δ₁ Δ₂ : ℤ}
    (h₁ : IsMinimalSingleInsertionDim p q Δ₁) (h₂ : IsMinimalSingleInsertionDim p q Δ₂) :
    Δ₁ = Δ₂ := by
  rcases h₁ with ⟨⟨_, h₁_ne, h₁_neut, rfl⟩, hmin₁⟩
  rcases h₂ with ⟨⟨_, h₂_ne, h₂_neut, rfl⟩, hmin₂⟩
  exact le_antisymm (hmin₁ _ h₂_ne h₂_neut) (hmin₂ _ h₁_ne h₁_neut)

end EffectiveDimAndNeutrality

/-! ### 2. Models with `n_f = 2` and Table 2 -/

section TwoFlavorAxion

/-- Two-flavor single-insertion neutrality (eq. (552)): `∑ κ_i (p_i + q_i) = 0 ↔ κ₁ d₂ = κ₂ d₁`. -/
theorem twoFlavor_local_pq_ratio {d₁ d₂ n k l κ₁ κ₂ : ℤ}
    (hd₂ : d₂ ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0) :
    IsSingleInsertionNeutral ![twoFlavorSolP₁ d₁ d₂ n k l, twoFlavorSolP₂ d₁ d₂ n k l]
      ![twoFlavorSolQ₁ d₁ d₂ n k l, twoFlavorSolQ₂ d₁ d₂ n k l] ![κ₁, κ₂] ↔ κ₁ * d₂ = κ₂ * d₁ := by
  have hμ := twoFlavorMu₂_ne_zero (d₁ := d₁) hd₂ hk hl
  rw [isSingleInsertionNeutral_iff, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hmul : twoFlavorMu₂ d₁ d₂ k l *
      (κ₁ * (twoFlavorSolP₁ d₁ d₂ n k l + twoFlavorSolQ₁ d₁ d₂ n k l) +
        κ₂ * (twoFlavorSolP₂ d₁ d₂ n k l + twoFlavorSolQ₂ d₁ d₂ n k l)) =
      12 * d₂ * n * k * l * (κ₁ * d₂ - κ₂ * d₁) := by
    rw [show twoFlavorMu₂ d₁ d₂ k l *
          (κ₁ * (twoFlavorSolP₁ d₁ d₂ n k l + twoFlavorSolQ₁ d₁ d₂ n k l) +
            κ₂ * (twoFlavorSolP₂ d₁ d₂ n k l + twoFlavorSolQ₂ d₁ d₂ n k l)) =
        κ₁ * (twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolP₁ d₁ d₂ n k l +
          twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolQ₁ d₁ d₂ n k l) +
        κ₂ * (twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolP₂ d₁ d₂ n k l +
          twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolQ₂ d₁ d₂ n k l) from by ring,
      twoFlavorMu₂_mul_solP₁, twoFlavorMu₂_mul_solQ₁, twoFlavorMu₂_mul_solP₂,
      twoFlavorMu₂_mul_solQ₂, ← mul_add, ← mul_add,
      twoFlavorRawP₁_add_rawQ₁, twoFlavorRawP₂_add_rawQ₂]; ring
  have hpre : 12 * d₂ * n * k * l ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd₂) hn) hk) hl
  refine ⟨fun h0 ↦ sub_eq_zero.mp ((mul_eq_zero.mp (by rw [← hmul, h0, mul_zero])).resolve_left
    hpre), fun hrat ↦ mul_left_cancel₀ hμ (by rw [hmul, sub_eq_zero.mpr hrat, mul_zero, mul_zero])⟩

/-- Minimal two-flavor single-insertion dimension `Δ_s = 3 (d₁ + d₂) / gcd(d₁, d₂)`
(`\label{eq:PQviolating_nf2}`, eq. (557)). -/
theorem twoFlavor_local_min_dim {d₁ d₂ n k l : ℤ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hn : n ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0) :
    IsMinimalSingleInsertionDim ![twoFlavorSolP₁ d₁ d₂ n k l, twoFlavorSolP₂ d₁ d₂ n k l]
      ![twoFlavorSolQ₁ d₁ d₂ n k l, twoFlavorSolQ₂ d₁ d₂ n k l]
      (3 * (d₁ + d₂) / (Int.gcd d₁ d₂ : ℤ)) := by
  set g : ℤ := (Int.gcd d₁ d₂ : ℤ)
  obtain ⟨hg_pos, hg_d₁, hg_d₂, ha_pos, hb_pos, hcop⟩ := pos_pair_reduced_gcd hd₁ hd₂
  set a := d₁ / g; set b := d₂ / g
  have hga := Int.mul_ediv_cancel' hg_d₁; have hgb := Int.mul_ediv_cancel' hg_d₂
  have hnum : 3 * (d₁ + d₂) = g * (3 * (a + b)) := by linear_combination -3 * hga - 3 * hgb
  rw [hnum, Int.mul_ediv_cancel_left _ hg_pos.ne']
  refine ⟨⟨![a, b], fun h0 ↦ by have h0' := congrFun h0 0; simp at h0'; omega, ?_, ?_⟩,
    fun κ hκ_ne hκ_neut ↦ ?_⟩
  · rw [twoFlavor_local_pq_ratio hd₂.ne' hn hk hl]; linear_combination -a * hgb + b * hga
  · rw [singleInsertionDim_apply, Fin.sum_univ_two]; simp [abs_of_pos ha_pos, abs_of_pos hb_pos]
  · rw [show κ = ![κ 0, κ 1] from by ext i; fin_cases i <;> rfl] at hκ_neut
    have hrat := (twoFlavor_local_pq_ratio hd₂.ne' hn hk hl).mp hκ_neut
    have hrat_red : κ 0 * b = κ 1 * a :=
      mul_left_cancel₀ hg_pos.ne' (by linear_combination hrat + κ 0 * hgb - κ 1 * hga)
    rcases int_coprime_ratio_dvd ha_pos hcop hrat_red with ⟨⟨t, ht₀⟩, _⟩
    have ht₁ : κ 1 = b * t := mul_left_cancel₀ ha_pos.ne' (by rw [ht₀] at hrat_red; linarith)
    have ht_abs : 1 ≤ |t| :=
      Int.one_le_abs fun ht0 ↦ hκ_ne (by ext i; fin_cases i <;> simp [ht₀, ht₁, ht0])
    rw [singleInsertionDim_apply, Fin.sum_univ_two, ht₀, ht₁, abs_mul, abs_mul,
      abs_of_pos ha_pos, abs_of_pos hb_pos]; nlinarith

/-- Strict inequality `Δ_s > 6` (eq. (557)) for `0 < d₁ < d₂`. -/
theorem twoFlavor_local_min_dim_gt_six {d₁ d₂ : ℤ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) :
    6 < 3 * (d₁ + d₂) / (Int.gcd d₁ d₂ : ℤ) := by
  set g : ℤ := (Int.gcd d₁ d₂ : ℤ)
  obtain ⟨hg_pos, hg_d₁, hg_d₂, ha_pos, _, _⟩ := pos_pair_reduced_gcd hd₁ (lt_trans hd₁ hd₁₂)
  set a := d₁ / g; set b := d₂ / g
  have hga := Int.mul_ediv_cancel' hg_d₁; have hgb := Int.mul_ediv_cancel' hg_d₂
  have hab : a < b := by nlinarith
  have hnum : 3 * (d₁ + d₂) = g * (3 * (a + b)) := by linear_combination -3 * hga - 3 * hgb
  rw [hnum, Int.mul_ediv_cancel_left _ hg_pos.ne']; omega

/-- Exclusion of same-flavor suboperators `(ψ_i χ_i)^λ` (Section 5.1, line 560). -/
theorem twoFlavor_subop_same_flavor_excluded {d₁ d₂ n k l lam : ℤ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0) (i : Fin 2)
    (h : lam * (![twoFlavorSolP₁ d₁ d₂ n k l, twoFlavorSolP₂ d₁ d₂ n k l] i +
      ![twoFlavorSolQ₁ d₁ d₂ n k l, twoFlavorSolQ₂ d₁ d₂ n k l] i) = 0) : lam = 0 := by
  fin_cases i
  · change lam * (twoFlavorSolP₁ d₁ d₂ n k l + twoFlavorSolQ₁ d₁ d₂ n k l) = 0 at h
    have hid : twoFlavorMu₂ d₁ d₂ k l * (lam * (twoFlavorSolP₁ d₁ d₂ n k l +
        twoFlavorSolQ₁ d₁ d₂ n k l)) = lam * (12 * d₂ ^ 2 * n * k * l) := by
      rw [mul_left_comm, mul_add, twoFlavorMu₂_mul_solP₁, twoFlavorMu₂_mul_solQ₁, ← mul_add,
        twoFlavorRawP₁_add_rawQ₁]; ring
    exact (mul_eq_zero.mp (by rw [← hid, h, mul_zero])).resolve_right (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd₂)) hn) hk) hl)
  · change lam * (twoFlavorSolP₂ d₁ d₂ n k l + twoFlavorSolQ₂ d₁ d₂ n k l) = 0 at h
    have hid : twoFlavorMu₂ d₁ d₂ k l * (lam * (twoFlavorSolP₂ d₁ d₂ n k l +
        twoFlavorSolQ₂ d₁ d₂ n k l)) = lam * (-12 * d₁ * d₂ * n * k * l) := by
      rw [mul_left_comm, mul_add, twoFlavorMu₂_mul_solP₂, twoFlavorMu₂_mul_solQ₂, ← mul_add,
        twoFlavorRawP₂_add_rawQ₂]; ring
    exact (mul_eq_zero.mp (by rw [← hid, h, mul_zero])).resolve_right (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd₁) hd₂) hn) hk) hl)

/-- Bilinear cross-flavor suboperator neutrality condition (eq. (571)). -/
theorem twoFlavor_subop_cross_neutral_iff {d₁ d₂ n k l lam₁ lam₂ : ℤ}
    (hd₂ : d₂ ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0) :
    lam₁ * (twoFlavorSolP₁ d₁ d₂ n k l + twoFlavorSolQ₂ d₁ d₂ n k l) +
        lam₂ * (twoFlavorSolP₂ d₁ d₂ n k l + twoFlavorSolQ₁ d₁ d₂ n k l) = 0 ↔
      lam₁ * (k * d₂ + l * (d₂ - d₁)) + lam₂ * (-k * d₂ + l * (d₂ - d₁)) = 0 := by
  have hμ := twoFlavorMu₂_ne_zero (d₁ := d₁) hd₂ hk hl
  have hid : twoFlavorMu₂ d₁ d₂ k l *
      (lam₁ * (twoFlavorSolP₁ d₁ d₂ n k l + twoFlavorSolQ₂ d₁ d₂ n k l) +
        lam₂ * (twoFlavorSolP₂ d₁ d₂ n k l + twoFlavorSolQ₁ d₁ d₂ n k l)) =
      6 * d₂ * n * k * (lam₁ * (k * d₂ + l * (d₂ - d₁)) + lam₂ * (-k * d₂ + l * (d₂ - d₁))) := by
    rw [show twoFlavorMu₂ d₁ d₂ k l *
          (lam₁ * (twoFlavorSolP₁ d₁ d₂ n k l + twoFlavorSolQ₂ d₁ d₂ n k l) +
            lam₂ * (twoFlavorSolP₂ d₁ d₂ n k l + twoFlavorSolQ₁ d₁ d₂ n k l)) =
        lam₁ * (twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolP₁ d₁ d₂ n k l +
          twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolQ₂ d₁ d₂ n k l) +
        lam₂ * (twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolP₂ d₁ d₂ n k l +
          twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolQ₁ d₁ d₂ n k l) from by ring,
      twoFlavorMu₂_mul_solP₁, twoFlavorMu₂_mul_solQ₂, twoFlavorMu₂_mul_solP₂,
      twoFlavorMu₂_mul_solQ₁]
    simp only [twoFlavorRawP₁_apply, twoFlavorRawQ₁_apply,
      twoFlavorRawP₂_apply, twoFlavorRawQ₂_apply]; ring
  have hpre : 6 * d₂ * n * k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd₂) hn) hk
  refine ⟨fun h0 ↦ (mul_eq_zero.mp (by rw [← hid, h0, mul_zero])).resolve_left hpre,
    fun hc ↦ mul_left_cancel₀ hμ (by rw [hid, hc, mul_zero, mul_zero])⟩

/-- Exclusion of single-cross suboperators `(ψ_i χ_j)^λ` (`i ≠ j`, eq. (566)). -/
theorem twoFlavor_subop_single_cross_excluded {d₁ d₂ n k l lam : ℤ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hl : 0 < l) (hlk : l < k) (hn : n ≠ 0)
    (i j : Fin 2) (hij : i ≠ j)
    (h : lam * (![twoFlavorSolP₁ d₁ d₂ n k l, twoFlavorSolP₂ d₁ d₂ n k l] i +
      ![twoFlavorSolQ₁ d₁ d₂ n k l, twoFlavorSolQ₂ d₁ d₂ n k l] j) = 0) : lam = 0 := by
  have hd₂ : 0 < d₂ := lt_trans hd₁ hd₁₂; have hk : 0 < k := lt_trans hl hlk
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · have h0 := (twoFlavor_subop_cross_neutral_iff (d₁ := d₁) hd₂.ne' hn hk.ne' hl.ne'
      (lam₁ := lam) (lam₂ := 0)).mp (by simpa using h)
    rw [zero_mul, add_zero, mul_eq_zero] at h0; exact h0.resolve_right (by nlinarith)
  · have h0 := (twoFlavor_subop_cross_neutral_iff (d₁ := d₁) hd₂.ne' hn hk.ne' hl.ne'
      (lam₁ := 0) (lam₂ := lam)).mp (by simpa using h)
    rw [zero_mul, zero_add, mul_eq_zero] at h0; exact h0.resolve_right (by nlinarith)
  · exact absurd rfl hij

/-- Dimension lower bound for bilinear cross-flavor operators `𝒪₁` (eqs. (576) and (582)). -/
theorem twoFlavor_subop_O1_dim_lower_bound {d₁ d₂ k l lam₁ lam₂ : ℤ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hl : 0 < l) (hlk : l < k) (hne : (lam₁, lam₂) ≠ (0, 0))
    (hcross : lam₁ * (k * d₂ + l * (d₂ - d₁)) + lam₂ * (-k * d₂ + l * (d₂ - d₁)) = 0) :
    3 * (k * d₂) ≤ l * (d₂ - d₁) * (3 * (|lam₁| + |lam₂|)) ∧
    (∀ Δmax : ℤ, 3 * (l * (d₂ - d₁)) * (Δmax - 4) < 5 * k * d₂ →
      (Δmax : ℚ) < 4 + 5 * ((|lam₁| + |lam₂| : ℤ) : ℚ) / 3 ∧
      Δmax ≤ 4 + 5 * (|lam₁| + |lam₂|) / 3) ∧
    (∀ Δmax : ℤ, 3 ∣ Δmax → l * (d₂ - d₁) * (Δmax - 5) < 3 * k * d₂ →
      Δmax + 2 ≤ 3 * (|lam₁| + |lam₂|) + 5) := by
  have hd₂ : 0 < d₂ := lt_trans hd₁ hd₁₂
  set A := k * d₂ - l * (d₂ - d₁); set B := k * d₂ + l * (d₂ - d₁)
  have hA_pos : 0 < A := by dsimp only [A]; nlinarith
  have hB_pos : 0 < B := by dsimp only [B]; nlinarith
  have hrat : lam₁ * B = lam₂ * A := by dsimp only [A, B]; linarith
  set g : ℤ := (Int.gcd A B : ℤ)
  obtain ⟨hg_pos, hg_A, hg_B, ha_pos, hb_pos, hcop⟩ := pos_pair_reduced_gcd hA_pos hB_pos
  set a := A / g; set b := B / g
  have hga := Int.mul_ediv_cancel' hg_A; have hgb := Int.mul_ediv_cancel' hg_B
  have hrat_red : lam₁ * b = lam₂ * a :=
    mul_left_cancel₀ hg_pos.ne' (by linear_combination hrat + lam₁ * hgb - lam₂ * hga)
  rcases int_coprime_ratio_dvd ha_pos hcop hrat_red with ⟨⟨t, ht₁⟩, _⟩
  have ht₂ : lam₂ = b * t := mul_left_cancel₀ ha_pos.ne' (by rw [ht₁] at hrat_red; linarith)
  have ht_abs : 1 ≤ |t| := Int.one_le_abs fun ht0 ↦ hne (by ext <;> simp [ht₁, ht₂, ht0])
  have hg_le : g ≤ 2 * (l * (d₂ - d₁)) := Int.le_of_dvd (by nlinarith)
    ((show B - A = 2 * (l * (d₂ - d₁)) from by dsimp only [A, B]; ring) ▸ dvd_sub hg_B hg_A)
  have hab_ge : 2 * (k * d₂) ≤ g * (|lam₁| + |lam₂|) := by
    have hAB : 2 * (k * d₂) = g * (a + b) := by
      dsimp only [A, B] at hga hgb; linear_combination -hga - hgb
    rw [hAB, ht₁, ht₂, abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_pos hb_pos]; nlinarith
  have hcore : k * d₂ ≤ l * (d₂ - d₁) * (|lam₁| + |lam₂|) := by
    have := mul_le_mul_of_nonneg_right hg_le (add_nonneg (abs_nonneg lam₁) (abs_nonneg lam₂))
    linarith
  have hld_pos : 0 < l * (d₂ - d₁) := mul_pos hl (sub_pos.mpr hd₁₂)
  refine ⟨by linarith, fun Δmax hthresh ↦ ?_, fun Δmax ⟨q, hq⟩ hthresh ↦ ?_⟩
  · have hΔ : 3 * (Δmax - 4) < 5 * (|lam₁| + |lam₂|) := lt_of_mul_lt_mul_left (by nlinarith :
      (l * (d₂ - d₁)) * (3 * (Δmax - 4)) < (l * (d₂ - d₁)) * (5 * (|lam₁| + |lam₂|))) hld_pos.le
    have hq : 3 * ((Δmax : ℚ) - 4) < 5 * ((|lam₁| + |lam₂| : ℤ) : ℚ) := by exact_mod_cast hΔ
    exact ⟨by linarith, by omega⟩
  · subst hq; have hlt := lt_of_mul_lt_mul_left (by nlinarith :
      (l * (d₂ - d₁)) * (3 * q - 5) < (l * (d₂ - d₁)) * (3 * (|lam₁| + |lam₂|))) hld_pos.le
    omega

/-- Multiple-insertion effective dimension bound (eq. (582)): for `N ≥ 1` local operators
each of dimension `≥ 9` summing to `Δmin`, `4 + 5 * Δmin / 9 ≤ Δmin - 4 * (N - 1)` and `≥ 9`. -/
theorem twoFlavor_nonlocal_effDim_bound {N Δmin : ℤ} (hN : 1 ≤ N) (hΔ : 9 * N ≤ Δmin) :
    4 + 5 * Δmin / 9 ≤ Δmin - 4 * (N - 1) ∧ 9 ≤ Δmin - 4 * (N - 1) := by
  have hdiv : 9 * (5 * Δmin / 9) ≤ 5 * Δmin := Int.mul_ediv_self_le (by norm_num)
  exact ⟨by omega, by omega⟩

/-! ### Table 2 (`\label{tab:nf2}`, lines 589–611): `n_f = 2` composite axion models -/

/-- Entry of Table 2 (`\label{tab:nf2}`, lines 589–611). -/
structure Table2Entry where
  /-- Confining SM or GUT gauge group label (`SU(3)_c` or `SU(5)_GUT`). -/
  gaugeGroup : String
  /-- First `G_SM` representation label `r₁`. -/
  labelR₁ : String
  /-- Second `G_SM` representation label `r₂`. -/
  labelR₂ : String
  /-- Dimension `d₁ = dim(r₁)`. -/
  d₁ : ℤ
  /-- Dimension `d₂ = dim(r₂)`. -/
  d₂ : ℤ
  /-- Maximal single-insertion Peccei–Quinn violating dimension `Δ_PQ^max`. -/
  deltaPQMax : ℤ
  /-- Numerator of the printed table threshold `(k/ℓ)_min`. -/
  klMinNum : ℤ
  /-- Denominator of the printed table threshold `(k/ℓ)_min`. -/
  klMinDen : ℤ

/-- All 11 rows of Table 2 (`\label{tab:nf2}`, lines 594–607) parameterized by `m : ℤ`. -/
def table2Entries (m : ℤ) : List Table2Entry :=
  [ ⟨"SU(3)_c", "3 ⊕ m 1", "3 ⊕ m 1", 3 + m, 3 + m, 6, 0, 1⟩,
    ⟨"SU(3)_c", "3 ⊕ m 1", "2(3 ⊕ m 1)", 3 + m, 2 * (3 + m), 9, 0, 1⟩,
    ⟨"SU(3)_c", "3 ⊕ m 1", "3(3 ⊕ m 1)", 3 + m, 3 * (3 + m), 12, 14, 9⟩,
    ⟨"SU(3)_c", "2(3 ⊕ m 1)", "2(3 ⊕ m 1)", 2 * (3 + m), 2 * (3 + m), 6, 0, 1⟩,
    ⟨"SU(3)_c", "3 ⊕ 1", "4(3 ⊕ 1)", 4, 16, 15, 5, 2⟩,
    ⟨"SU(3)_c", "2(3 ⊕ 1)", "3(3 ⊕ 1)", 8, 12, 15, 10, 9⟩,
    ⟨"SU(5)_GUT", "5 ⊕ m 1", "5 ⊕ m 1", 5 + m, 5 + m, 6, 0, 1⟩,
    ⟨"SU(5)_GUT", "5 ⊕ m 1", "2(5 ⊕ m 1)", 5 + m, 2 * (5 + m), 9, 0, 1⟩,
    ⟨"SU(5)_GUT", "5 ⊕ 1", "3(5 ⊕ 1)", 6, 18, 12, 14, 9⟩,
    ⟨"SU(5)_GUT", "2(5 ⊕ 1)", "2(5 ⊕ 1)", 12, 12, 6, 0, 1⟩,
    ⟨"SU(5)_GUT", "5", "10 ⊕ 5 1", 5, 15, 12, 14, 9⟩ ]

/-- Definitional unfolding lemma for `table2Entries`. -/
theorem table2Entries_def (m : ℤ) :
    table2Entries m =
      [ ⟨"SU(3)_c", "3 ⊕ m 1", "3 ⊕ m 1", 3 + m, 3 + m, 6, 0, 1⟩,
        ⟨"SU(3)_c", "3 ⊕ m 1", "2(3 ⊕ m 1)", 3 + m, 2 * (3 + m), 9, 0, 1⟩,
        ⟨"SU(3)_c", "3 ⊕ m 1", "3(3 ⊕ m 1)", 3 + m, 3 * (3 + m), 12, 14, 9⟩,
        ⟨"SU(3)_c", "2(3 ⊕ m 1)", "2(3 ⊕ m 1)", 2 * (3 + m), 2 * (3 + m), 6, 0, 1⟩,
        ⟨"SU(3)_c", "3 ⊕ 1", "4(3 ⊕ 1)", 4, 16, 15, 5, 2⟩,
        ⟨"SU(3)_c", "2(3 ⊕ 1)", "3(3 ⊕ 1)", 8, 12, 15, 10, 9⟩,
        ⟨"SU(5)_GUT", "5 ⊕ m 1", "5 ⊕ m 1", 5 + m, 5 + m, 6, 0, 1⟩,
        ⟨"SU(5)_GUT", "5 ⊕ m 1", "2(5 ⊕ m 1)", 5 + m, 2 * (5 + m), 9, 0, 1⟩,
        ⟨"SU(5)_GUT", "5 ⊕ 1", "3(5 ⊕ 1)", 6, 18, 12, 14, 9⟩,
        ⟨"SU(5)_GUT", "2(5 ⊕ 1)", "2(5 ⊕ 1)", 12, 12, 6, 0, 1⟩,
        ⟨"SU(5)_GUT", "5", "10 ⊕ 5 1", 5, 15, 12, 14, 9⟩ ] := by rw [table2Entries]

private lemma table2_row_prop_check (a b : ℤ) {c d₁ d₂ p q Δmax : ℤ}
    (hpos : 0 < c) (hd₁ : d₁ = a * c) (hd₂ : d₂ = b * c)
    (hcop : a.natAbs.Coprime b.natAbs) (hΔ : Δmax = 3 * (a + b))
    (hthresh : 12 ≤ Δmax → 0 < q ∧ ∀ k l : ℤ, 0 < l →
      (p * l < q * k ↔ l * (d₂ - d₁) * (Δmax - 5) < 3 * k * d₂)) :
    3 * (d₁ + d₂) / (Int.gcd d₁ d₂ : ℤ) = Δmax ∧
    (12 ≤ Δmax → 0 < q ∧ ∀ k l : ℤ, 0 < l →
      (p * l < q * k ↔ l * (d₂ - d₁) * (Δmax - 5) < 3 * k * d₂)) := by
  refine ⟨?_, hthresh⟩
  have hgcd : (Int.gcd d₁ d₂ : ℤ) = c := by
    rw [hd₁, hd₂, show Int.gcd (a * c) (b * c) = Nat.gcd a.natAbs b.natAbs * c.natAbs from by
      simp [Int.gcd_def, Int.natAbs_mul, Nat.gcd_mul_right], hcop.gcd_eq_one, one_mul,
      Int.natAbs_of_nonneg hpos.le]
  rw [hgcd, hd₁, hd₂, hΔ, show 3 * (a * c + b * c) = c * (3 * (a + b)) from by ring,
    Int.mul_ediv_cancel_left _ hpos.ne']

private lemma table2_row_lt12 (a b : ℤ) {c d₁ d₂ p q Δmax : ℤ}
    (hpos : 0 < c) (hd₁ : d₁ = a * c) (hd₂ : d₂ = b * c)
    (hcop : a.natAbs.Coprime b.natAbs) (hΔ : Δmax = 3 * (a + b)) (hlt : Δmax < 12) :
    3 * (d₁ + d₂) / (Int.gcd d₁ d₂ : ℤ) = Δmax ∧
    (12 ≤ Δmax → 0 < q ∧ ∀ k l : ℤ, 0 < l →
      (p * l < q * k ↔ l * (d₂ - d₁) * (Δmax - 5) < 3 * k * d₂)) :=
  table2_row_prop_check a b hpos hd₁ hd₂ hcop hΔ (fun h ↦ by omega)

private lemma table2_row_13 {c d₁ d₂ : ℤ} (hc : 0 < c) (hd₁ : d₁ = c) (hd₂ : d₂ = 3 * c) :
    3 * (d₁ + d₂) / (Int.gcd d₁ d₂ : ℤ) = 12 ∧
    (12 ≤ (12 : ℤ) → (0 : ℤ) < 9 ∧ ∀ k l : ℤ, 0 < l →
      (14 * l < 9 * k ↔ l * (d₂ - d₁) * (12 - 5) < 3 * k * d₂)) := by
  rw [hd₁, hd₂]
  refine table2_row_prop_check 1 3 hc (by ring) (by ring) (by decide) rfl fun _ ↦
    ⟨by norm_num, fun k l _ ↦ ?_⟩
  rw [show l * (3 * c - c) * (12 - 5) = c * (14 * l) by ring,
    show 3 * k * (3 * c) = c * (9 * k) by ring]
  exact ⟨fun h ↦ mul_lt_mul_of_pos_left h hc, fun h ↦ lt_of_mul_lt_mul_left h hc.le⟩

/-- Verification of all 11 rows of Table 2 (`\label{tab:nf2}`, lines 594–607) for `1 ≤ m`. -/
theorem table2_all_rows_verified {m : ℤ} (hm : 1 ≤ m) :
    ∀ e ∈ table2Entries m, 0 < e.d₁ ∧ 0 < e.d₂ ∧
      3 * (e.d₁ + e.d₂) / (Int.gcd e.d₁ e.d₂ : ℤ) = e.deltaPQMax ∧
      (12 ≤ e.deltaPQMax → 0 < e.klMinDen ∧ ∀ k l : ℤ, 0 < l →
        (e.klMinNum * l < e.klMinDen * k ↔
          l * (e.d₂ - e.d₁) * (e.deltaPQMax - 5) < 3 * k * e.d₂)) := by
  have hm3 : 0 < 3 + m := by omega
  have hm5 : 0 < 5 + m := by omega
  have hm23 : 0 < 2 * (3 + m) := by omega
  intro e he
  rw [table2Entries_def] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · exact ⟨hm3, hm3, table2_row_lt12 1 1 hm3 (by ring) (by ring) (by decide) rfl (by omega)⟩
  · exact ⟨hm3, hm23, table2_row_lt12 1 2 hm3 (by ring) (by ring) (by decide) rfl (by omega)⟩
  · exact ⟨hm3, by linarith, table2_row_13 hm3 rfl rfl⟩
  · exact ⟨hm23, hm23, table2_row_lt12 1 1 hm23 (by ring) (by ring) (by decide) rfl (by omega)⟩
  · exact ⟨by norm_num, by norm_num, table2_row_prop_check 1 4 (by norm_num : (0 : ℤ) < 4)
      rfl rfl (by decide) rfl (fun _ ↦ ⟨by norm_num, fun _ _ _ ↦ by omega⟩)⟩
  · exact ⟨by norm_num, by norm_num, table2_row_prop_check 2 3 (by norm_num : (0 : ℤ) < 4)
      rfl rfl (by decide) rfl (fun _ ↦ ⟨by norm_num, fun _ _ _ ↦ by omega⟩)⟩
  · exact ⟨hm5, hm5, table2_row_lt12 1 1 hm5 (by ring) (by ring) (by decide) rfl (by omega)⟩
  · exact ⟨hm5, by linarith, table2_row_lt12 1 2 hm5 (by ring) (by ring) (by decide) rfl (by omega)⟩
  · exact ⟨by norm_num, by norm_num, table2_row_13 (by norm_num : (0 : ℤ) < 6) rfl (by norm_num)⟩
  · exact ⟨by norm_num, by norm_num, table2_row_lt12 1 1 (by norm_num : (0 : ℤ) < 12)
      rfl rfl (by decide) rfl (by omega)⟩
  · exact ⟨by norm_num, by norm_num, table2_row_13 (by norm_num : (0 : ℤ) < 5) rfl (by norm_num)⟩

/-- Representation-theoretic dimension link for Table 2. -/
theorem table2_concrete_rep_dims (m : ℕ) :
    (repDim (suFundRep 3) + m * repDim (suTrivialRep 3) : ℤ) = 3 + (m : ℤ) ∧
    (repDim (suFundRep 5) + m * repDim (suTrivialRep 5) : ℤ) = 5 + (m : ℤ) ∧
    (repDim (suAntisymRep 5) + 5 * repDim (suTrivialRep 5) : ℤ) = 15 := by
  simp only [repDim_suFundRep, repDim_suTrivialRep, repDim_suAntisymRep]
  exact ⟨by ring, by ring, by decide⟩

/-- Reducible `𝔰𝔲(N)` representation `N ⊕ m · 1` from Table 2. -/
noncomputable def suFundPlusTrivialRep (N m : ℕ) :
    UnitaryRep (LieAlgebra.Unitary.su (Fin N)) (Fin N ⊕ Fin m × Unit) :=
  directSumRep (suFundRep N) (replicateRep m (suTrivialRep N))

@[simp]
theorem repDim_suFundPlusTrivialRep (N m : ℕ) :
    repDim (suFundPlusTrivialRep N m) = N + m := by
  rw [suFundPlusTrivialRep, repDim_directSumRep, repDim_suFundRep, repDim_replicateRep,
    repDim_suTrivialRep, mul_one]

theorem hasDynkinIndex_suFundPlusTrivialRep (N m : ℕ) :
    HasDynkinIndex (suFundPlusTrivialRep N m) (suFundTraceForm N) 1 := by
  have h := (hasDynkinIndex_suFundRep N).directSum ((hasDynkinIndex_suTrivialRep N).replicate m)
  rw [mul_zero, add_zero] at h
  exact h

/-- Reducible `𝔰𝔲(5)` representation `10 ⊕ 5 · 1` from Table 2 row 11. -/
noncomputable def su5AntisymPlus5TrivialRep :
    UnitaryRep (LieAlgebra.Unitary.su (Fin 5)) (AntisymIdx 5 ⊕ Fin 5 × Unit) :=
  directSumRep (suAntisymRep 5) (replicateRep 5 (suTrivialRep 5))

@[simp]
theorem repDim_su5AntisymPlus5TrivialRep :
    repDim su5AntisymPlus5TrivialRep = 15 := by
  rw [su5AntisymPlus5TrivialRep, repDim_directSumRep, repDim_suAntisymRep, repDim_replicateRep,
    repDim_suTrivialRep]
  decide

theorem hasDynkinIndex_su5AntisymPlus5TrivialRep :
    HasDynkinIndex su5AntisymPlus5TrivialRep (suFundTraceForm 5) 3 := by
  have h := (hasDynkinIndex_suAntisymRep 5 (by decide)).directSum
    ((hasDynkinIndex_suTrivialRep 5).replicate 5)
  rw [show ((5 : ℕ) : ℤ) - 2 + ((5 : ℕ) : ℤ) * 0 = 3 by norm_num] at h
  exact h

private lemma table2_distinct_model_witness {N : ℕ} {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    (ρ₁ : UnitaryRep (LieAlgebra.Unitary.su (Fin N)) V₁)
    (ρ₂ : UnitaryRep (LieAlgebra.Unitary.su (Fin N)) V₂)
    {T₁ T₂ : ℤ} (hT₁ : HasDynkinIndex ρ₁ (suFundTraceForm N) T₁)
    (hT₂ : HasDynkinIndex ρ₂ (suFundTraceForm N) T₂)
    (d₁ d₂ Δmax : ℤ) (hd₁ : (repDim ρ₁ : ℤ) = d₁) (hd₂ : (repDim ρ₂ : ℤ) = d₂)
    (hd₁_pos : 0 < d₁) (hd₁₂ : d₁ < d₂) (hcompat : T₁ * d₂ = d₁ * T₂)
    (hΔ : Δmax = 3 * (d₁ + d₂) / (Int.gcd d₁ d₂ : ℤ)) :
    let ρSM := repPair ρ₁ ρ₂
    let Tvec : Fin 2 → ℤ := ![T₁, T₂]
    ∃ p q : Fin 2 → ℤ,
      let M := chiralMultipletOfReps (suFundRep 3) 1 ρSM Tvec p q
      M.dimSM = ![d₁, d₂] ∧ IsGaugeAnomalyFree M ∧
      (∀ x y : LieAlgebra.Unitary.su (Fin N), (repDim (suFundRep 3) : ℝ) *
        ∑ i : Fin 2, ((p i + q i : ℤ) : ℝ) * quadTrace (ρSM i) x y = 0) ∧
      (p 0 + q 0 ≠ 0) ∧ IsMinimalSingleInsertionDim p q Δmax ∧
      (12 ≤ Δmax → ∀ κ₁ κ₂ : ℤ, (κ₁, κ₂) ≠ (0, 0) →
        κ₁ * (p 0 + q 1) + κ₂ * (p 1 + q 0) = 0 →
        (Δmax : ℚ) < 4 + 5 * ((|κ₁| + |κ₂| : ℤ) : ℚ) / 3 ∧ Δmax < 3 * (|κ₁| + |κ₂|)) := by
  intro ρSM Tvec
  have hΔ_gt6 : 6 < Δmax := hΔ ▸ twoFlavor_local_min_dim_gt_six hd₁_pos hd₁₂
  have hk_gt : (1 : ℤ) < Δmax := by omega
  have hk_ne : Δmax ≠ 0 := by omega
  have hd₂_pos : 0 < d₂ := lt_trans hd₁_pos hd₁₂
  let p : Fin 2 → ℤ := ![twoFlavorSolP₁ d₁ d₂ 1 Δmax 1, twoFlavorSolP₂ d₁ d₂ 1 Δmax 1]
  let q : Fin 2 → ℤ := ![twoFlavorSolQ₁ d₁ d₂ 1 Δmax 1, twoFlavorSolQ₂ d₁ d₂ 1 Δmax 1]
  have hdim_eq : (fun i : Fin 2 ↦ (repDim (ρSM i) : ℤ)) = ![d₁, d₂] := by
    ext i
    match i with
    | ⟨0, _⟩ => exact hd₁
    | ⟨1, _⟩ => exact hd₂
  have hT_vec : ∀ i : Fin 2, HasDynkinIndex (ρSM i) (suFundTraceForm N) (Tvec i)
    | ⟨0, _⟩ => hT₁
    | ⟨1, _⟩ => hT₂
  have hcan : IsAnomalyCancelled (fun i ↦ (repDim (ρSM i) : ℤ)) Tvec p q := by
    rw [hdim_eq]
    exact isAnomalyCancelled_twoFlavorSol hcompat 1 Δmax 1
  have hphys := isGaugeAnomalyFree_and_mixedTraces_of_reps (suFundRep 3)
    (hasDynkinIndex_suFundRep 3) ρSM hT_vec hcan
  refine ⟨p, q, ?_, hphys.1, hphys.2.1, ?_, ?_, ?_⟩
  · ext i
    simp only [chiralMultipletOfReps_dimSM]
    exact congrFun hdim_eq i
  · exact twoFlavorSol_chiral hd₂_pos.ne' one_ne_zero hk_ne one_ne_zero
  · rw [hΔ]
    exact twoFlavor_local_min_dim hd₁_pos hd₂_pos one_ne_zero hk_ne one_ne_zero
  · intro h12 κ₁ κ₂ hne hneut
    have hcross := (twoFlavor_subop_cross_neutral_iff (d₁ := d₁)
      hd₂_pos.ne' one_ne_zero hk_ne one_ne_zero).mp hneut
    have hthresh : 3 * (1 * (d₂ - d₁)) * (Δmax - 4) < 5 * Δmax * d₂ := by
      have hsub : d₂ - d₁ < d₂ := by omega
      have hpos1 : 0 < Δmax - 4 := by omega
      nlinarith
    have hbd := twoFlavor_subop_O1_dim_lower_bound hd₁_pos hd₁₂ one_pos hk_gt hne hcross
    have hrat : (Δmax : ℚ) < 4 + 5 * ((|κ₁| + |κ₂| : ℤ) : ℚ) / 3 :=
      (hbd.2.1 Δmax hthresh).1
    have hloc_le : 3 * (Δmax * d₂) ≤ 1 * (d₂ - d₁) * (3 * (|κ₁| + |κ₂|)) := hbd.1
    have hloc_lt : Δmax * (d₂ - d₁) < Δmax * d₂ := by nlinarith
    have hlt_abs : Δmax < |κ₁| + |κ₂| := by nlinarith
    exact ⟨hrat, by omega⟩

private lemma table2_equal_model_witness {N : ℕ} {V₁ : Type} [Fintype V₁] [DecidableEq V₁]
    (ρ₁ : UnitaryRep (LieAlgebra.Unitary.su (Fin N)) V₁)
    {T₁ : ℤ} (hT₁ : HasDynkinIndex ρ₁ (suFundTraceForm N) T₁)
    (d₁ : ℤ) (hd₁ : (repDim ρ₁ : ℤ) = d₁) :
    let ρSM := repPair ρ₁ ρ₁
    let Tvec : Fin 2 → ℤ := ![T₁, T₁]
    let p : Fin 2 → ℤ := ![1, -1]
    let q : Fin 2 → ℤ := ![0, 0]
    let M := chiralMultipletOfReps (suFundRep 3) 1 ρSM Tvec p q
    M.dimSM = ![d₁, d₁] ∧ IsGaugeAnomalyFree M ∧
    (∀ x y : LieAlgebra.Unitary.su (Fin N), (repDim (suFundRep 3) : ℝ) *
      ∑ i : Fin 2, ((p i + q i : ℤ) : ℝ) * quadTrace (ρSM i) x y = 0) ∧
    (p 0 + q 0 ≠ 0) ∧ IsMinimalSingleInsertionDim p q 6 := by
  intro ρSM Tvec p q M
  have hdim_eq : (fun i : Fin 2 ↦ (repDim (ρSM i) : ℤ)) = ![d₁, d₁] := by
    ext i
    match i with
    | ⟨0, _⟩ => exact hd₁
    | ⟨1, _⟩ => exact hd₁
  have hT_vec : ∀ i : Fin 2, HasDynkinIndex (ρSM i) (suFundTraceForm N) (Tvec i)
    | ⟨0, _⟩ => hT₁
    | ⟨1, _⟩ => hT₁
  have hcan : IsAnomalyCancelled (fun i ↦ (repDim (ρSM i) : ℤ)) Tvec p q := by
    rw [hdim_eq, isAnomalyCancelled_def]
    simp [Fin.sum_univ_two, Tvec, p, q]
  have hphys := isGaugeAnomalyFree_and_mixedTraces_of_reps (suFundRep 3)
    (hasDynkinIndex_suFundRep 3) ρSM hT_vec hcan
  refine ⟨?_, hphys.1, hphys.2.1, by decide, ?_⟩
  · ext i
    simp only [M, chiralMultipletOfReps_dimSM]
    exact congrFun hdim_eq i
  · refine ⟨⟨![1, 1], by decide, by simp [isSingleInsertionNeutral_iff, Fin.sum_univ_two, p, q],
      by simp [singleInsertionDim_apply, Fin.sum_univ_two]⟩, fun κ hκ_ne hκ_neut ↦ ?_⟩
    rw [isSingleInsertionNeutral_iff, Fin.sum_univ_two] at hκ_neut
    have hκ_eq : κ 0 = κ 1 := by simp [p, q] at hκ_neut; omega
    have hκ0_ne : κ 0 ≠ 0 := fun h0 ↦ hκ_ne (funext fun i ↦ by fin_cases i <;> simp [h0, ← hκ_eq])
    rw [singleInsertionDim_apply, Fin.sum_univ_two, ← hκ_eq]
    have := Int.one_le_abs hκ0_ne; omega

/-- Concrete representation-theoretic realizations for all 11 rows of Table 2 (`\label{tab:nf2}`,
lines 594–607): for every integer `m ≥ 1` and each row, constructs explicit `𝔰𝔲(3)` / `𝔰𝔲(5)`
unitary representations matching `(d₁, d₂)` and chiral anomaly-free `ChiralMultiplet 2` charges
attaining `IsMinimalSingleInsertionDim` equal to `Δ_PQ^max` (with nonlocal protection when
`12 ≤ Δ_PQ^max`). -/
theorem table2_concrete_chiral_multiplets (m : ℕ) (hm : 1 ≤ m) :
    (∀ e ∈ table2Entries (m : ℤ),
      e.deltaPQMax = 3 * (e.d₁ + e.d₂) / (Int.gcd e.d₁ e.d₂ : ℤ) ∧
      ∃ (N : ℕ) (V : Fin 2 → Type) (_ : ∀ i, Fintype (V i)) (_ : ∀ i, DecidableEq (V i))
        (ρSM : ∀ i : Fin 2, UnitaryRep (LieAlgebra.Unitary.su (Fin N)) (V i))
        (T p q : Fin 2 → ℤ),
        (∀ i, HasDynkinIndex (ρSM i) (suFundTraceForm N) (T i)) ∧
        let M := chiralMultipletOfReps (suFundRep 3) 1 ρSM T p q
        M.dimSM = ![e.d₁, e.d₂] ∧ IsGaugeAnomalyFree M ∧
        (∀ x y : LieAlgebra.Unitary.su (Fin N), (repDim (suFundRep 3) : ℝ) *
          ∑ i : Fin 2, ((p i + q i : ℤ) : ℝ) * quadTrace (ρSM i) x y = 0) ∧
        (p 0 + q 0 ≠ 0) ∧ IsMinimalSingleInsertionDim p q e.deltaPQMax ∧
        (12 ≤ e.deltaPQMax → ∀ κ₁ κ₂ : ℤ, (κ₁, κ₂) ≠ (0, 0) →
          κ₁ * (p 0 + q 1) + κ₂ * (p 1 + q 0) = 0 →
          (e.deltaPQMax : ℚ) < 4 + 5 * ((|κ₁| + |κ₂| : ℤ) : ℚ) / 3 ∧
            e.deltaPQMax < 3 * (|κ₁| + |κ₂|))) := by
  have hm_int : (1 : ℤ) ≤ (m : ℤ) := by omega
  have htab := table2_all_rows_verified hm_int
  intro e he
  have hrow := htab e he
  refine ⟨hrow.2.2.1.symm, ?_⟩
  rw [table2Entries_def] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only at hrow ⊢
  · rcases table2_equal_model_witness (suFundPlusTrivialRep 3 m)
      (hasDynkinIndex_suFundPlusTrivialRep 3 m) (3 + (m : ℤ))
      (by rw [repDim_suFundPlusTrivialRep]; push_cast; ring) with
      ⟨hdim, hgf, htr, hch, hmin⟩
    exact ⟨3, _, _, _, _, ![1, 1], ![1, -1], ![0, 0],
      fun | ⟨0, _⟩ => hasDynkinIndex_suFundPlusTrivialRep 3 m
          | ⟨1, _⟩ => hasDynkinIndex_suFundPlusTrivialRep 3 m,
      hdim, hgf, htr, hch, hmin, fun h12 ↦ by exfalso; omega⟩
  · rcases table2_distinct_model_witness (suFundPlusTrivialRep 3 m)
      (replicateRep 2 (suFundPlusTrivialRep 3 m)) (hasDynkinIndex_suFundPlusTrivialRep 3 m)
      ((hasDynkinIndex_suFundPlusTrivialRep 3 m).replicate 2)
      (3 + (m : ℤ)) (2 * (3 + (m : ℤ))) 9
      (by rw [repDim_suFundPlusTrivialRep]; push_cast; ring)
      (by rw [repDim_replicateRep, repDim_suFundPlusTrivialRep]; push_cast; ring)
      (by omega) (by omega) (by ring) hrow.2.2.1.symm with
      ⟨p, q, hdim, hgf, htr, hch, hmin, hnl⟩
    exact ⟨3, _, _, _, _, ![1, 2], p, q,
      fun | ⟨0, _⟩ => hasDynkinIndex_suFundPlusTrivialRep 3 m
          | ⟨1, _⟩ => (hasDynkinIndex_suFundPlusTrivialRep 3 m).replicate 2,
      hdim, hgf, htr, hch, hmin, hnl⟩
  · rcases table2_distinct_model_witness (suFundPlusTrivialRep 3 m)
      (replicateRep 3 (suFundPlusTrivialRep 3 m)) (hasDynkinIndex_suFundPlusTrivialRep 3 m)
      ((hasDynkinIndex_suFundPlusTrivialRep 3 m).replicate 3)
      (3 + (m : ℤ)) (3 * (3 + (m : ℤ))) 12
      (by rw [repDim_suFundPlusTrivialRep]; push_cast; ring)
      (by rw [repDim_replicateRep, repDim_suFundPlusTrivialRep]; push_cast; ring)
      (by omega) (by omega) (by ring) hrow.2.2.1.symm with
      ⟨p, q, hdim, hgf, htr, hch, hmin, hnl⟩
    exact ⟨3, _, _, _, _, ![1, 3], p, q,
      fun | ⟨0, _⟩ => hasDynkinIndex_suFundPlusTrivialRep 3 m
          | ⟨1, _⟩ => (hasDynkinIndex_suFundPlusTrivialRep 3 m).replicate 3,
      hdim, hgf, htr, hch, hmin, hnl⟩
  · rcases table2_equal_model_witness (replicateRep 2 (suFundPlusTrivialRep 3 m))
      ((hasDynkinIndex_suFundPlusTrivialRep 3 m).replicate 2) (2 * (3 + (m : ℤ)))
      (by rw [repDim_replicateRep, repDim_suFundPlusTrivialRep]; push_cast; ring) with
      ⟨hdim, hgf, htr, hch, hmin⟩
    exact ⟨3, _, _, _, _, ![2, 2], ![1, -1], ![0, 0],
      fun | ⟨0, _⟩ => (hasDynkinIndex_suFundPlusTrivialRep 3 m).replicate 2
          | ⟨1, _⟩ => (hasDynkinIndex_suFundPlusTrivialRep 3 m).replicate 2,
      hdim, hgf, htr, hch, hmin, fun h12 ↦ by exfalso; omega⟩
  · rcases table2_distinct_model_witness (suFundPlusTrivialRep 3 1)
      (replicateRep 4 (suFundPlusTrivialRep 3 1)) (hasDynkinIndex_suFundPlusTrivialRep 3 1)
      ((hasDynkinIndex_suFundPlusTrivialRep 3 1).replicate 4)
      4 16 15
      (by rw [repDim_suFundPlusTrivialRep]; norm_num)
      (by rw [repDim_replicateRep, repDim_suFundPlusTrivialRep]; norm_num)
      (by norm_num) (by norm_num) (by ring) hrow.2.2.1.symm with
      ⟨p, q, hdim, hgf, htr, hch, hmin, hnl⟩
    exact ⟨3, _, _, _, _, ![1, 4], p, q,
      fun | ⟨0, _⟩ => hasDynkinIndex_suFundPlusTrivialRep 3 1
          | ⟨1, _⟩ => (hasDynkinIndex_suFundPlusTrivialRep 3 1).replicate 4,
      hdim, hgf, htr, hch, hmin, hnl⟩
  · rcases table2_distinct_model_witness (replicateRep 2 (suFundPlusTrivialRep 3 1))
      (replicateRep 3 (suFundPlusTrivialRep 3 1))
      ((hasDynkinIndex_suFundPlusTrivialRep 3 1).replicate 2)
      ((hasDynkinIndex_suFundPlusTrivialRep 3 1).replicate 3)
      8 12 15
      (by rw [repDim_replicateRep, repDim_suFundPlusTrivialRep]; norm_num)
      (by rw [repDim_replicateRep, repDim_suFundPlusTrivialRep]; norm_num)
      (by norm_num) (by norm_num) (by ring) hrow.2.2.1.symm with
      ⟨p, q, hdim, hgf, htr, hch, hmin, hnl⟩
    exact ⟨3, _, _, _, _, ![2, 3], p, q,
      fun | ⟨0, _⟩ => (hasDynkinIndex_suFundPlusTrivialRep 3 1).replicate 2
          | ⟨1, _⟩ => (hasDynkinIndex_suFundPlusTrivialRep 3 1).replicate 3,
      hdim, hgf, htr, hch, hmin, hnl⟩
  · rcases table2_equal_model_witness (suFundPlusTrivialRep 5 m)
      (hasDynkinIndex_suFundPlusTrivialRep 5 m) (5 + (m : ℤ))
      (by rw [repDim_suFundPlusTrivialRep]; push_cast; ring) with
      ⟨hdim, hgf, htr, hch, hmin⟩
    exact ⟨5, _, _, _, _, ![1, 1], ![1, -1], ![0, 0],
      fun | ⟨0, _⟩ => hasDynkinIndex_suFundPlusTrivialRep 5 m
          | ⟨1, _⟩ => hasDynkinIndex_suFundPlusTrivialRep 5 m,
      hdim, hgf, htr, hch, hmin, fun h12 ↦ by exfalso; omega⟩
  · rcases table2_distinct_model_witness (suFundPlusTrivialRep 5 m)
      (replicateRep 2 (suFundPlusTrivialRep 5 m)) (hasDynkinIndex_suFundPlusTrivialRep 5 m)
      ((hasDynkinIndex_suFundPlusTrivialRep 5 m).replicate 2)
      (5 + (m : ℤ)) (2 * (5 + (m : ℤ))) 9
      (by rw [repDim_suFundPlusTrivialRep]; push_cast; ring)
      (by rw [repDim_replicateRep, repDim_suFundPlusTrivialRep]; push_cast; ring)
      (by omega) (by omega) (by ring) hrow.2.2.1.symm with
      ⟨p, q, hdim, hgf, htr, hch, hmin, hnl⟩
    exact ⟨5, _, _, _, _, ![1, 2], p, q,
      fun | ⟨0, _⟩ => hasDynkinIndex_suFundPlusTrivialRep 5 m
          | ⟨1, _⟩ => (hasDynkinIndex_suFundPlusTrivialRep 5 m).replicate 2,
      hdim, hgf, htr, hch, hmin, hnl⟩
  · rcases table2_distinct_model_witness (suFundPlusTrivialRep 5 1)
      (replicateRep 3 (suFundPlusTrivialRep 5 1)) (hasDynkinIndex_suFundPlusTrivialRep 5 1)
      ((hasDynkinIndex_suFundPlusTrivialRep 5 1).replicate 3)
      6 18 12
      (by rw [repDim_suFundPlusTrivialRep]; norm_num)
      (by rw [repDim_replicateRep, repDim_suFundPlusTrivialRep]; norm_num)
      (by norm_num) (by norm_num) (by ring) hrow.2.2.1.symm with
      ⟨p, q, hdim, hgf, htr, hch, hmin, hnl⟩
    exact ⟨5, _, _, _, _, ![1, 3], p, q,
      fun | ⟨0, _⟩ => hasDynkinIndex_suFundPlusTrivialRep 5 1
          | ⟨1, _⟩ => (hasDynkinIndex_suFundPlusTrivialRep 5 1).replicate 3,
      hdim, hgf, htr, hch, hmin, hnl⟩
  · rcases table2_equal_model_witness (replicateRep 2 (suFundPlusTrivialRep 5 1))
      ((hasDynkinIndex_suFundPlusTrivialRep 5 1).replicate 2) 12
      (by rw [repDim_replicateRep, repDim_suFundPlusTrivialRep]; norm_num) with
      ⟨hdim, hgf, htr, hch, hmin⟩
    exact ⟨5, _, _, _, _, ![2, 2], ![1, -1], ![0, 0],
      fun | ⟨0, _⟩ => (hasDynkinIndex_suFundPlusTrivialRep 5 1).replicate 2
          | ⟨1, _⟩ => (hasDynkinIndex_suFundPlusTrivialRep 5 1).replicate 2,
      hdim, hgf, htr, hch, hmin, fun h12 ↦ by exfalso; omega⟩
  · rcases table2_distinct_model_witness (suFundRep 5) su5AntisymPlus5TrivialRep
      (hasDynkinIndex_suFundRep 5) hasDynkinIndex_su5AntisymPlus5TrivialRep
      5 15 12
      (by rw [repDim_suFundRep]; norm_num)
      (by rw [repDim_su5AntisymPlus5TrivialRep]; norm_num)
      (by norm_num) (by norm_num) (by ring) hrow.2.2.1.symm with
      ⟨p, q, hdim, hgf, htr, hch, hmin, hnl⟩
    exact ⟨5, _, _, _, _, ![1, 3], p, q,
      fun | ⟨0, _⟩ => hasDynkinIndex_suFundRep 5
          | ⟨1, _⟩ => hasDynkinIndex_su5AntisymPlus5TrivialRep,
      hdim, hgf, htr, hch, hmin, hnl⟩

end TwoFlavorAxion

/-! ### 3. Models with `n_f = 3` and beyond (`\label{eq:pqntr}`–`\label{eq:clm2}`) -/

section GeneralFlavorAxion

/-- Linear form `J_i(κ) = D_{ν-1,ν} (κ_i d_ν - d_i κ_ν) - D_{i,ν} (κ_{ν-1} d_ν - d_{ν-1} κ_ν)`
(`\label{eq:n3si}`, eq. (685)). -/
def generalOperatorJ {ν : ℕ} (d T : Fin ν → ℤ) (hν : 0 < ν)
    (κ : Fin ν → ℤ) (i : Fin (ν - 2)) : ℤ :=
  dynkinDet (d (finPenult₁ hν)) (T (finPenult₁ hν)) (d (finLast₁ hν)) (T (finLast₁ hν)) *
    (κ (finCast₂ i) * d (finLast₁ hν) - d (finCast₂ i) * κ (finLast₁ hν)) -
  dynkinDet (d (finCast₂ i)) (T (finCast₂ i)) (d (finLast₁ hν)) (T (finLast₁ hν)) *
    (κ (finPenult₁ hν) * d (finLast₁ hν) - d (finPenult₁ hν) * κ (finLast₁ hν))

@[simp, grind =]
theorem generalOperatorJ_apply {ν : ℕ} (d T : Fin ν → ℤ) (hν : 0 < ν)
    (κ : Fin ν → ℤ) (i : Fin (ν - 2)) :
    generalOperatorJ d T hν κ i =
      dynkinDet (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)
          (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩) *
        (κ ⟨i.1, by omega⟩ * d ⟨ν - 1, by omega⟩ - d ⟨i.1, by omega⟩ * κ ⟨ν - 1, by omega⟩) -
      dynkinDet (d ⟨i.1, by omega⟩) (T ⟨i.1, by omega⟩)
          (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩) *
        (κ ⟨ν - 2, by omega⟩ * d ⟨ν - 1, by omega⟩ -
          d ⟨ν - 2, by omega⟩ * κ ⟨ν - 1, by omega⟩) := by
  rw [generalOperatorJ]

private lemma last_elim_sum_identity {ν : ℕ} (d p q : Fin ν → ℤ) (hν : 0 < ν)
    (hlin_d : ∑ i : Fin ν, (p i + q i) * d i = 0) (κ : Fin ν → ℤ) :
    d (finLast₁ hν) * (∑ i : Fin ν, κ i * (p i + q i)) =
      ∑ i : Fin (ν - 1), (p (finCast₁ i) + q (finCast₁ i)) *
        (κ (finCast₁ i) * d (finLast₁ hν) - d (finCast₁ i) * κ (finLast₁ hν)) := by
  have hlast : (p (finLast₁ hν) + q (finLast₁ hν)) * d (finLast₁ hν) =
      -(∑ i : Fin (ν - 1), (p (finCast₁ i) + q (finCast₁ i)) * d (finCast₁ i)) := by
    have h := hlin_d; rw [sum_fin_split_last₁ hν] at h; linarith
  rw [sum_fin_split_last₁ hν, mul_add,
    show d (finLast₁ hν) * (κ (finLast₁ hν) * (p (finLast₁ hν) + q (finLast₁ hν))) =
      κ (finLast₁ hν) * ((p (finLast₁ hν) + q (finLast₁ hν)) * d (finLast₁ hν)) from by ring,
    hlast, mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma dynkin_elim_sum_identity {ν : ℕ} (d T l : Fin ν → ℤ) (hν2 : 2 ≤ ν)
    (m : Fin (ν - 1) → ℤ)
    (hDynkin : ∑ i : Fin (ν - 1), dynkinDet (d (finCast₁ i)) (T (finCast₁ i))
      (d (finLast₁ (by omega))) (T (finLast₁ (by omega))) * (l (finCast₁ i) + m i) = 0)
    (κ : Fin ν → ℤ) :
    let hν : 0 < ν := by omega
    dynkinDet (d (finPenult₁ hν)) (T (finPenult₁ hν)) (d (finLast₁ hν)) (T (finLast₁ hν)) *
      (∑ i : Fin (ν - 1), (l (finCast₁ i) + m i) *
        (κ (finCast₁ i) * d (finLast₁ hν) - d (finCast₁ i) * κ (finLast₁ hν))) =
      ∑ i : Fin (ν - 2), (l (finCast₂ i) + m (finCast₁₂ i)) * generalOperatorJ d T hν κ i := by
  intro hν; set last := finLast₁ hν; set penult := finPenult₁ hν
  set Dpen := dynkinDet (d penult) (T penult) (d last) (T last)
  have hpen : Dpen * (l penult + m (finLastSub₁ hν2)) = -(∑ i : Fin (ν - 2),
      dynkinDet (d (finCast₂ i)) (T (finCast₂ i)) (d last) (T last) *
        (l (finCast₂ i) + m (finCast₁₂ i))) := by
    have h := hDynkin; rw [sum_fin_sub_split_last hν2] at h; dsimp only [Dpen]; linarith
  rw [sum_fin_sub_split_last hν2, mul_add]
  change _ + Dpen * ((l penult + m (finLastSub₁ hν2)) *
    (κ penult * d last - d penult * κ last)) = _
  rw [← mul_assoc Dpen, hpen, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [Dpen, penult, last]; rw [generalOperatorJ_apply]; ring

/-- Single-insertion neutrality (`\label{eq:pqntr}`, eq. (620)) after eliminating `p_ν + q_ν`. -/
theorem general_pq_neutral_iff {ν : ℕ} (d p q l : Fin ν → ℤ) (hν : 0 < ν)
    (hd_last : d ⟨ν - 1, by omega⟩ ≠ 0) (m : Fin (ν - 1) → ℤ) (c : ℤ) (hc : c ≠ 0)
    (hlin_d : ∑ i : Fin ν, (p i + q i) * d i = 0)
    (hparam : ∀ i : Fin (ν - 1), p ⟨i.1, by omega⟩ + q ⟨i.1, by omega⟩ =
      c * (l ⟨i.1, by omega⟩ + m i))
    (κ : Fin ν → ℤ) :
    IsSingleInsertionNeutral p q κ ↔
      ∑ i : Fin (ν - 1), (l ⟨i.1, by omega⟩ + m i) *
        (κ ⟨i.1, by omega⟩ * d ⟨ν - 1, by omega⟩ - d ⟨i.1, by omega⟩ * κ ⟨ν - 1, by omega⟩) =
        0 := by
  have hmul : d (finLast₁ hν) * (∑ i : Fin ν, κ i * (p i + q i)) =
      c * (∑ i : Fin (ν - 1), (l (finCast₁ i) + m i) *
        (κ (finCast₁ i) * d (finLast₁ hν) - d (finCast₁ i) * κ (finLast₁ hν))) := by
    rw [last_elim_sum_identity d p q hν hlin_d κ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hparam i]; ring
  rw [isSingleInsertionNeutral_iff]
  refine ⟨fun h0 ↦ (mul_eq_zero.mp (by rw [← hmul, h0, mul_zero])).resolve_left hc,
    fun hred ↦ mul_left_cancel₀ hd_last (by rw [hmul, hred, mul_zero, mul_zero])⟩

/-- Reduced single-insertion equation (`\label{eq:lmq}`, eq. (630)) via Dynkin elimination. -/
theorem general_pq_neutral_reduced_iff {ν : ℕ} (d T l : Fin ν → ℤ) (hν2 : 2 ≤ ν)
    (m : Fin (ν - 1) → ℤ)
    (hD_last : dynkinDet (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)
      (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩) ≠ 0)
    (hDynkin : ∑ i : Fin (ν - 1), dynkinDet (d ⟨i.1, by omega⟩) (T ⟨i.1, by omega⟩)
      (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩) * (l ⟨i.1, by omega⟩ + m i) = 0)
    (κ : Fin ν → ℤ) :
    let hν : 0 < ν := by omega
    (∑ i : Fin (ν - 1), (l ⟨i.1, by omega⟩ + m i) *
      (κ ⟨i.1, by omega⟩ * d ⟨ν - 1, by omega⟩ - d ⟨i.1, by omega⟩ * κ ⟨ν - 1, by omega⟩) =
        0) ↔
    (∑ i : Fin (ν - 2), (l ⟨i.1, by omega⟩ + m ⟨i.1, by omega⟩) *
      generalOperatorJ d T hν κ i = 0) := by
  intro hν; have hid := dynkin_elim_sum_identity d T l hν2 m hDynkin κ
  exact ⟨fun h0 ↦ by rw [← hid, h0, mul_zero],
    fun hred ↦ mul_left_cancel₀ hD_last (by rw [hid, hred, mul_zero])⟩

/-- Three-flavor single-insertion Diophantine equation (`\label{eq:n3k}`, eq. (634)). -/
theorem threeFlavor_pq_neutral_iff (d₁ d₂ d₃ T₁ T₂ T₃ l₁ m₁ κ₁ κ₂ κ₃ : ℤ)
    (hd₃ : d₃ ≠ 0) (hlm₁ : l₁ + m₁ ≠ 0) :
    (l₁ + m₁) * generalOperatorJ ![d₁, d₂, d₃] ![T₁, T₂, T₃] (by omega : 0 < 3)
      ![κ₁, κ₂, κ₃] ⟨0, by omega⟩ = 0 ↔
      κ₁ * dynkinDet d₂ T₂ d₃ T₃ + κ₂ * dynkinDet d₃ T₃ d₁ T₁ +
        κ₃ * dynkinDet d₁ T₁ d₂ T₂ = 0 := by
  have hJ : generalOperatorJ ![d₁, d₂, d₃] ![T₁, T₂, T₃] (by omega : 0 < 3)
      ![κ₁, κ₂, κ₃] ⟨0, by omega⟩ = d₃ * (κ₁ * dynkinDet d₂ T₂ d₃ T₃ +
        κ₂ * dynkinDet d₃ T₃ d₁ T₁ + κ₃ * dynkinDet d₁ T₁ d₂ T₂) := by
    rw [generalOperatorJ_apply]; change dynkinDet d₂ T₂ d₃ T₃ * (κ₁ * d₃ - d₁ * κ₃) -
      dynkinDet d₁ T₁ d₃ T₃ * (κ₂ * d₃ - d₂ * κ₃) = _; simp only [dynkinDet_apply]; ring
  rw [hJ, mul_eq_zero, mul_eq_zero]
  exact ⟨fun h ↦ (h.resolve_left hlm₁).resolve_left hd₃, fun h ↦ Or.inr (Or.inr h)⟩

/-- Soundness of the Bézout parametrization (eqs. (638)–(648)) of `κ₁ D₂₃ + κ₂ D₃₁ + κ₃ D₁₂ = 0`. -/
theorem threeFlavor_pq_bezout_sound {D₁₂ D₂₃ D₃₁ E x₀ y₀ : ℤ}
    (hbez : D₂₃ * x₀ + D₃₁ * y₀ = E) (h₁ h₂ : ℤ) :
    (-D₁₂ * (x₀ * h₁ + D₃₁ * h₂)) * D₂₃ + (-D₁₂ * (y₀ * h₁ - D₂₃ * h₂)) * D₃₁ +
      (E * h₁) * D₁₂ = 0 := by
  linear_combination -D₁₂ * h₁ * hbez

/-- Projective completeness of the Bézout parametrization (eqs. (638)–(648)). -/
theorem threeFlavor_pq_bezout_complete {D₁₂ D₂₃ D₃₁ E x₀ y₀ κ₁ κ₂ κ₃ : ℤ}
    (hbez : D₂₃ * x₀ + D₃₁ * y₀ = E) (hsol : κ₁ * D₂₃ + κ₂ * D₃₁ + κ₃ * D₁₂ = 0) :
    let h₁ : ℤ := D₁₂ * κ₃; let h₂ : ℤ := x₀ * κ₂ - y₀ * κ₁
    E * D₁₂ * κ₁ = -D₁₂ * (x₀ * h₁ + D₃₁ * h₂) ∧
    E * D₁₂ * κ₂ = -D₁₂ * (y₀ * h₁ - D₂₃ * h₂) ∧ E * D₁₂ * κ₃ = E * h₁ := by
  intro h₁ h₂
  refine ⟨by dsimp only [h₁, h₂]; linear_combination -D₁₂ * κ₁ * hbez + x₀ * D₁₂ * hsol,
    by dsimp only [h₁, h₂]; linear_combination -D₁₂ * κ₂ * hbez + y₀ * D₁₂ * hsol,
    by dsimp only [h₁]; ring⟩

/-- Upper bound `Δ_s ≤ 3 (d₁ + d₂ + d₃) / gcd(d₁, d₂, d₃)` (eq. (651)) for `n_f = 3`. -/
theorem threeFlavor_pq_dim_upper_bound {d₁ d₂ d₃ T₁ T₂ T₃ Δs : ℤ} {p q : Fin 3 → ℤ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hneut : ∀ κ : Fin 3 → ℤ, κ 0 * dynkinDet d₂ T₂ d₃ T₃ + κ 1 * dynkinDet d₃ T₃ d₁ T₁ +
      κ 2 * dynkinDet d₁ T₁ d₂ T₂ = 0 → IsSingleInsertionNeutral p q κ)
    (hmin : IsMinimalSingleInsertionDim p q Δs) :
    Δs ≤ 3 * (d₁ + d₂ + d₃) / ((Nat.gcd d₁.natAbs (Nat.gcd d₂.natAbs d₃.natAbs) : ℕ) : ℤ) := by
  set g : ℤ := ((Nat.gcd d₁.natAbs (Nat.gcd d₂.natAbs d₃.natAbs) : ℕ) : ℤ)
  have hg_pos : 0 < g := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hd₁.ne'))
  have hg_d₁ : g ∣ d₁ := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hg_d₂ : g ∣ d₂ :=
    Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hg_d₃ : g ∣ d₃ :=
    Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  let κ₀ : Fin 3 → ℤ := ![d₁ / g, d₂ / g, d₃ / g]
  have hκ₀_ne : κ₀ ≠ 0 := fun h0 ↦ by
    have h0' := congrFun h0 0; change d₁ / g = 0 at h0'
    have := Int.ediv_pos_of_pos_of_dvd hd₁ hg_pos.le hg_d₁; omega
  have hκ₀_eq : κ₀ 0 * dynkinDet d₂ T₂ d₃ T₃ + κ₀ 1 * dynkinDet d₃ T₃ d₁ T₁ +
      κ₀ 2 * dynkinDet d₁ T₁ d₂ T₂ = 0 := mul_left_cancel₀ hg_pos.ne' (by
    change g * ((d₁ / g) * _ + (d₂ / g) * _ + (d₃ / g) * _) = _
    linear_combination dynkinDet_cyclic d₁ d₂ d₃ T₁ T₂ T₃ +
      dynkinDet d₂ T₂ d₃ T₃ * Int.mul_ediv_cancel' hg_d₁ +
      dynkinDet d₃ T₃ d₁ T₁ * Int.mul_ediv_cancel' hg_d₂ +
      dynkinDet d₁ T₁ d₂ T₂ * Int.mul_ediv_cancel' hg_d₃)
  have hκ₀_dim : singleInsertionDim κ₀ = 3 * (d₁ + d₂ + d₃) / g := by
    rw [singleInsertionDim_apply, Fin.sum_univ_three]
    change 3 * (|d₁ / g| + |d₂ / g| + |d₃ / g|) = _
    rw [abs_of_pos (Int.ediv_pos_of_pos_of_dvd hd₁ hg_pos.le hg_d₁),
      abs_of_pos (Int.ediv_pos_of_pos_of_dvd hd₂ hg_pos.le hg_d₂),
      abs_of_pos (Int.ediv_pos_of_pos_of_dvd hd₃ hg_pos.le hg_d₃)]
    rw [show 3 * (d₁ + d₂ + d₃) = g * (3 * (d₁ / g + d₂ / g + d₃ / g)) from by
        linear_combination -3 * Int.mul_ediv_cancel' hg_d₁ -
          3 * Int.mul_ediv_cancel' hg_d₂ - 3 * Int.mul_ediv_cancel' hg_d₃,
      Int.mul_ediv_cancel_left _ hg_pos.ne']
  rw [← hκ₀_dim]; exact hmin.2 κ₀ hκ₀_ne (hneut κ₀ hκ₀_eq)

/-- Minimum single-insertion dimension `Δ_s = 12` for `SU(5)_GUT` with `(1, 5̄, 10)` or
`(1, 5, 10)` (eqs. (655)–(660)). -/
theorem su5_gut_1_5bar_10_min_dim :
    (∀ κ : Fin 3 → ℤ, κ ≠ 0 → 5 * κ 0 - 3 * κ 1 + κ 2 = 0 → 12 ≤ singleInsertionDim κ) ∧
    (5 * (![1, 2, 1] : Fin 3 → ℤ) 0 - 3 * ![1, 2, 1] 1 + ![1, 2, 1] 2 = 0 ∧
      singleInsertionDim (![1, 2, 1] : Fin 3 → ℤ) = 12) ∧
    (5 * (![1, 1, -2] : Fin 3 → ℤ) 0 - 3 * ![1, 1, -2] 1 + ![1, 1, -2] 2 = 0 ∧
      singleInsertionDim (![1, 1, -2] : Fin 3 → ℤ) = 12) ∧
    (5 * (![0, 1, 3] : Fin 3 → ℤ) 0 - 3 * ![0, 1, 3] 1 + ![0, 1, 3] 2 = 0 ∧
      singleInsertionDim (![0, 1, 3] : Fin 3 → ℤ) = 12) := by
  refine ⟨fun κ hκ_ne heq ↦ ?_,
    ⟨by decide, by rw [singleInsertionDim_apply, Fin.sum_univ_three]; decide⟩,
    ⟨by decide, by rw [singleInsertionDim_apply, Fin.sum_univ_three]; decide⟩,
    ⟨by decide, by rw [singleInsertionDim_apply, Fin.sum_univ_three]; decide⟩⟩
  rw [singleInsertionDim_apply, Fin.sum_univ_three]
  exact ternary_min_l1 5 (-3) 1 3 (by norm_num) (by decide) κ hκ_ne (by linarith)

/-! ### Table 3 (`\label{tab:nf3}`, lines 663–680): `n_f = 3` irreducible composite axion models -/

/-- Entry of Table 3 (`\label{tab:nf3}`, lines 663–680). -/
structure Table3Entry where
  /-- Confining SM or GUT gauge group label (`SU(3)_c` or `SU(5)_GUT`). -/
  gaugeGroup : String
  /-- First `G_SM` representation label `r₁`. -/
  labelR₁ : String
  /-- Second `G_SM` representation label `r₂`. -/
  labelR₂ : String
  /-- Third `G_SM` representation label `r₃`. -/
  labelR₃ : String
  /-- Dimension `d₁ = dim(r₁)`. -/
  d₁ : ℤ
  /-- Dimension `d₂ = dim(r₂)`. -/
  d₂ : ℤ
  /-- Dimension `d₃ = dim(r₃)`. -/
  d₃ : ℤ
  /-- Normalized Dynkin index `T₁ = T(r₁)`. -/
  T₁ : ℤ
  /-- Normalized Dynkin index `T₂ = T(r₂)`. -/
  T₂ : ℤ
  /-- Normalized Dynkin index `T₃ = T(r₃)`. -/
  T₃ : ℤ
  /-- Antisymmetric Dynkin-dimension determinant `D₁₂ = d₁ T₂ - d₂ T₁`. -/
  D₁₂ : ℤ
  /-- Antisymmetric Dynkin-dimension determinant `D₂₃ = d₂ T₃ - d₃ T₂`. -/
  D₂₃ : ℤ
  /-- Antisymmetric Dynkin-dimension determinant `D₃₁ = d₃ T₁ - d₁ T₃`. -/
  D₃₁ : ℤ
  /-- Maximal single-insertion Peccei–Quinn violating dimension `Δ_PQ^max`. -/
  deltaPQMax : ℤ
  /-- Minimal single-insertion exponent triple `(κ₁, κ₂, κ₃)` attaining `Δ_PQ^max`. -/
  witnessKappa : Fin 3 → ℤ

/-- All 7 models of Table 3 (`\label{tab:nf3}`, lines 668–677). -/
def table3Entries : List Table3Entry :=
  [ ⟨"SU(3)_c", "1", "3", "6", 1, 3, 6, 0, 1, 5, 1, 9, -5, 12, ![1, 2, 1]⟩,
    ⟨"SU(3)_c", "8", "3", "6", 8, 3, 6, 6, 1, 5, -10, 9, -4, 15, ![2, 2, 1]⟩,
    ⟨"SU(3)_c", "1", "3", "8", 1, 3, 8, 0, 1, 6, 1, 10, -6, 15, ![1, 2, 2]⟩,
    ⟨"SU(3)_c", "1", "6", "8", 1, 6, 8, 0, 5, 6, 5, -4, -6, 12, ![1, 1, 2]⟩,
    ⟨"SU(5)_GUT", "1", "5̄", "10", 1, 5, 10, 0, 1, 3, 1, 5, -3, 12, ![1, 2, 1]⟩,
    ⟨"SU(5)_GUT", "1", "5̄", "15", 1, 5, 15, 0, 1, 7, 1, 20, -7, 15, ![1, 3, 1]⟩,
    ⟨"SU(5)_GUT", "1", "10", "15", 1, 10, 15, 0, 3, 7, 3, 25, -7, 18, ![1, 4, 1]⟩ ]

/-- Definitional unfolding lemma for `table3Entries`. -/
theorem table3Entries_def :
    table3Entries =
      [ ⟨"SU(3)_c", "1", "3", "6", 1, 3, 6, 0, 1, 5, 1, 9, -5, 12, ![1, 2, 1]⟩,
        ⟨"SU(3)_c", "8", "3", "6", 8, 3, 6, 6, 1, 5, -10, 9, -4, 15, ![2, 2, 1]⟩,
        ⟨"SU(3)_c", "1", "3", "8", 1, 3, 8, 0, 1, 6, 1, 10, -6, 15, ![1, 2, 2]⟩,
        ⟨"SU(3)_c", "1", "6", "8", 1, 6, 8, 0, 5, 6, 5, -4, -6, 12, ![1, 1, 2]⟩,
        ⟨"SU(5)_GUT", "1", "5̄", "10", 1, 5, 10, 0, 1, 3, 1, 5, -3, 12, ![1, 2, 1]⟩,
        ⟨"SU(5)_GUT", "1", "5̄", "15", 1, 5, 15, 0, 1, 7, 1, 20, -7, 15, ![1, 3, 1]⟩,
        ⟨"SU(5)_GUT", "1", "10", "15", 1, 10, 15, 0, 3, 7, 3, 25, -7, 18, ![1, 4, 1]⟩ ] := by
  rw [table3Entries]

/-- Verification of all 7 models of Table 3 (`\label{tab:nf3}`, lines 668–677). -/
theorem table3_all_rows_verified :
    ∀ e ∈ table3Entries, dynkinDet e.d₁ e.T₁ e.d₂ e.T₂ = e.D₁₂ ∧
      dynkinDet e.d₂ e.T₂ e.d₃ e.T₃ = e.D₂₃ ∧ dynkinDet e.d₃ e.T₃ e.d₁ e.T₁ = e.D₃₁ ∧
      e.witnessKappa ≠ 0 ∧
      e.witnessKappa 0 * e.D₂₃ + e.witnessKappa 1 * e.D₃₁ + e.witnessKappa 2 * e.D₁₂ = 0 ∧
      singleInsertionDim e.witnessKappa = e.deltaPQMax ∧
      (∀ κ : Fin 3 → ℤ, κ ≠ 0 →
        κ 0 * e.D₂₃ + κ 1 * e.D₃₁ + κ 2 * e.D₁₂ = 0 → e.deltaPQMax ≤ singleInsertionDim κ) := by
  intro e he
  rw [table3Entries_def] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
    refine ⟨by simp [dynkinDet_apply], by simp [dynkinDet_apply], by simp [dynkinDet_apply],
      fun h0 ↦ by have h0' := congrFun h0 0; simp at h0',
      by decide, by rw [singleInsertionDim_apply, Fin.sum_univ_three]; decide,
      fun κ hκ_ne heq ↦ ?_⟩ <;>
    rw [singleInsertionDim_apply, Fin.sum_univ_three]
  · exact ternary_min_l1 9 (-5) 1 3 (by norm_num) (by decide) κ hκ_ne heq
  · exact ternary_min_l1 9 (-4) (-10) 4 (by norm_num) (by decide) κ hκ_ne heq
  · exact ternary_min_l1 10 (-6) 1 4 (by norm_num) (by decide) κ hκ_ne heq
  · exact ternary_min_l1 (-4) (-6) 5 3 (by norm_num) (by decide) κ hκ_ne heq
  · exact ternary_min_l1 5 (-3) 1 3 (by norm_num) (by decide) κ hκ_ne heq
  · exact ternary_min_l1 20 (-7) 1 4 (by norm_num) (by decide) κ hκ_ne heq
  · exact ternary_min_l1 25 (-7) 3 5 (by norm_num) (by decide) κ hκ_ne heq

/-- Representation-theoretic link for all 7 models of Table 3. -/
theorem table3_concrete_reps :
    ((repDim (suTrivialRep 3) : ℤ) = 1 ∧ HasDynkinIndex (suTrivialRep 3) (suFundTraceForm 3) 0) ∧
    ((repDim (suFundRep 3) : ℤ) = 3 ∧ HasDynkinIndex (suFundRep 3) (suFundTraceForm 3) 1) ∧
    ((repDim (suSymRep 3) : ℤ) = 6 ∧ HasDynkinIndex (suSymRep 3) (suFundTraceForm 3) 5) ∧
    ((repDim (suAdjointRep 3) : ℤ) = 8 ∧ HasDynkinIndex (suAdjointRep 3) (suFundTraceForm 3) 6) ∧
    ((repDim (suTrivialRep 5) : ℤ) = 1 ∧ HasDynkinIndex (suTrivialRep 5) (suFundTraceForm 5) 0) ∧
    ((repDim (suAntiFundRep 5) : ℤ) = 5 ∧
      HasDynkinIndex (suAntiFundRep 5) (suFundTraceForm 5) 1) ∧
    ((repDim (suAntisymRep 5) : ℤ) = 10 ∧
      HasDynkinIndex (suAntisymRep 5) (suFundTraceForm 5) 3) ∧
    ((repDim (suSymRep 5) : ℤ) = 15 ∧ HasDynkinIndex (suSymRep 5) (suFundTraceForm 5) 7) := by
  simp only [repDim_suTrivialRep, repDim_suFundRep, repDim_suSymRep, repDim_suAdjointRep,
    repDim_suAntiFundRep, repDim_suAntisymRep]
  exact ⟨⟨by decide, hasDynkinIndex_suTrivialRep 3⟩, ⟨by decide, hasDynkinIndex_suFundRep 3⟩,
    ⟨by decide, hasDynkinIndex_suSymRep 3⟩, ⟨by decide, hasDynkinIndex_suAdjointRep 3⟩,
    ⟨by decide, hasDynkinIndex_suTrivialRep 5⟩, ⟨by decide, hasDynkinIndex_suAntiFundRep 5⟩,
    ⟨by decide, hasDynkinIndex_suAntisymRep 5 (by decide)⟩, ⟨by decide, hasDynkinIndex_suSymRep 5⟩⟩
end GeneralFlavorAxion

end Papers.arxiv_2205_03428
