module

public import Papers.arxiv_2201_07405.Localization

/-!
# Counterexample for the Literal `‖D - D'‖_0` Exponent in Corollary 2.3 (`\label{mthm3}`)

Statement-level counterexample refuting the literal exponent `1 / (s - d/2 - 5δ - α₀)` on
`‖D - D'‖_0` in Corollary 2.3 (`\label{mthm3}`, line 361 of
`main.tex`) when `0 < s - d/2 - 5δ - α₀ < 1`, constructed on a real
symmetric nearest-neighbor hopping profile satisfying `φ 0 = 0` and `|φ k| ≤ ‖k‖^{-s}`, via a
Sherman–Morrison rank-1 resolvent computation.

## Main declarations

- `Papers.«arxiv-2201.07405».not_mthm3_literal_Ddiff_exponent_fin1`.

## Source correspondence

- `main.tex`, Section 2.5, Corollary 2.3 (`\label{mthm3}`, line 361).

## Formalization notes

- In Corollary 2.3 (`\label{mthm3}`, line 361), the diagonal shift bound is stated with exponent
  `1 / (s - d/2 - 5δ - α₀)`, which exceeds `2` when `0 < s - d/2 - 5δ - α₀ < 1/2`. Even for even
  zero-diagonal nearest-neighbor hopping `φ(±1) = ε`, `φ(0) = 0`, second-order eigenvalue shift
  forces `‖D' - D‖_0 = Ω(ε^2)`, refuting `O(ε^4)` at `s - d/2 - 5δ - α₀ = 1/4`
  (`not_mthm3_literal_Ddiff_exponent_fin1`). The sharp unconditional linear bound is proved in
  `powerLaw_localization_inverse` (`Localization.lean`).
-/

@[expose] public section

open scoped BoundedContinuousFunction Topology
open Filter

namespace Papers.arxiv_2201_07405

local notation "ℓ²(" d ")" => lp (fun _ : Fin d → ℤ ↦ ℂ) 2

section CorollaryErratum

private noncomputable def boundedDiagCLM_loc {d : ℕ} (m : (Fin d → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i, ‖m i‖ ≤ C) : ℓ²(d) →L[ℂ] ℓ²(d) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun i ↦ m i * u i, by
        change Memℓp (fun i ↦ m i * u i) 2
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        have hdom : Summable fun i : Fin d → ℤ ↦ C ^ 2 * ‖u i‖ ^ 2 := by
          have hu := lp.memℓp u
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hu
          simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hu
          exact hu.mul_left (C ^ 2)
        refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) hdom
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm i) 2) (sq_nonneg _)⟩
      map_add' := fun u v ↦ by ext i; change m i * (u i + v i) = m i * u i + m i * v i; ring
      map_smul' := fun c u ↦ by ext i; change m i * (c * u i) = c * (m i * u i); ring }
    C fun u ↦ by
      have hu := lp.memℓp u
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hu
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hu
      have hsq : ∀ v : ℓ²(d), ‖v‖ ^ 2 = ∑' i : Fin d → ℤ, ‖v i‖ ^ 2 := fun v ↦ by
        rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
        simp only [ENNReal.toReal_ofNat, one_div, Real.rpow_two]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
        norm_num
      refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg u))
      rw [hsq, mul_pow, hsq, ← tsum_mul_left]
      have hlhs : Summable fun i : Fin d → ℤ ↦ ‖m i * u i‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ by
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hm i) 2) (sq_nonneg _))
          (hu.mul_left (C ^ 2))
      refine Summable.tsum_le_tsum (fun i ↦ ?_) hlhs (hu.mul_left (C ^ 2))
      change ‖m i * u i‖ ^ 2 ≤ C ^ 2 * ‖u i‖ ^ 2
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm i) 2) (sq_nonneg _)

/-- Sherman–Morrison rank-1 resolvent perturbation at site `0`: if `p'` and `q` agree outside `0`,
`R₀` is the resolvent of `H₀ = T + diag(q)` at `z`, and `Δ = 1 - (p' 0 - q 0) * (R₀ δ₀) 0 ≠ 0`,
then `z ∈ (T + diag(p')).resolventSet`. -/
private lemma mem_resolventSet_of_rankOne_diag_perturb {d : ℕ} {T : ℓ²(d) →L[ℂ] ℓ²(d)}
    {p' q : (Fin d → ℤ) → ℂ} {z : ℂ} {R₀ : ℓ²(d) →L[ℂ] ℓ²(d)}
    (hq : ∀ i, i ≠ 0 → p' i = q i)
    (hR₀ : (perturbedDiagPMap T q).IsResolventAt z R₀)
    (hΔ : 1 - (p' 0 - q 0) * (R₀ (lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 0 (1 : ℂ))) 0 ≠ 0) :
    z ∈ (perturbedDiagPMap T p').resolventSet := by
  let δ₀ : ℓ²(d) := lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 0 (1 : ℂ)
  let α : ℂ := p' 0 - q 0
  let v₀ : ℓ²(d) := R₀ δ₀
  let Δ : ℂ := 1 - α * v₀ 0
  have hdom_eq : ∀ u : ℓ²(d), u ∈ (perturbedDiagPMap T p').domain ↔
      u ∈ (perturbedDiagPMap T q).domain := fun u ↦ by
    rw [perturbedDiagPMap_domain, perturbedDiagPMap_domain,
      MeasureTheory.mem_lpDiagonalOpDomain_iff, MeasureTheory.mem_lpDiagonalOpDomain_iff]
    have hdiff : (fun i ↦ p' i * u i) - (fun i ↦ q i * u i) =
        (((α * u 0) • δ₀ : ℓ²(d)) : (Fin d → ℤ) → ℂ) := by
      ext i; simp only [Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, δ₀]
      by_cases hi : i = 0
      · subst hi; simp [α, lp.single_apply]; ring
      · simp [hq i hi, lp.single_apply, hi]
    constructor
    · intro hp'
      have heq : (fun i ↦ q i * u i) =
          (fun i ↦ p' i * u i) - (((α * u 0) • δ₀ : ℓ²(d)) : (Fin d → ℤ) → ℂ) := by
        rw [← hdiff]; ext i; simp
      rw [heq]; exact hp'.sub (lp.memℓp _)
    · intro hq'
      have heq : (fun i ↦ p' i * u i) =
          (fun i ↦ q i * u i) + (((α * u 0) • δ₀ : ℓ²(d)) : (Fin d → ℤ) → ℂ) := by
        rw [← hdiff]; ext i; simp
      rw [heq]; exact hq'.add (lp.memℓp _)
  have hact : ∀ (u : ℓ²(d)) (hu : u ∈ (perturbedDiagPMap T q).domain),
      z • u - perturbedDiagPMap T p' ⟨u, (hdom_eq u).mpr hu⟩ =
        (z • u - perturbedDiagPMap T q ⟨u, hu⟩) - (α * u 0) • δ₀ := fun u hu ↦ by
    ext i
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      perturbedDiagPMap_apply_coord, δ₀]
    by_cases hi : i = 0
    · subst hi; simp [α, lp.single_apply]; ring
    · simp [hq i hi, lp.single_apply, hi]
  let ev₀ : ℓ²(d) →L[ℂ] ℂ := (innerSL ℂ δ₀).comp R₀
  have hev₀_apply : ∀ y : ℓ²(d), ev₀ y = (R₀ y) 0 := fun y ↦ by
    change inner ℂ δ₀ (R₀ y) = (R₀ y) 0
    rw [lp.inner_single_left]; simp
  let R' : ℓ²(d) →L[ℂ] ℓ²(d) := R₀ + (α * Δ⁻¹) • ev₀.smulRight v₀
  have hR'_apply : ∀ y : ℓ²(d), R' y = R₀ y + (α * Δ⁻¹ * (R₀ y) 0) • v₀ := fun y ↦ by
    change R₀ y + (α * Δ⁻¹) • (ev₀ y • v₀) = _
    rw [hev₀_apply, smul_smul]
  have hmem' : ∀ y : ℓ²(d), R' y ∈ (perturbedDiagPMap T p').domain := fun y ↦ by
    rw [hdom_eq, hR'_apply]
    exact (perturbedDiagPMap T q).domain.add_mem (hR₀.mem_domain y)
      ((perturbedDiagPMap T q).domain.smul_mem _ (hR₀.mem_domain δ₀))
  refine LinearPMap.IsResolventAt.mem_resolventSet (R := R') ⟨hmem', fun y ↦ ?_, fun x ↦ ?_⟩
  · have hqmem : R' y ∈ (perturbedDiagPMap T q).domain := (hdom_eq _).mp (hmem' y)
    rw [hact (R' y) hqmem]
    have hR0y_mem : R₀ y ∈ (perturbedDiagPMap T q).domain := hR₀.mem_domain y
    have hv0_mem : v₀ ∈ (perturbedDiagPMap T q).domain := hR₀.mem_domain δ₀
    have hlin : z • R' y - perturbedDiagPMap T q ⟨R' y, hqmem⟩ =
        y + (α * Δ⁻¹ * (R₀ y) 0) • δ₀ := by
      have hsub_eq : (⟨R' y, hqmem⟩ : (perturbedDiagPMap T q).domain) =
          ⟨R₀ y, hR0y_mem⟩ + (α * Δ⁻¹ * (R₀ y) 0) • ⟨v₀, hv0_mem⟩ :=
        Subtype.ext (hR'_apply y)
      have hmap : perturbedDiagPMap T q ⟨R' y, hqmem⟩ =
          perturbedDiagPMap T q ⟨R₀ y, hR0y_mem⟩ +
            (α * Δ⁻¹ * (R₀ y) 0) • perturbedDiagPMap T q ⟨v₀, hv0_mem⟩ := by
        rw [hsub_eq]
        change (perturbedDiagPMap T q).toFun _ = _
        rw [(perturbedDiagPMap T q).toFun.map_add, (perturbedDiagPMap T q).toFun.map_smul]
        rfl
      rw [hmap, hR'_apply, smul_add, smul_comm z]
      have h1 := hR₀.smul_sub_apply y
      have h2 := hR₀.smul_sub_apply δ₀
      calc z • R₀ y + (α * Δ⁻¹ * (R₀ y) 0) • (z • v₀) -
              (perturbedDiagPMap T q ⟨R₀ y, hR0y_mem⟩ +
                (α * Δ⁻¹ * (R₀ y) 0) • perturbedDiagPMap T q ⟨v₀, hv0_mem⟩)
          = (z • R₀ y - perturbedDiagPMap T q ⟨R₀ y, hR0y_mem⟩) +
              (α * Δ⁻¹ * (R₀ y) 0) • (z • v₀ - perturbedDiagPMap T q ⟨v₀, hv0_mem⟩) := by
            rw [smul_sub]; abel
        _ = y + (α * Δ⁻¹ * (R₀ y) 0) • δ₀ := by rw [h1, h2]
    have hcoord0 : (R' y) 0 = Δ⁻¹ * (R₀ y) 0 := by
      rw [hR'_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hΔ' : Δ ≠ 0 := hΔ
      have hΔdef : Δ = 1 - α * v₀ 0 := rfl
      field_simp [hΔ']; linear_combination (R₀ y) 0 * hΔdef
    rw [hlin, hcoord0]
    have hcoeff : α * (Δ⁻¹ * (R₀ y) 0) = α * Δ⁻¹ * (R₀ y) 0 := by ring
    rw [hcoeff, add_sub_cancel_right]
  · have hqmem : (x : ℓ²(d)) ∈ (perturbedDiagPMap T q).domain := (hdom_eq x.1).mp x.2
    have h1 := hact x.1 hqmem
    have h2 : R₀ (z • (x : ℓ²(d)) - perturbedDiagPMap T p' x) =
        (x : ℓ²(d)) - (α * (x : ℓ²(d)) 0) • v₀ := by
      rw [h1, map_sub, map_smul, hR₀.apply_smul_sub ⟨x.1, hqmem⟩]
    have hcoord0 : (R₀ (z • (x : ℓ²(d)) - perturbedDiagPMap T p' x)) 0 = Δ * (x : ℓ²(d)) 0 := by
      rw [h2, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      dsimp only [Δ]; ring
    rw [hR'_apply, hcoord0, h2]
    have hΔ' : Δ ≠ 0 := hΔ
    have hcoeff : α * Δ⁻¹ * (Δ * (x : ℓ²(d)) 0) = α * (x : ℓ²(d)) 0 := by field_simp [hΔ']
    rw [hcoeff, sub_add_cancel]

/-- Counterexample to the superlinear `‖D - D'‖_0` exponent `1 / (s - d/2 - 5δ - α₀)` when
`0 < s - d/2 - 5δ - α₀ < 1` in inverse power-law localization: at `d = 1`,
`B = (Fin 1 → ℤ) →ᵇ ℂ`, `α₀ = 3 / 4`, `τ = 1 / 10`, `γ = 1 / 2`, `δ = 1 / 100`, `s = 31 / 20`
(so `s - d/2 - 5δ - α₀ = 1 / 4` and the exponent is `4`), the real distal sequence
`p(i) = i 0 + (if i 0 = 0 then 1/2 else 0)` and real even nearest-neighbor hopping `φ(±1) = ε`
(satisfying `φ 0 = 0` and `|φ k| ≤ ‖k‖^{-s}`) refute `‖D' - D‖_0 ≤ C ‖T_φ‖_{s - d/2 - δ}^4`
purely from `H'.spectrum = closure (Set.range p)`, via a Sherman–Morrison rank-1 resolvent
calculation at `z = 1 / 2`. -/
theorem not_mthm3_literal_Ddiff_exponent_fin1 :
    let B := (Fin 1 → ℤ) →ᵇ ℂ
    let p : (Fin 1 → ℤ) → ℂ := fun i ↦ (i 0 : ℂ) + if i 0 = 0 then (1 / 2 : ℂ) else 0
    let α₀ : ℝ := 3 / 4
    let τ : ℝ := 1 / 10
    let γ : ℝ := 1 / 2
    let δ : ℝ := 1 / 100
    let s : ℝ := 31 / 20
    (1 / 2 < α₀ ∧ 0 < τ ∧ 0 < γ ∧ 0 < δ ∧ α₀ + τ + 1 / 2 + 12 * δ < s ∧
      (∀ i, (p i).im = 0) ∧ IsDistalSeq B τ γ p) ∧
    ¬ ∃ ε₀ > 0, ∃ C > 0, ∀ φ : (Fin 1 → ℤ) → ℝ,
      φ 0 = 0 → (∀ k, φ (-k) = φ k) →
      (hdecay : ∀ k : Fin 1 → ℤ, k ≠ 0 → |φ k| ≤ ‖k‖ ^ (-s)) →
      sobolevNorm B (s - 1 / 2 - δ) (hoppingMatrix φ) ≤ ε₀ →
      ∃ p' : (Fin 1 → ℤ) → ℂ,
        MemDiagInf B (diagMatrix fun i ↦ p' i - p i) ∧
        sobolevNorm B 0 (diagMatrix fun i ↦ p' i - p i) ≤
          C * sobolevNorm B (s - 1 / 2 - δ) (hoppingMatrix φ) ^ (1 / (s - 1 / 2 - 5 * δ - α₀)) ∧
        (perturbedDiagPMap
          (toL2CLM (B := B) (by norm_num [α₀] : ((1 : ℕ) : ℝ) / 2 < α₀)
            (memSobolev_hoppingMatrix_of_polyDecay (s' := α₀) hdecay (by norm_num [α₀])
              (by norm_num [α₀, s])))
          p').spectrum = closure (Set.range p) := by
  intro B p α₀ τ γ δ s
  have hp_real : ∀ i, (p i).im = 0 := fun i ↦ by dsimp only [p]; split_ifs <;> simp
  have hp_dist : IsDistalSeq B τ γ p := by
    refine ⟨by norm_num [τ], by norm_num [γ], fun k hk ↦ ?_⟩
    have hk0 : k 0 ≠ 0 := fun h0 ↦ hk (funext fun v ↦ by fin_cases v; exact h0)
    have hk1 : (1 : ℝ) ≤ ‖k‖ := one_le_norm_of_ne_zero hk
    have hlow : ∀ i : Fin 1 → ℤ, (1 / 2 : ℝ) ≤ ‖p i - p (i - k)‖ := fun i ↦ by
      have hreal : p i - p (i - k) =
          (((k 0 : ℝ) + (if i 0 = 0 then (1 / 2 : ℝ) else 0) -
            (if i 0 - k 0 = 0 then (1 / 2 : ℝ) else 0) : ℝ) : ℂ) := by
        dsimp only [p]; simp only [Pi.sub_apply, Int.cast_sub]
        split_ifs <;> push_cast <;> ring
      rw [hreal, Complex.norm_real, Real.norm_eq_abs]
      have hkabs : (1 : ℝ) ≤ |(k 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      by_cases hi : i 0 = 0
      · have hik : (0 : ℤ) - k 0 ≠ 0 := by omega
        simp only [hi, hik, ↓reduceIte, sub_zero]
        rcases le_or_gt (1 : ℤ) (k 0) with hpos | hneg
        · have hk1' : (1 : ℝ) ≤ (k 0 : ℝ) := by exact_mod_cast hpos
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hkm1 : (k 0 : ℝ) ≤ -1 := by exact_mod_cast (show k 0 ≤ -1 by omega)
          rw [abs_of_neg (by linarith)]; linarith
      · by_cases hik : i 0 - k 0 = 0
        · simp only [hi, ↓reduceIte, hik, add_zero]
          rcases le_or_gt (1 : ℤ) (k 0) with hpos | hneg
          · have hk1' : (1 : ℝ) ≤ (k 0 : ℝ) := by exact_mod_cast hpos
            rw [abs_of_nonneg (by linarith)]; linarith
          · have hkm1 : (k 0 : ℝ) ≤ -1 := by exact_mod_cast (show k 0 ≤ -1 by omega)
            rw [abs_of_neg (by linarith)]; linarith
        · simp only [hi, ↓reduceIte, hik, add_zero, sub_zero]; linarith
    have hne : ∀ i : Fin 1 → ℤ, p i - p (i - k) ≠ 0 :=
      fun i ↦ norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hlow i))
    let invF : B := BoundedContinuousFunction.mkOfBound
      ⟨fun i ↦ (p i - p (i - k))⁻¹, continuous_of_discreteTopology⟩ 4 (fun i j ↦ by
        rw [dist_eq_norm]
        have h1 : ∀ m, ‖(p m - p (m - k))⁻¹‖ ≤ 2 := fun m ↦ by
          rw [norm_inv]
          have := (inv_le_inv₀ (lt_of_lt_of_le (by norm_num) (hlow m)) (by norm_num)).mpr (hlow m)
          norm_num at this; exact this
        change ‖(p i - p (i - k))⁻¹ - (p j - p (j - k))⁻¹‖ ≤ 4
        have := (norm_sub_le _ _).trans (add_le_add (h1 i) (h1 j))
        linarith)
    refine ⟨hne, invF, fun i ↦ rfl, ?_⟩
    have hnorm_le : ‖invF‖ ≤ 2 := by
      refine (BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 2)).mpr fun i ↦ ?_
      change ‖(p i - p (i - k))⁻¹‖ ≤ 2
      rw [norm_inv]
      have := (inv_le_inv₀ (lt_of_lt_of_le (by norm_num) (hlow i)) (by norm_num)).mpr (hlow i)
      norm_num at this; exact this
    have h1_le_kτ : 1 ≤ ‖k‖ ^ τ := Real.one_le_rpow hk1 (by norm_num [τ])
    calc ‖invF‖ ≤ 2 := hnorm_le
      _ = γ⁻¹ * 1 := by norm_num [γ]
      _ ≤ γ⁻¹ * ‖k‖ ^ τ := mul_le_mul_of_nonneg_left h1_le_kτ (by norm_num [γ])
  refine ⟨⟨by norm_num [α₀], by norm_num [τ], by norm_num [γ], by norm_num [δ],
    by norm_num [α₀, τ, δ, s], hp_real, hp_dist⟩, ?_⟩
  rintro ⟨ε₀, hε₀, C, hC, hmain⟩
  set ε : ℝ := min (ε₀ / 2) (min (1 / 1000) ((100 * C) ^ (-(1 / 2 : ℝ))))
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by norm_num)
    (Real.rpow_pos_of_pos (by positivity) _))
  have hε_le_ε₀ : 2 * ε ≤ ε₀ := by
    have h1 : ε ≤ ε₀ / 2 := min_le_left _ _
    linarith
  have hε_small : ε ≤ 1 / 1000 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_C : ε ≤ (100 * C) ^ (-(1 / 2 : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
  have hCε2 : 4 * C * ε ^ 2 ≤ 1 / 25 := by
    have hsq := Real.rpow_le_rpow hε_pos.le hε_C (by norm_num : (0 : ℝ) ≤ 2)
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 100 * C),
      show -(1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two] at hsq
    calc 4 * C * ε ^ 2 ≤ 4 * C * (100 * C)⁻¹ := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 1 / 25 := by field_simp [hC.ne']; norm_num
  let e1 : Fin 1 → ℤ := fun _ ↦ 1
  let em1 : Fin 1 → ℤ := fun _ ↦ -1
  have he1_ne_em1 : e1 ≠ em1 := fun h ↦ by
    have h0 := congrFun h 0; norm_num [e1, em1] at h0
  let φ : (Fin 1 → ℤ) → ℝ := fun k ↦ if k = e1 ∨ k = em1 then ε else 0
  have hφ0 : φ 0 = 0 := by
    have h1 : (0 : Fin 1 → ℤ) ≠ e1 := fun h ↦ by have := congrFun h 0; norm_num [e1] at this
    have h2 : (0 : Fin 1 → ℤ) ≠ em1 := fun h ↦ by have := congrFun h 0; norm_num [em1] at this
    simp [φ, h1, h2]
  have hφ_even : ∀ k, φ (-k) = φ k := fun k ↦ by
    have hiff : (-k = e1 ∨ -k = em1) ↔ (k = e1 ∨ k = em1) := by
      constructor <;> rintro (h | h)
      · right; ext v; fin_cases v; have := congrFun h 0; simp [e1, em1] at this ⊢; omega
      · left; ext v; fin_cases v; have := congrFun h 0; simp [e1, em1] at this ⊢; omega
      · right; ext v; fin_cases v; have := congrFun h 0; simp [e1, em1] at this ⊢; omega
      · left; ext v; fin_cases v; have := congrFun h 0; simp [e1, em1] at this ⊢; omega
    simp [φ, hiff]
  have hnorm_e1 : ‖e1‖ = 1 := by
    rw [Pi.norm_def, Finset.univ_unique]; simp [e1]
  have hnorm_em1 : ‖em1‖ = 1 := by
    rw [Pi.norm_def, Finset.univ_unique]; simp [em1]
  have hφ_decay : ∀ k : Fin 1 → ℤ, k ≠ 0 → |φ k| ≤ ‖k‖ ^ (-s) := fun k _ ↦ by
    dsimp only [φ]
    split_ifs with h
    · rcases h with rfl | rfl
      · rw [hnorm_e1, Real.one_rpow, abs_of_pos hε_pos]; linarith
      · rw [hnorm_em1, Real.one_rpow, abs_of_pos hε_pos]; linarith
    · rw [abs_zero]; exact Real.rpow_nonneg (norm_nonneg _) _
  have hT_norm : sobolevNorm B (s - 1 / 2 - δ) (hoppingMatrix φ) = Real.sqrt 2 * ε := by
    rw [sobolevNorm_def]
    simp only [norm_diagElem_hoppingMatrix]
    have hsupp : ∀ k : Fin 1 → ℤ, k ∉ ({e1, em1} : Finset (Fin 1 → ℤ)) →
        |φ k| ^ 2 * japaneseBracket k ^ (2 * (s - 1 / 2 - δ)) = 0 := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [φ, hk.1, hk.2]
    rw [tsum_eq_sum hsupp, Finset.sum_pair he1_ne_em1]
    have he1_nz : e1 ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [e1] at this
    have hem1_nz : em1 ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [em1] at this
    have hjb1 : japaneseBracket e1 = 1 := by
      rw [japaneseBracket_eq_norm_of_ne_zero he1_nz, hnorm_e1]
    have hjbm1 : japaneseBracket em1 = 1 := by
      rw [japaneseBracket_eq_norm_of_ne_zero hem1_nz, hnorm_em1]
    rw [hjb1, hjbm1, Real.one_rpow, mul_one, mul_one]
    have hfe1 : |φ e1| = ε := by simp [φ, abs_of_pos hε_pos]
    have hfem1 : |φ em1| = ε := by simp [φ, abs_of_pos hε_pos]
    rw [hfe1, hfem1, ← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq hε_pos.le]
  have hT_le : sobolevNorm B (s - 1 / 2 - δ) (hoppingMatrix φ) ≤ ε₀ := by
    rw [hT_norm]
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc Real.sqrt 2 * ε ≤ 2 * ε := mul_le_mul_of_nonneg_right hsq2 hε_pos.le
      _ ≤ ε₀ := hε_le_ε₀
  obtain ⟨p', hDp_inf, hDp_bd, hspec⟩ := hmain φ hφ0 hφ_even hφ_decay hT_le
  have hexp4 : 1 / (s - 1 / 2 - 5 * δ - α₀) = 4 := by norm_num [s, δ, α₀]
  rw [hT_norm, hexp4] at hDp_bd
  have hDp_le : sobolevNorm B 0 (diagMatrix fun i ↦ p' i - p i) ≤ 4 * C * ε ^ 4 := by
    have hpow4 : (Real.sqrt 2 * ε) ^ (4 : ℝ) = 4 * ε ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow,
        show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
      ring
    rw [hpow4] at hDp_bd; linarith
  have hM : ∀ i : Fin 1 → ℤ, ‖p' i - p i‖ ≤ 4 * C * ε ^ 4 := fun i ↦ by
    have h1 := norm_entry_le_sobolevNorm (hDp_inf.1 0 le_rfl) i i
    simp only [diagMatrix_apply, ↓reduceIte, sub_self, japaneseBracket_zero, Real.one_rpow,
      mul_one] at h1
    exact h1.trans hDp_le
  have hM_tiny : 4 * C * ε ^ 4 ≤ (1 / 25 : ℝ) * ε ^ 2 := by
    have : 4 * C * ε ^ 4 = (4 * C * ε ^ 2) * ε ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hCε2 (sq_nonneg ε)
  have hM_le_eighth : 4 * C * ε ^ 4 ≤ 1 / 8 := by nlinarith
  let hTα₀ : MemSobolev B α₀ (hoppingMatrix φ) :=
    memSobolev_hoppingMatrix_of_polyDecay hφ_decay (by norm_num [α₀]) (by norm_num [α₀, s])
  let T : ℓ²(1) →L[ℂ] ℓ²(1) :=
    toL2CLM (B := B) (by norm_num [α₀] : ((1 : ℕ) : ℝ) / 2 < α₀) hTα₀
  have hT_apply : ∀ (u : ℓ²(1)) (i : Fin 1 → ℤ), T u i = (ε : ℂ) * (u (i - e1) + u (i - em1)) := by
    intro u i
    rw [toL2CLM_hoppingMatrix_apply]
    have hsupp : ∀ j : Fin 1 → ℤ, j ∉ ({i - e1, i - em1} : Finset (Fin 1 → ℤ)) →
        (φ (i - j) : ℂ) * u j = 0 := fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h1 : i - j ≠ e1 := fun h ↦ hj.1 (by rw [← h]; abel)
      have h2 : i - j ≠ em1 := fun h ↦ hj.2 (by rw [← h]; abel)
      simp [φ, h1, h2]
    have hne : i - e1 ≠ i - em1 := fun h ↦ he1_ne_em1 (by
      have := congrArg (fun x ↦ i - x) h; simpa using this)
    rw [tsum_eq_sum hsupp, Finset.sum_pair hne]
    simp [φ]; ring
  have hT_norm_le : ‖T‖ ≤ 2 * ε := by
    refine (norm_toL2CLM_le_tsum_diagElem _ hTα₀).trans ?_
    simp only [norm_diagElem_hoppingMatrix]
    have hsupp : ∀ k : Fin 1 → ℤ, k ∉ ({e1, em1} : Finset (Fin 1 → ℤ)) → |φ k| = 0 := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [φ, hk.1, hk.2]
    rw [tsum_eq_sum hsupp, Finset.sum_pair he1_ne_em1]
    simp [φ, abs_of_pos hε_pos]; ring_nf; rfl
  let z : ℂ := 1 / 2
  let q : (Fin 1 → ℤ) → ℂ := fun i ↦ if i = 0 then 1 else p' i
  have hq_dist : ∀ i : Fin 1 → ℤ, (3 / 8 : ℝ) ≤ ‖z - q i‖ := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp only [q, ↓reduceIte, z]
      rw [show (1 / 2 : ℂ) - 1 = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
      norm_num
    · simp only [q, hi, ↓reduceIte]
      have hi0 : i 0 ≠ 0 := fun h0 ↦ hi (funext fun v ↦ by fin_cases v; exact h0)
      have hp_dist_z : (1 / 2 : ℝ) ≤ ‖z - p i‖ := by
        have hpi : p i = ((i 0 : ℝ) : ℂ) := by simp [p, hi0]
        rw [hpi, show z - ((i 0 : ℝ) : ℂ) = (((1 / 2 : ℝ) - (i 0 : ℝ) : ℝ) : ℂ) by
          dsimp only [z]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
        rcases le_or_gt (1 : ℤ) (i 0) with hpos | hneg
        · have h1 : (1 : ℝ) ≤ (i 0 : ℝ) := by exact_mod_cast hpos
          rw [abs_of_neg (by linarith)]; linarith
        · have h1 : (i 0 : ℝ) ≤ -1 := by exact_mod_cast (show i 0 ≤ -1 by omega)
          rw [abs_of_nonneg (by linarith)]; linarith
      have hdecomp : z - p' i = (z - p i) - (p' i - p i) := by ring
      rw [hdecomp]
      linarith [norm_sub_norm_le (z - p i) (p' i - p i), hM i]
  have hq_ne : ∀ i : Fin 1 → ℤ, z - q i ≠ 0 :=
    fun i ↦ norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hq_dist i))
  have hq_inv_le : ∀ i : Fin 1 → ℤ, ‖(z - q i)⁻¹‖ ≤ 8 / 3 := fun i ↦ by
    rw [norm_inv]
    have h := (inv_le_inv₀ (lt_of_lt_of_le (by norm_num) (hq_dist i)) (by norm_num)).mpr (hq_dist i)
    norm_num at h; exact h
  let D0inv : ℓ²(1) →L[ℂ] ℓ²(1) :=
    boundedDiagCLM_loc (fun i ↦ (z - q i)⁻¹) (by norm_num : (0 : ℝ) ≤ 8 / 3) hq_inv_le
  have hD0inv_norm : ‖D0inv‖ ≤ 8 / 3 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have hD0inv_res : (MeasureTheory.lpDiagonalOp q).IsResolventAt z D0inv := by
    have hmem : ∀ y : ℓ²(1), D0inv y ∈ (MeasureTheory.lpDiagonalOp q).domain := fun y ↦ by
      rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff]
      have heq : (fun i ↦ q i * (D0inv y) i) = ((z • D0inv y - y : ℓ²(1)) : (Fin 1 → ℤ) → ℂ) := by
        ext i; change q i * ((z - q i)⁻¹ * y i) = z * ((z - q i)⁻¹ * y i) - y i
        calc q i * ((z - q i)⁻¹ * y i)
            = (z * (z - q i)⁻¹ - (z - q i) * (z - q i)⁻¹) * y i := by ring
          _ = z * ((z - q i)⁻¹ * y i) - y i := by rw [mul_inv_cancel₀ (hq_ne i)]; ring
      rw [heq]; exact lp.memℓp _
    refine ⟨hmem, fun y ↦ ?_, fun x ↦ ?_⟩
    · ext i; change z * ((z - q i)⁻¹ * y i) - q i * ((z - q i)⁻¹ * y i) = y i
      calc z * ((z - q i)⁻¹ * y i) - q i * ((z - q i)⁻¹ * y i) =
            ((z - q i) * (z - q i)⁻¹) * y i := by ring
        _ = y i := by rw [mul_inv_cancel₀ (hq_ne i), one_mul]
    · ext i; change (z - q i)⁻¹ * (z * (x : ℓ²(1)) i - q i * (x : ℓ²(1)) i) = (x : ℓ²(1)) i
      calc (z - q i)⁻¹ * (z * (x : ℓ²(1)) i - q i * (x : ℓ²(1)) i) =
            ((z - q i)⁻¹ * (z - q i)) * (x : ℓ²(1)) i := by ring
        _ = (x : ℓ²(1)) i := by rw [inv_mul_cancel₀ (hq_ne i), one_mul]
  let K : ℓ²(1) →L[ℂ] ℓ²(1) := T.comp D0inv
  have hK_norm : ‖K‖ ≤ (16 / 3 : ℝ) * ε := by
    calc ‖K‖ ≤ ‖T‖ * ‖D0inv‖ := ContinuousLinearMap.opNorm_comp_le T D0inv
      _ ≤ (2 * ε) * (8 / 3) := mul_le_mul hT_norm_le hD0inv_norm (norm_nonneg _) (by positivity)
      _ = (16 / 3 : ℝ) * ε := by ring
  have hK_lt_half : ‖K‖ ≤ 1 / 2 := by linarith
  have hK_lt1 : ‖K‖ < 1 := by linarith
  obtain ⟨uK, huK⟩ := isUnit_one_sub_of_norm_lt_one hK_lt1
  let Uinv : ℓ²(1) →L[ℂ] ℓ²(1) := ↑uK⁻¹
  have hUinv_mul : (1 - K) * Uinv = 1 := huK ▸ uK.mul_inv
  have hmul_Uinv : Uinv * (1 - K) = 1 := huK ▸ uK.inv_mul
  have hUinv_norm : ‖Uinv‖ ≤ 2 := by
    have h1 : Uinv = 1 + K * Uinv := by
      have h := hUinv_mul; rw [sub_mul, one_mul] at h; exact eq_add_of_sub_eq h
    have h2 : ‖Uinv‖ ≤ 1 + ‖K‖ * ‖Uinv‖ := by
      calc ‖Uinv‖ = ‖(1 : ℓ²(1) →L[ℂ] ℓ²(1)) + K * Uinv‖ := by rw [← h1]
        _ ≤ ‖(1 : ℓ²(1) →L[ℂ] ℓ²(1))‖ + ‖K * Uinv‖ := norm_add_le _ _
        _ ≤ 1 + ‖K‖ * ‖Uinv‖ := add_le_add (ContinuousLinearMap.norm_id_le) (norm_mul_le K Uinv)
    have h3 : ‖K‖ * ‖Uinv‖ ≤ (1 / 2 : ℝ) * ‖Uinv‖ :=
      mul_le_mul_of_nonneg_right hK_lt_half (norm_nonneg _)
    linarith
  let R₀ : ℓ²(1) →L[ℂ] ℓ²(1) := D0inv.comp Uinv
  have hR₀ : (perturbedDiagPMap T q).IsResolventAt z R₀ := by
    refine ⟨fun y ↦ hD0inv_res.mem_domain (Uinv y), fun y ↦ ?_, fun x ↦ ?_⟩
    · change z • D0inv (Uinv y) - (T (D0inv (Uinv y)) +
        MeasureTheory.lpDiagonalOp q ⟨D0inv (Uinv y), hD0inv_res.mem_domain (Uinv y)⟩) = y
      have hr : z • D0inv (Uinv y) - (T (D0inv (Uinv y)) +
          MeasureTheory.lpDiagonalOp q ⟨D0inv (Uinv y), hD0inv_res.mem_domain (Uinv y)⟩) =
          (z • D0inv (Uinv y) -
            MeasureTheory.lpDiagonalOp q ⟨D0inv (Uinv y), hD0inv_res.mem_domain (Uinv y)⟩) -
          T (D0inv (Uinv y)) := by abel
      rw [hr, hD0inv_res.smul_sub_apply (Uinv y)]
      exact DFunLike.congr_fun hUinv_mul y
    · set v : ℓ²(1) := z • (x : ℓ²(1)) - MeasureTheory.lpDiagonalOp q ⟨x.1, x.2⟩
      have hv : D0inv v = (x : ℓ²(1)) := hD0inv_res.apply_smul_sub ⟨x.1, x.2⟩
      have hw : z • (x : ℓ²(1)) - perturbedDiagPMap T q x = (1 - K) v := by
        change z • (x : ℓ²(1)) - (T (x : ℓ²(1)) + MeasureTheory.lpDiagonalOp q ⟨x.1, x.2⟩) =
          v - T (D0inv v)
        rw [hv]; simp only [v]; abel
      rw [hw]; change D0inv ((Uinv * (1 - K)) v) = (x : ℓ²(1))
      rw [hmul_Uinv, one_apply_eq_self, hv]
  let δ₀ : ℓ²(1) := lp.single (E := fun _ : Fin 1 → ℤ ↦ ℂ) 2 0 (1 : ℂ)
  have hδ₀_norm : ‖δ₀‖ = 1 := by simp [δ₀, lp.norm_single]
  have hUinv_expand : Uinv = 1 + K + K ^ 2 + K ^ 3 * Uinv := by
    have h1 : (1 - K) * (1 + K + K ^ 2) = 1 - K ^ 3 := by noncomm_ring
    have h2 : (1 - K) * (Uinv - (1 + K + K ^ 2)) = K ^ 3 := by
      rw [mul_sub, hUinv_mul, h1]; abel
    have h3 := congrArg (Uinv * ·) h2
    rw [← mul_assoc, hmul_Uinv, one_mul] at h3
    have hcomm : Uinv * K ^ 3 = K ^ 3 * Uinv := by
      have hKU : Commute K Uinv := by
        have ha : (1 - K) * Uinv = Uinv * (1 - K) := hUinv_mul.trans hmul_Uinv.symm
        rw [sub_mul, mul_sub, one_mul, mul_one] at ha
        exact sub_right_inj.mp ha
      exact (hKU.pow_left 3).symm
    rw [hcomm] at h3
    exact (eq_add_of_sub_eq h3).trans (add_comm _ _)
  have hKδ₀ : ∀ i : Fin 1 → ℤ, (K δ₀) i = if i = e1 ∨ i = em1 then (-2 : ℂ) * ε else 0 := fun i ↦ by
    change (T (D0inv δ₀)) i = _
    rw [hT_apply]
    have hD0δ : ∀ j, (D0inv δ₀) j = if j = 0 then (-2 : ℂ) else 0 := fun j ↦ by
      change (z - q j)⁻¹ * δ₀ j = _
      by_cases hj : j = 0
      · subst hj; simp only [δ₀, lp.single_apply, ↓reduceIte, q, z]; norm_num
      · simp [δ₀, lp.single_apply, hj]
    rw [hD0δ (i - e1), hD0δ (i - em1)]
    by_cases h1 : i = e1
    · subst h1
      have h2 : e1 - em1 ≠ 0 := fun h ↦ he1_ne_em1 (sub_eq_zero.mp h)
      simp [h2]; ring
    · by_cases h2 : i = em1
      · subst h2
        have h1' : em1 - e1 ≠ 0 := fun h ↦ he1_ne_em1 (sub_eq_zero.mp h).symm
        simp [h1']; ring
      · have h1' : i - e1 ≠ 0 := fun h ↦ h1 (sub_eq_zero.mp h)
        have h2' : i - em1 ≠ 0 := fun h ↦ h2 (sub_eq_zero.mp h)
        simp [h1, h2, h1', h2']
  have hKδ₀_0 : (K δ₀) 0 = 0 := by
    rw [hKδ₀ 0]
    have h1 : (0 : Fin 1 → ℤ) ≠ e1 := fun h ↦ by have := congrFun h 0; norm_num [e1] at this
    have h2 : (0 : Fin 1 → ℤ) ≠ em1 := fun h ↦ by have := congrFun h 0; norm_num [em1] at this
    simp [h1, h2]
  have hK2δ₀_0 : ((K ^ 2) δ₀) 0 = (-2 : ℂ) * (ε : ℂ) ^ 2 * ((z - q e1)⁻¹ + (z - q em1)⁻¹) := by
    change (T (D0inv (K δ₀))) 0 = _
    rw [hT_apply]
    have hne1 : -e1 = em1 := by ext v; fin_cases v; simp [e1, em1]
    have hnem1 : -em1 = e1 := by ext v; fin_cases v; simp [e1, em1]
    rw [zero_sub, zero_sub, hne1, hnem1]
    change (ε : ℂ) * ((z - q em1)⁻¹ * (K δ₀) em1 + (z - q e1)⁻¹ * (K δ₀) e1) = _
    rw [hKδ₀ em1, hKδ₀ e1]
    simp only [or_true, true_or, ↓reduceIte]; ring
  have hinv_e1 : ‖(z - q e1)⁻¹ - (-2 : ℂ)‖ ≤ 32 * C * ε ^ 4 := by
    have he1_nz : e1 ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [e1] at this
    have hpe1 : p e1 = 1 := by simp [p, e1]
    have hqe1 : q e1 = p' e1 := by simp [q, he1_nz]
    have hsub : (z - q e1)⁻¹ - (-2 : ℂ) = (-2 : ℂ) * (p' e1 - p e1) * (z - q e1)⁻¹ := by
      have hne := hq_ne e1
      have hzq : z - q e1 = (-1 / 2 : ℂ) - (p' e1 - p e1) := by
        rw [hqe1, hpe1]; dsimp only [z]; ring
      field_simp [hne]; linear_combination 2 * hzq
    rw [hsub, norm_mul, norm_mul]
    have hnorm_m2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
    rw [hnorm_m2]
    calc 2 * ‖p' e1 - p e1‖ * ‖(z - q e1)⁻¹‖
        ≤ 2 * (4 * C * ε ^ 4) * (8 / 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hM e1) (by norm_num)) (hq_inv_le e1)
            (norm_nonneg _) (by positivity)
      _ ≤ 32 * C * ε ^ 4 := by
          have hpos : 0 ≤ C * ε ^ 4 := mul_nonneg hC.le (pow_nonneg hε_pos.le 4)
          linarith
  have hinv_em1 : ‖(z - q em1)⁻¹ - (2 / 3 : ℂ)‖ ≤ 32 * C * ε ^ 4 := by
    have hem1_nz : em1 ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [em1] at this
    have hpem1 : p em1 = -1 := by simp [p, em1]
    have hqem1 : q em1 = p' em1 := by simp [q, hem1_nz]
    have hsub : (z - q em1)⁻¹ - (2 / 3 : ℂ) = (2 / 3 : ℂ) * (p' em1 - p em1) * (z - q em1)⁻¹ := by
      have hne := hq_ne em1
      have hzq : z - q em1 = (3 / 2 : ℂ) - (p' em1 - p em1) := by
        rw [hqem1, hpem1]; dsimp only [z]; ring
      field_simp [hne]; linear_combination -(2 : ℂ) * hzq
    rw [hsub, norm_mul, norm_mul]
    have hnorm_23 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by norm_num
    rw [hnorm_23]
    calc (2 / 3 : ℝ) * ‖p' em1 - p em1‖ * ‖(z - q em1)⁻¹‖
        ≤ (2 / 3) * (4 * C * ε ^ 4) * (8 / 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hM em1) (by norm_num)) (hq_inv_le em1)
            (norm_nonneg _) (by positivity)
      _ ≤ 32 * C * ε ^ 4 := by
          have hpos : 0 ≤ C * ε ^ 4 := mul_nonneg hC.le (pow_nonneg hε_pos.le 4)
          linarith
  have hK3_bd : ‖((K ^ 3 * Uinv) δ₀) 0‖ ≤ 400 * ε ^ 3 := by
    have hcoord : ‖((K ^ 3 * Uinv) δ₀) 0‖ ≤ ‖(K ^ 3 * Uinv) δ₀‖ :=
      lp.norm_apply_le_norm (by simp) _ _
    have hK3 : ‖K‖ ^ 3 ≤ ((16 / 3 : ℝ) * ε) ^ 3 := pow_le_pow_left₀ (norm_nonneg K) hK_norm 3
    have hpow3 : ((16 / 3 : ℝ) * ε) ^ 3 * 2 = (8192 / 27 : ℝ) * ε ^ 3 := by ring
    calc ‖((K ^ 3 * Uinv) δ₀) 0‖ ≤ ‖(K ^ 3 * Uinv) δ₀‖ := hcoord
      _ ≤ ‖K ^ 3 * Uinv‖ * ‖δ₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖K‖ ^ 3 * ‖Uinv‖) * 1 := by
          rw [hδ₀_norm]
          exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_pow_le' K (by norm_num)) (norm_nonneg _)))
            zero_le_one
      _ = ‖K‖ ^ 3 * ‖Uinv‖ := mul_one _
      _ ≤ ((16 / 3 : ℝ) * ε) ^ 3 * 2 :=
          mul_le_mul hK3 hUinv_norm (norm_nonneg _) (by positivity)
      _ = (8192 / 27 : ℝ) * ε ^ 3 := hpow3
      _ ≤ 400 * ε ^ 3 := by
          have hpos : 0 ≤ ε ^ 3 := pow_nonneg hε_pos.le 3
          linarith
  have hR0δ₀_0 : (R₀ δ₀) 0 = (-2 : ℂ) * (1 + ((K ^ 2) δ₀) 0 + ((K ^ 3 * Uinv) δ₀) 0) := by
    change (z - q 0)⁻¹ * (Uinv δ₀) 0 = _
    have hzq0 : (z - q 0)⁻¹ = (-2 : ℂ) := by simp [q, z]; norm_num
    rw [hzq0]
    congr 1
    conv_lhs => rw [hUinv_expand]
    simp only [add_apply, one_apply_eq_self, lp.coeFn_add, Pi.add_apply, hKδ₀_0, add_zero]
    have hδ00 : δ₀ 0 = 1 := by simp [δ₀, lp.single_apply]
    rw [hδ00]
  have hΔ_ne : 1 - (p' 0 - q 0) * (R₀ δ₀) 0 ≠ 0 := by
    set δ0 : ℂ := p' 0 - p 0
    have hα_eq : p' 0 - q 0 = (-1 / 2 : ℂ) + δ0 := by
      have hp0 : p 0 = (1 / 2 : ℂ) := by simp [p]
      simp only [q, ↓reduceIte, δ0, hp0]; ring
    set E₁ : ℂ := ((z - q e1)⁻¹ - (-2 : ℂ)) + ((z - q em1)⁻¹ - (2 / 3 : ℂ))
    set E₂ : ℂ := ((K ^ 3 * Uinv) δ₀) 0
    have hK2_eq : ((K ^ 2) δ₀) 0 = (8 / 3 : ℂ) * (ε : ℂ) ^ 2 + (-2 : ℂ) * (ε : ℂ) ^ 2 * E₁ := by
      rw [hK2δ₀_0]; dsimp only [E₁]; ring
    have hΔ_eq : 1 - (p' 0 - q 0) * (R₀ δ₀) 0 =
        (-(8 / 3 : ℂ) * (ε : ℂ) ^ 2) +
          (2 * δ0 * (1 + (8 / 3 : ℂ) * (ε : ℂ) ^ 2) +
            (1 - 2 * δ0) * (2 * (ε : ℂ) ^ 2 * E₁ - E₂)) := by
      rw [hα_eq, hR0δ₀_0, hK2_eq]; ring
    have hε2_le : ε ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
      have h := mul_le_mul hε_small hε_small hε_pos.le (by norm_num)
      simpa [sq] using h
    have hδ0_bd : ‖δ0‖ ≤ (1 / 25 : ℝ) * ε ^ 2 := (hM 0).trans hM_tiny
    have hδ0_small : ‖δ0‖ ≤ 1 / 2 := by linarith
    have h1_2δ0 : ‖1 - 2 * δ0‖ ≤ 2 := by
      calc ‖(1 : ℂ) - 2 * δ0‖ ≤ ‖(1 : ℂ)‖ + ‖2 * δ0‖ := norm_sub_le _ _
        _ = 1 + 2 * ‖δ0‖ := by rw [norm_one, norm_mul, Complex.norm_ofNat]
        _ ≤ 2 := by linarith
    have hterm1 : ‖2 * δ0 * (1 + (8 / 3 : ℂ) * (ε : ℂ) ^ 2)‖ ≤ (1 / 5 : ℝ) * ε ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      have hmid : ‖(1 : ℂ) + (8 / 3 : ℂ) * (ε : ℂ) ^ 2‖ ≤ 2 := by
        calc ‖(1 : ℂ) + (8 / 3 : ℂ) * (ε : ℂ) ^ 2‖
            ≤ ‖(1 : ℂ)‖ + ‖(8 / 3 : ℂ) * (ε : ℂ) ^ 2‖ := norm_add_le _ _
          _ = 1 + (8 / 3 : ℝ) * ε ^ 2 := by
              rw [norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos hε_pos]; norm_num
          _ ≤ 2 := by linarith
      calc 2 * ‖δ0‖ * ‖(1 : ℂ) + (8 / 3 : ℂ) * (ε : ℂ) ^ 2‖
          ≤ 2 * ((1 / 25 : ℝ) * ε ^ 2) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hδ0_bd (by norm_num)) hmid
              (norm_nonneg _) (by positivity)
        _ ≤ (1 / 5 : ℝ) * ε ^ 2 := by linarith [sq_nonneg ε]
    have hterm2 : ‖(1 - 2 * δ0) * (2 * (ε : ℂ) ^ 2 * E₁ - E₂)‖ ≤ (9 / 10 : ℝ) * ε ^ 2 := by
      rw [norm_mul]
      have hE1_tiny : ‖E₁‖ ≤ 1 / 100 := by
        have h1 : ‖E₁‖ ≤ 32 * C * ε ^ 4 + 32 * C * ε ^ 4 :=
          (norm_add_le _ _).trans (add_le_add hinv_e1 hinv_em1)
        have h2 : 32 * C * ε ^ 4 + 32 * C * ε ^ 4 = 16 * (4 * C * ε ^ 4) := by ring
        have h3 : 4 * C * ε ^ 4 ≤ (1 / 25 : ℝ) * (1 / 1000 : ℝ) ^ 2 :=
          hM_tiny.trans (mul_le_mul_of_nonneg_left hε2_le (by norm_num))
        linarith
      have hε3_le : ε ^ 3 ≤ (1 / 1000 : ℝ) * ε ^ 2 := by
        rw [pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_right hε_small (sq_nonneg ε)
      have hinner : ‖2 * (ε : ℂ) ^ 2 * E₁ - E₂‖ ≤ (45 / 100 : ℝ) * ε ^ 2 := by
        calc ‖2 * (ε : ℂ) ^ 2 * E₁ - E₂‖ ≤ ‖2 * (ε : ℂ) ^ 2 * E₁‖ + ‖E₂‖ := norm_sub_le _ _
          _ = 2 * ε ^ 2 * ‖E₁‖ + ‖E₂‖ := by
              rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos hε_pos]
          _ ≤ 2 * ε ^ 2 * (1 / 100) + 400 * ε ^ 3 :=
              add_le_add (mul_le_mul_of_nonneg_left hE1_tiny (by positivity)) hK3_bd
          _ ≤ 2 * ε ^ 2 * (1 / 100) + 400 * ((1 / 1000 : ℝ) * ε ^ 2) := by linarith
          _ ≤ (45 / 100 : ℝ) * ε ^ 2 := by linarith [sq_nonneg ε]
      calc ‖1 - 2 * δ0‖ * ‖2 * (ε : ℂ) ^ 2 * E₁ - E₂‖
          ≤ 2 * ((45 / 100 : ℝ) * ε ^ 2) :=
            mul_le_mul h1_2δ0 hinner (norm_nonneg _) (by norm_num)
        _ = (9 / 10 : ℝ) * ε ^ 2 := by ring
    have hmain_norm : ‖-(8 / 3 : ℂ) * (ε : ℂ) ^ 2‖ = (8 / 3 : ℝ) * ε ^ 2 := by
      rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
      norm_num
    intro h0
    have htri := norm_sub_norm_le (-(8 / 3 : ℂ) * (ε : ℂ) ^ 2)
      (-(2 * δ0 * (1 + (8 / 3 : ℂ) * (ε : ℂ) ^ 2) +
        (1 - 2 * δ0) * (2 * (ε : ℂ) ^ 2 * E₁ - E₂)))
    rw [sub_neg_eq_add, norm_neg, ← hΔ_eq, h0, norm_zero, hmain_norm] at htri
    have herr := (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
    linarith
  have hz_res : z ∈ (perturbedDiagPMap T p').resolventSet :=
    mem_resolventSet_of_rankOne_diag_perturb (fun i hi ↦ by simp [q, hi]) hR₀ hΔ_ne
  have hz_spec : z ∈ (perturbedDiagPMap T p').spectrum := by
    rw [hspec]
    exact subset_closure ⟨0, by simp [p, z]⟩
  rw [LinearPMap.mem_spectrum_iff] at hz_spec
  exact hz_spec hz_res

end CorollaryErratum

end Papers.arxiv_2201_07405
end
