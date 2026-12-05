module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jin, Nana Liu, Yue Yu, "Quantum
   simulation of partial differential equations via Schrodingerisation", arXiv:2212.13969,
   https://arxiv.org/abs/2212.13969, DOI: https://doi.org/10.1103/PhysRevLett.133.230602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13969.SchrodingerisationCircuit
public import Papers.arxiv_2212_13969.Applications
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# End-to-End Schrödingerisation Main Theorems (Theorems 3 & 4 and Application Corollaries)

This module proves the main algorithmic complexity theorems of Jin–Liu–Yu (`arXiv:2212.13969`)
together with their end-to-end applications to ground-state preparation, Gibbs-state preparation,
and linear transport equations:

## Main results

* `Papers.arxiv_2212_13969.theorem_heat_equation`: **Theorem 3** (,
  `main.tex:166-170`, Appendix B) — end-to-end Schrödingerisation quantum circuit for preparing
  `|u(t)⟩ = exp(-t H)|u(0)⟩ / ‖exp(-t H)|u(0)⟩‖` for any `s`-sparse positive-semidefinite
  Hermitian `H` using only `OracleCircuit.statePrepOracles sa U_init`, with BHMT amplitude
  amplification boosting the `[1, 2)` dyadic-window post-selection probability to `≥ 1 / 2` and
  polylogarithmic `1/ε` query and gate complexity.
* `Papers.arxiv_2212_13969.theorem_general_formulation`: **Theorem 4** (,
  `main.tex:208-210`) — end-to-end Schrödingerisation quantum circuit for general non-Hermitian
  linear ODE/PDE systems `du/dt = -A u` (`A = H + i H̄`, `H ⪰ 0`, possibly non-commuting) on
  `m = d * r` qubits (`D = M^d` with `M = 2^r`), given sparse access to `H_total` and `U_init`,
  achieving `Õ(κ s t ‖H_total‖_max)` queries and `Õ(κ d r s t ‖H_total‖_max)` elementary gates.
* `Papers.arxiv_2212_13969.ground_state_schrodingerisation_complexity`: end-to-end Section 3.1
  ground-state preparation combining `theorem_heat_equation` with `ground_state_fidelity_ge`.
* `Papers.arxiv_2212_13969.gibbs_state_schrodingerisation_complexity`: end-to-end Section 3.1
  Gibbs-state purification complexity combining `theorem_heat_equation` with
  `gibbs_state_norm_ratio` and `gibbs_state_partialTrace_eq`.
* `Papers.arxiv_2212_13969.linear_transport_schrodingerisation_complexity`: end-to-end Section 4
  Wigner linear-transport state preparation via `theorem_general_formulation`.
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix Finset Cslib.Quantum Filter Topology
open scoped Kronecker ComplexOrder

/-! ### Private Algebraic Helpers -/

private theorem matrixSparsity_le_of_sparseAccess {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) :
    matrixSparsity H ≤ s := by
  classical
  rw [matrixSparsity_le_iff]
  intro j
  let F : Finset (Fin m → Bool) := Finset.univ.filter fun l ↦ bitstringToNat l < s
  have hsub : ∀ k, H j k ≠ 0 → k ∈ F.image (sa.colIndex j) := fun k hk ↦ by
    obtain ⟨l, hl, rfl⟩ := sa.covers_nonzero j k hk
    exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩, rfl⟩
  have hcard3 : F.card ≤ s := by
    have hinj : Set.InjOn bitstringToNat (F : Set (Fin m → Bool)) := fun x _ y _ hxy ↦
      (bitstringEquivFin m).injective (Fin.ext (by
        rw [bitstringEquivFin_apply_val, bitstringEquivFin_apply_val, hxy]))
    calc F.card ≤ (Finset.range s).card :=
          Finset.card_le_card_of_injOn bitstringToNat
            (fun l hl ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
              (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2)) hinj
      _ = s := Finset.card_range s
  calc rowSparsity H j ≤ (F.image (sa.colIndex j)).card := rowSparsity_le_of_subset H j _ hsub
    _ ≤ F.card := Finset.card_image_le
    _ ≤ s := hcard3

private theorem clog_two_bounds {c : ℕ} (hc : 5 ≤ c) :
    2 ≤ Nat.clog 2 c ∧ 2 ^ Nat.clog 2 c ≤ 2 * c := by
  have hge2 : 2 ≤ Nat.clog 2 c := by
    by_contra hlt
    have hle1 : Nat.clog 2 c ≤ 1 := by omega
    have h1 := le_trans (Nat.le_pow_clog (by norm_num) c)
      (Nat.pow_le_pow_right (by norm_num) hle1)
    omega
  have hlt : 2 ^ (Nat.clog 2 c - 1) < c :=
    Nat.pow_pred_clog_lt_self 2 (by omega)
  have hexp : 2 ^ Nat.clog 2 c = 2 * 2 ^ (Nat.clog 2 c - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  exact ⟨hge2, by omega⟩

private theorem posSemidef_reindex {ι κ : Type*} [Finite ι] [Finite κ]
    (e : ι ≃ κ) {M : Matrix κ κ ℂ} (hM : M.PosSemidef) :
    (Matrix.reindex e.symm e.symm M).PosSemidef := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm]
    have := congrFun (congrFun hM.1.eq (e i)) (e j)
    simpa [Matrix.conjTranspose_apply] using this
  · have h1 := hM.2 (x ∘ e.symm)
    have hdot : star x ⬝ᵥ (Matrix.reindex e.symm e.symm M).mulVec x =
        star (x ∘ e.symm) ⬝ᵥ M.mulVec (x ∘ e.symm) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, Pi.star_apply, Function.comp_apply]
      exact Fintype.sum_equiv e _ _ fun w ↦ by
        simp only [Equiv.symm_apply_apply]
        congr 1
        exact Fintype.sum_equiv e _ _ fun z ↦ by simp
    rw [hdot]; exact h1

private theorem hermitianPart_add_I_smul {n : Type*} {H Hbar : Matrix n n ℂ}
    (hH : H.IsHermitian) (hHbar : Hbar.IsHermitian) :
    hermitianPart (H + Complex.I • Hbar) = H := by
  set A := H + Complex.I • Hbar
  have h1 : A = hermitianPart A + Complex.I • skewHermitianPart A := hermitianDecomposition_eq A
  have h2 : Aᴴ = hermitianPart A - Complex.I • skewHermitianPart A := by
    conv_lhs => rw [h1]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
      (hermitianPart_isHermitian A).eq, (skewHermitianPart_isHermitian A).eq, neg_smul,
      sub_eq_add_neg]
  have h3 : Aᴴ = H - Complex.I • Hbar := by
    dsimp only [A]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
      hH.eq, hHbar.eq, neg_smul, sub_eq_add_neg]
  ext i j
  have ha := congrFun (congrFun h1 i) j
  have hb := congrFun (congrFun (h3.symm.trans h2) i) j
  simp only [A, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at ha hb
  have hsum : (H i j + Complex.I * Hbar i j) + (H i j - Complex.I * Hbar i j) =
      (hermitianPart A i j + Complex.I * skewHermitianPart A i j) +
      (hermitianPart A i j - Complex.I * skewHermitianPart A i j) := by
    rw [ha, hb]
  have h2eq : (2 : ℂ) * hermitianPart A i j = (2 : ℂ) * H i j := by
    linear_combination -hsum
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2eq

private theorem blockDiagFreqTarget_zero_eq_kronDiagFreqTarget {m : ℕ}
    (H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (q : ℕ) (L t : ℝ) (Φ : Qubits (m + q)) :
    blockDiagFreqTarget H 0 q L t Φ = kronDiagFreqTarget H q L t Φ := by
  let D : Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
    Matrix.diagonal fun k : Fin q → Bool ↦ (freqGrid (2 ^ q) L (bitstringEquivFin q k) : ℂ)
  let H_tot : Matrix (Fin (m + q) → Bool) (Fin (m + q) → Bool) ℂ :=
    Matrix.reindex (splitBitsEquiv m q).symm (splitBitsEquiv m q).symm
      (schrodingerisedHamiltonian H 0 D)
  have h1 : blockDiagFreqTarget H 0 q L t Φ =
      Matrix.toEuclideanCLM (n := Fin (m + q) → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_tot)) Φ :=
    blockDiagFreqTarget_eq_exp_schrodingerised H 0 q L t Φ
  rw [h1]
  let slice : (Fin q → Bool) → Qubits m := fun k ↦
    WithLp.toLp 2 fun x ↦ Φ.ofLp ((splitBitsEquiv m q).symm (x, k))
  have hΦ : Φ = ∑ k : Fin q → Bool, tensorQubits (slice k) (ket k) := by
    ext w
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [tensorQubits_ofLp, ket_apply]
    rw [Finset.sum_eq_single (splitBitsEquiv m q w).2]
    · simp only [↓reduceIte, mul_one, slice]
      exact congrArg Φ.ofLp (Equiv.symm_apply_apply (splitBitsEquiv m q) w).symm
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hΦ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [kronDiagFreqTarget_tensorQubits_ket, toEuclideanCLM_exp, toEuclideanCLM_exp]
  set η : ℝ := freqGrid (2 ^ q) L (bitstringEquivFin q k)
  set T1 := Matrix.toEuclideanCLM (n := Fin (m + q) → Bool) (𝕜 := ℂ)
    ((-Complex.I * (t : ℂ)) • H_tot)
  set T2 := Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
    ((-Complex.I * ((t * η : ℝ) : ℂ)) • H)
  have hstep : ∀ ψ : Qubits m, T1 (tensorQubits ψ (ket k)) = tensorQubits (T2 ψ) (ket k) := by
    intro ψ
    ext w
    rw [Matrix.ofLp_toEuclideanCLM, tensorQubits_ofLp, ket_apply, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    have hsum := Fintype.sum_equiv (splitBitsEquiv m q)
      (fun z : Fin (m + q) → Bool ↦
        (((-Complex.I * (t : ℂ)) • H_tot) w z) * (tensorQubits ψ (ket k)).ofLp z)
      (fun p : (Fin m → Bool) × (Fin q → Bool) ↦
        ((-Complex.I * (t : ℂ)) *
          (H (splitBitsEquiv m q w).1 p.1 * D (splitBitsEquiv m q w).2 p.2)) *
          (ψ.ofLp p.1 * (if p.2 = k then (1 : ℂ) else 0)))
      (fun z ↦ by
        simp only [H_tot, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm, schrodingerisedHamiltonian_zero_right, Matrix.kroneckerMap_apply,
          tensorQubits_ofLp, ket_apply, smul_eq_mul])
    rw [hsum, Fintype.sum_prod_type_right, Finset.sum_eq_single k]
    · by_cases hk : (splitBitsEquiv m q w).2 = k
      · simp only [hk, D, Matrix.diagonal_apply_eq, ↓reduceIte, mul_one, Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Matrix.smul_apply, smul_eq_mul, η]; ring
      · simp only [D, Matrix.diagonal_apply_ne _ hk, hk, ↓reduceIte, mul_zero, zero_mul,
          Finset.sum_const_zero]
    · intro k' _ hk'; simp [hk']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpow : ∀ (n : ℕ) (ψ : Qubits m),
      (T1 ^ n) (tensorQubits ψ (ket k)) = tensorQubits ((T2 ^ n) ψ) (ket k) := by
    intro n
    induction n with
    | zero => intro ψ; simp
    | succ d ih =>
      intro ψ
      rw [pow_succ', pow_succ']
      change T1 ((T1 ^ d) (tensorQubits ψ (ket k))) = tensorQubits (T2 ((T2 ^ d) ψ)) (ket k)
      rw [ih, hstep]
  rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
  let ev1 := ContinuousLinearMap.apply ℂ (Qubits (m + q)) (tensorQubits (slice k) (ket k))
  let ev2 := ContinuousLinearMap.apply ℂ (Qubits m) (slice k)
  let tenK : Qubits m →ₗ[ℂ] Qubits (m + q) :=
    { toFun := fun u ↦ tensorQubits u (ket k)
      map_add' := fun u₁ u₂ ↦ tensorQubits_add_left u₁ u₂ (ket k)
      map_smul' := fun c u ↦ tensorQubits_smul_left c u (ket k) }
  have hts1 :=
    ((NormedSpace.expSeries_summable' (𝕂 := ℂ) T1).hasSum.map ev1 ev1.continuous).tsum_eq
  have hts2 := (((NormedSpace.expSeries_summable' (𝕂 := ℂ) T2).hasSum.map ev2 ev2.continuous).map
    tenK tenK.continuous_of_finiteDimensional).tsum_eq
  change ev1 _ = tenK (ev2 _)
  rw [← hts1, ← hts2]
  congr 1; funext n
  change (((n.factorial : ℂ)⁻¹) • (T1 ^ n)) (tensorQubits (slice k) (ket k)) =
    tensorQubits ((((n.factorial : ℂ)⁻¹) • (T2 ^ n)) (slice k)) (ket k)
  rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, tensorQubits_smul_left,
    hpow]

/-! ### Theorem 3 (, `main.tex:166-170`, Appendix B) -/

/-- **Theorem 3 (, `main.tex:166-170`, Appendix B)**:
Given sparse access (`Definition 1`) to a `2^m × 2^m` positive-semidefinite Hermitian matrix `H`
and a state-preparation oracle `U_init` for `|u(0)⟩ = U_init |0^m⟩`, the Schrödingerisation
quantum algorithm prepares the normalized imaginary-time evolved state
`|u(t)⟩ = exp(-t H) |u(0)⟩ / ‖exp(-t H) |u(0)⟩‖` to `ℓ²`-precision `ε ∈ (0, 1/2]` (with
post-selection success probability `≥ 1 / 2` on strictly ancilla wires) using:
- `O(κ · τ · log²(κ τ / ε))` queries to `OracleCircuit.statePrepOracles sa U_init`, and
- `O(κ · τ · (m + log³(κ τ / ε)) · log²(κ τ / ε))` elementary 1- and 2-qubit gates,

where `κ = ‖u(0)‖ / ‖u(t)‖ ≥ 1` and `τ = s · t · scale ≥ 1`. Because the formalization uses the
Gaussian-smoothed frequency profile and dyadic `[1, 2)` post-selection window, the `1/ε` overhead
is polylogarithmic (strictly stronger than the `Õ(κ s t ‖H‖_max / ε)` bound stated in
`main.tex:166`, which follows immediately by `log^k(x) ≤ O(x)`). -/
theorem theorem_heat_equation :
    ∃ (C_Q C_G : ℝ), 0 < C_Q ∧ 0 < C_G ∧
    ∀ {m s b : ℕ} {scale : ℝ} {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
      (sa : SparseAccess H s b scale),
      H.PosSemidef →
      ∀ (U_init : Gate m) {t ε : ℝ},
      1 ≤ s → 0 ≤ t →
      let τ := (s : ℝ) * t * scale
      1 ≤ τ → 0 < ε → ε ≤ 1 / 2 →
      let u₀ := unitaryEquiv U_init (ket (zeroBits m))
      let u_t := Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-(t : ℂ)) • H)) u₀
      let κ := ‖u₀‖ / ‖u_t‖
      let Λ := Real.log (80000 * κ * τ / ε)
      20000 * κ * τ * Λ * (2 : ℝ) ^ (-(b : ℤ)) ≤ ε →
      (b : ℝ) ≤ Λ ^ 3 →
      ∃ (anc : ℕ) (C : OracleCircuit (OracleCircuit.statePrepOracles sa U_init) (m + anc))
        (anc_state : Qubits anc) (k_win : ℕ)
        (winWires : Fin k_win → Fin (m + anc)) (winPat : Fin k_win → Bool),
        ‖anc_state‖ = 1 ∧
        (∀ i, m ≤ (winWires i).val) ∧
        (OracleCircuit.queryCount C : ℝ) ≤ C_Q * κ * τ * Λ ^ 2 ∧
        (OracleCircuit.gateCount C : ℝ) ≤ C_G * κ * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 ∧
        let P := patternProj winWires winPat
        let Ψ := OracleCircuit.eval C (ket (zeroBits (m + anc)))
        (1 / 2 : ℝ) ≤ ‖P Ψ‖ ^ 2 ∧
        ‖((‖P Ψ‖⁻¹ : ℝ) : ℂ) • P Ψ -
          tensorQubits (((‖u_t‖⁻¹ : ℝ) : ℂ) • u_t) anc_state‖ ≤ ε := by
  refine ⟨21000000, 1750000000, by norm_num, by norm_num, ?_⟩
  intro m s b scale H sa hH U_init t ε hs ht τ hτ1 hε0 hε1 u₀ u_t κ Λ hb_prec hb_width
  -- Basic lower bounds on `κ ≥ 1` and `Λ ≥ 10`
  have hu₀_norm : ‖u₀‖ = 1 := by dsimp only [u₀]; rw [LinearIsometryEquiv.norm_map, norm_ket]
  have hu₀_ne : u₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  have hut_ne : u_t ≠ 0 := exp_neg_smul_ne_zero H t hu₀_ne
  have hut_pos : 0 < ‖u_t‖ := norm_pos_iff.mpr hut_ne
  have hH_herm : hermitianPart H = H := hermitianPart_of_isHermitian sa.isHermitian
  have hH_skew : skewHermitianPart H = 0 := skewHermitianPart_of_isHermitian sa.isHermitian
  have hH_psd : (hermitianPart H).PosSemidef := by rwa [hH_herm]
  have hut_le : ‖u_t‖ ≤ ‖u₀‖ := norm_exp_neg_smul_le_of_posSemidef hH_psd ht u₀
  have hκ1 : 1 ≤ κ := by dsimp only [κ]; rwa [one_le_div hut_pos]
  have hκ_pos : 0 < κ := by linarith
  have hX_ge : 160000 ≤ 80000 * κ * τ / ε := by
    rw [le_div_iff₀ hε0]
    have hκτ : 1 ≤ κ * τ := one_le_mul_of_one_le_of_one_le hκ1 hτ1
    nlinarith only [hκτ, hε0, hε1]
  have hΛ10 : 10 ≤ Λ := ten_le_log_of_ge_160000 hX_ge
  have hΛ_pos : 0 < Λ := by linarith
  have hΛ2_100 : 100 ≤ Λ ^ 2 := by nlinarith only [hΛ10]
  have hΛ3_1000 : 1000 ≤ Λ ^ 3 := by
    calc (1000 : ℝ) = 10 * 100 := by norm_num
      _ ≤ Λ * Λ ^ 2 := mul_le_mul hΛ10 hΛ2_100 (by norm_num) (by linarith)
      _ = Λ ^ 3 := by ring
  have hexpΛ : Real.exp Λ = 80000 * κ * τ / ε := Real.exp_log (by linarith)
  have hH_op : ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) H‖ ≤ (s : ℝ) * scale := by
    calc ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) H‖
        ≤ (matrixSparsity H : ℝ) * maxNorm H :=
          opNorm_toEuclideanCLM_le_sparsity_mul_maxNorm sa.isHermitian
      _ ≤ (s : ℝ) * scale :=
          mul_le_mul (by exact_mod_cast matrixSparsity_le_of_sparseAccess sa) sa.maxNorm_le
            (maxNorm_nonneg _) (by positivity)
  have htH_le_τ : t * ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) H‖ ≤ τ := by
    calc t * ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) H‖
        ≤ t * ((s : ℝ) * scale) := mul_le_mul_of_nonneg_left hH_op ht
      _ = τ := by dsimp only [τ]; ring
  -- Choose discretization parameters `σ`, `ℓ`, `Δq`, `q`
  set σ : ℝ := (Real.sqrt (2 * Λ))⁻¹
  have hσ0 : 0 < σ := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hσ1 : σ ≤ 1 := by
    dsimp only [σ]
    rw [inv_le_one₀ (Real.sqrt_pos.mpr (by linarith))]
    exact Real.one_le_sqrt.mpr (by linarith)
  set ℓ : ℕ := max 2 (Nat.clog 2 (Nat.ceil (τ + 6 + 2 * Λ)))
  set Δq : ℕ := max 2 (Nat.clog 2 (Nat.ceil (2 * Λ)))
  set q : ℕ := ℓ + Δq
  have hℓ2 : 2 ≤ ℓ := le_max_left _ _
  have hq_ge : ℓ + 2 ≤ q := by dsimp only [q, Δq]; omega
  set L : ℝ := (2 : ℝ) ^ ℓ
  have hL_ge : τ + 6 + 2 * Λ ≤ L := by
    have h1 : Nat.ceil (τ + 6 + 2 * Λ) ≤ 2 ^ ℓ :=
      le_trans (Nat.le_pow_clog (by norm_num) _)
        (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
    have h2 : (Nat.ceil (τ + 6 + 2 * Λ) : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast h1
    exact le_trans (Nat.le_ceil _) h2
  have hL_cond : t * ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (hermitianPart H)‖ + 6 ≤
      (2 : ℝ) ^ ℓ := by
    rw [hH_herm]; linarith
  have hL_pos : 0 < L := by positivity
  have hL_le : L ≤ 10 * τ * Λ := by
    set c1 : ℕ := Nat.ceil (τ + 6 + 2 * Λ)
    have hc1_ge : 5 ≤ c1 := by
      have : (5 : ℝ) ≤ (c1 : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
      exact_mod_cast this
    obtain ⟨hclog2, hpow_le⟩ := clog_two_bounds hc1_ge
    have hℓ_eq : ℓ = Nat.clog 2 c1 := max_eq_right hclog2
    have hL_lt : L ≤ 2 * (c1 : ℝ) := by
      dsimp only [L]; rw [hℓ_eq]; exact_mod_cast hpow_le
    have hc1_lt : (c1 : ℝ) < τ + 6 + 2 * Λ + 1 := Nat.ceil_lt_add_one (by linarith)
    nlinarith only [hL_lt, hc1_lt, hτ1, hΛ10]
  have hΔq_ge : 2 * Λ ≤ (2 : ℝ) ^ Δq := by
    have h1 : Nat.ceil (2 * Λ) ≤ 2 ^ Δq :=
      le_trans (Nat.le_pow_clog (by norm_num) _)
        (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
    have h2 : (Nat.ceil (2 * Λ) : ℝ) ≤ (2 : ℝ) ^ Δq := by exact_mod_cast h1
    exact le_trans (Nat.le_ceil _) h2
  have hΔq_le : (2 : ℝ) ^ Δq ≤ 5 * Λ := by
    set c2 : ℕ := Nat.ceil (2 * Λ)
    have hc2_ge : 5 ≤ c2 := by
      have : (5 : ℝ) ≤ (c2 : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
      exact_mod_cast this
    obtain ⟨hclog2, hpow_le⟩ := clog_two_bounds hc2_ge
    have hΔ_eq : Δq = Nat.clog 2 c2 := max_eq_right hclog2
    have h2_le : (2 : ℝ) ^ Δq ≤ 2 * (c2 : ℝ) := by
      rw [hΔ_eq]; exact_mod_cast hpow_le
    have hc2_lt : (c2 : ℝ) < 2 * Λ + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have h2q_eq : (2 : ℝ) ^ q = L * (2 : ℝ) ^ Δq := by
    dsimp only [q, L]; rw [pow_add]
  have h2q_le : (2 : ℝ) ^ q ≤ 50 * τ * Λ ^ 2 := by
    rw [h2q_eq]
    calc L * (2 : ℝ) ^ Δq ≤ (10 * τ * Λ) * (5 * Λ) :=
          mul_le_mul hL_le hΔq_le (by positivity) (by positivity)
      _ = 50 * τ * Λ ^ 2 := by ring
  have hq_le : (q : ℝ) ≤ 8 * Λ := by
    refine nat_le_eight_mul_of_two_pow_le ?_
    have hΛ2_le : Λ ^ 2 ≤ 2 * Real.exp Λ := by
      have := sq_div_two_le_exp hΛ_pos.le; linarith
    have hτ_le_exp : τ ≤ Real.exp Λ := by
      rw [hexpΛ, le_div_iff₀ hε0]; nlinarith only [hκ1, hτ1, hε0, hε1]
    have h100_le_exp : (100 : ℝ) ≤ Real.exp Λ := by rw [hexpΛ]; linarith
    calc (2 : ℝ) ^ q ≤ 50 * τ * Λ ^ 2 := h2q_le
      _ ≤ 50 * Real.exp Λ * (2 * Real.exp Λ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hτ_le_exp (by norm_num)) hΛ2_le
              (sq_nonneg _) (by positivity)
      _ = 100 * (Real.exp Λ) ^ 2 := by ring
      _ ≤ Real.exp Λ * (Real.exp Λ) ^ 2 :=
            mul_le_mul_of_nonneg_right h100_le_exp (sq_nonneg _)
      _ ≤ Real.exp Λ * (Real.exp Λ) ^ 3 := by
            have h1 : (1 : ℝ) ≤ Real.exp Λ := by linarith
            have hsq : (Real.exp Λ) ^ 2 ≤ (Real.exp Λ) ^ 3 := by nlinarith only [h1]
            exact mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
      _ = Real.exp (4 * Λ) := by rw [← pow_succ', ← Real.exp_nat_mul]; push_cast; rfl
  -- Bound the discretization pointwise error `η_pt`
  set η_pt : ℝ :=
    2 * Real.exp (-(1 : ℝ) / (2 * σ ^ 2)) +
    16 * Real.exp (-(L - t * ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
      (hermitianPart H)‖ - 2) / 2) +
    6 * Real.exp (-(σ * (Real.pi * (2 ^ q : ℝ) / (2 * L))) ^ 2 / 2)
  have hexp_negΛ : Real.exp (-Λ) ≤ ε / (80000 * κ) := by
    rw [Real.exp_neg, hexpΛ, inv_div]
    exact div_le_div_of_nonneg_left hε0.le (by positivity) (by nlinarith only [hκ_pos, hτ1])
  have hη_le : η_pt ≤ 24 * (ε / (80000 * κ)) := by
    have ht1 : Real.exp (-(1 : ℝ) / (2 * σ ^ 2)) ≤ Real.exp (-Λ) := by
      refine Real.exp_le_exp.mpr (le_of_eq ?_)
      dsimp only [σ]
      rw [inv_pow, Real.sq_sqrt (by linarith)]
      field_simp [hΛ_pos.ne']
    have ht2 : Real.exp (-(L - t * ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
        (hermitianPart H)‖ - 2) / 2) ≤ Real.exp (-Λ) := by
      refine Real.exp_le_exp.mpr ?_
      rw [hH_herm]; linarith
    have ht3 : Real.exp (-(σ * (Real.pi * (2 ^ q : ℝ) / (2 * L))) ^ 2 / 2) ≤ Real.exp (-Λ) := by
      refine Real.exp_le_exp.mpr ?_
      have harg_eq : Real.pi * (2 ^ q : ℝ) / (2 * L) = Real.pi * (2 : ℝ) ^ Δq / 2 := by
        rw [h2q_eq]; field_simp [hL_pos.ne']
      have harg_ge : 3 * Λ ≤ Real.pi * (2 ^ q : ℝ) / (2 * L) := by
        rw [harg_eq]
        calc 3 * Λ = 3 * (2 * Λ) / 2 := by ring
          _ ≤ Real.pi * (2 : ℝ) ^ Δq / 2 :=
                div_le_div_of_nonneg_right
                  (mul_le_mul Real.pi_gt_three.le hΔq_ge (by positivity) Real.pi_pos.le)
                  (by norm_num)
      have hsq : (3 * Λ) ^ 2 ≤ (Real.pi * (2 ^ q : ℝ) / (2 * L)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) harg_ge 2
      have hσsq : σ ^ 2 = (2 * Λ)⁻¹ := by
        dsimp only [σ]; rw [inv_pow, Real.sq_sqrt (by linarith)]
      have hprod : (σ * (Real.pi * (2 ^ q : ℝ) / (2 * L))) ^ 2 / 2 ≥ Λ := by
        rw [mul_pow, hσsq]
        have h1 : (2 * Λ)⁻¹ * (3 * Λ) ^ 2 / 2 ≤
            (2 * Λ)⁻¹ * (Real.pi * (2 ^ q : ℝ) / (2 * L)) ^ 2 / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by norm_num)
        have h2 : (2 * Λ)⁻¹ * (3 * Λ) ^ 2 / 2 = (9 / 4) * Λ := by field_simp [hΛ_pos.ne']; ring
        linarith
      linarith
    dsimp only [η_pt]; linarith
  -- Invoke Kronecker diagonal-frequency Hamiltonian simulation with `δ_sim := ε / (128 * κ)`
  set δ_sim : ℝ := ε / (128 * κ)
  have hδ_sim_pos : 0 < δ_sim := by positivity
  set τD : ℝ := (s : ℝ) * |t| * scale * (Real.pi * (2 ^ q : ℝ) / L)
  have hτD_le : τD ≤ 20 * τ * Λ := by
    dsimp only [τD]
    rw [abs_of_nonneg ht, h2q_eq]
    have hdiv : Real.pi * (L * (2 : ℝ) ^ Δq) / L = Real.pi * (2 : ℝ) ^ Δq := by
      field_simp [hL_pos.ne']
    rw [hdiv]
    have hmul : Real.pi * (2 : ℝ) ^ Δq ≤ 20 * Λ := by
      calc Real.pi * (2 : ℝ) ^ Δq ≤ 4 * (5 * Λ) :=
            mul_le_mul Real.pi_lt_four.le hΔq_le (by positivity) (by norm_num)
        _ = 20 * Λ := by ring
    calc (s : ℝ) * t * scale * (Real.pi * (2 : ℝ) ^ Δq)
        = τ * (Real.pi * (2 : ℝ) ^ Δq) := rfl
      _ ≤ τ * (20 * Λ) := mul_le_mul_of_nonneg_left hmul (by linarith)
      _ = 20 * τ * Λ := by ring
  have hb_sim : 6 * τD * (2 : ℝ) ^ (-(b : ℤ)) ≤ δ_sim := by
    dsimp only [δ_sim]
    rw [le_div_iff₀ (by positivity)]
    have h2b_nn : 0 ≤ (2 : ℝ) ^ (-(b : ℤ)) := by positivity
    calc 6 * τD * (2 : ℝ) ^ (-(b : ℤ)) * (128 * κ)
        = 768 * κ * τD * (2 : ℝ) ^ (-(b : ℤ)) := by ring
      _ ≤ 768 * κ * (20 * τ * Λ) * (2 : ℝ) ^ (-(b : ℤ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hτD_le (by positivity)) h2b_nn
      _ = 15360 * κ * τ * Λ * (2 : ℝ) ^ (-(b : ℤ)) := by ring
      _ ≤ 20000 * κ * τ * Λ * (2 : ℝ) ^ (-(b : ℤ)) := by
            refine mul_le_mul_of_nonneg_right ?_ h2b_nn
            have : 0 ≤ κ * τ * Λ := by positivity
            linarith
      _ ≤ ε := hb_prec
  obtain ⟨hQ_sim, hG_sim, hE_sim⟩ :=
    simulate_kronecker_diagFreq sa q hs hL_pos hδ_sim_pos hb_sim
  set R_tot : ℝ := 24 * τD + (q : ℝ) + 1
  set M_sim : ℝ := max (Real.exp (Real.exp 1)) (12 * R_tot * ((q + 1 : ℕ) : ℝ) / δ_sim)
  set K_sim : ℕ := taylorOrder M_sim
  set anc_sim : ℕ := taylorSegmentAncillas m b K_sim + 1
  set C_sim_raw := kroneckerDiagFreqSimCircuit sa q L t K_sim
  set C_sim : OracleCircuit (OracleCircuit.statePrepOracles sa U_init) ((m + q) + anc_sim) :=
    OracleCircuit.liftOracles (OracleCircuit.sparseOracles_subset_statePrepOracles sa U_init)
      C_sim_raw
  have hC_sim_err : ∀ Φ : Qubits (m + q),
      ‖OracleCircuit.eval C_sim (tensorQubits Φ (ket (zeroBits anc_sim))) -
        tensorQubits (blockDiagFreqTarget (hermitianPart H) (skewHermitianPart H) q L t Φ)
          (ket (zeroBits anc_sim))‖ ≤ δ_sim * ‖Φ‖ := by
    intro Φ
    have hEq : blockDiagFreqTarget (hermitianPart H) (skewHermitianPart H) q L t Φ =
        kronDiagFreqTarget H q L t Φ := by
      rw [hH_herm, hH_skew]; exact blockDiagFreqTarget_zero_eq_kronDiagFreqTarget H q L t Φ
    rw [hEq]
    simpa [C_sim, C_sim_raw, OracleCircuit.eval_liftOracles] using hE_sim Φ
  have hδ_tot : 64 * κ * (δ_sim + 5 * η_pt) ≤ ε := by
    have h1 : 64 * κ * δ_sim = ε / 2 := by dsimp only [δ_sim]; field_simp [hκ_pos.ne']; ring
    have h2 : 64 * κ * (5 * η_pt) ≤ 7680 * ε / 80000 := by
      have hη5 : 5 * η_pt ≤ 120 * (ε / (80000 * κ)) := by linarith
      calc 64 * κ * (5 * η_pt)
          ≤ 64 * κ * (120 * (ε / (80000 * κ))) := mul_le_mul_of_nonneg_left hη5 (by positivity)
        _ = 7680 * ε / 80000 := by field_simp [hκ_pos.ne']; ring
    calc 64 * κ * (δ_sim + 5 * η_pt)
        = 64 * κ * δ_sim + 64 * κ * (5 * η_pt) := by ring
      _ ≤ ε / 2 + 7680 * ε / 80000 := add_le_add (le_of_eq h1) h2
      _ ≤ ε := by linarith
  have hU_mem : (⟨m, U_init⟩ : Σ k, Gate k) ∈ OracleCircuit.statePrepOracles sa U_init :=
    OracleCircuit.mem_statePrepOracles_init sa U_init
  obtain ⟨k, C_final, anc_state, hanc_norm, hk_64, hQ_fin, hG_fin, hprob, hdist⟩ :=
    schrodingerisation_postselect_core (OracleCircuit.statePrepOracles_inv_closed sa U_init)
      hH_psd U_init hU_mem hℓ2 hq_ge ht hσ0 hσ1 hL_cond hε0 hε1 C_sim hC_sim_err hδ_tot
  -- Bound `R_tot`, `log M_sim / log log M_sim`, `K_sim`, `anc_sim`, and final query/gate counts
  have hR_le : R_tot ≤ 489 * τ * Λ := by
    dsimp only [R_tot]; nlinarith only [hτD_le, hq_le, hτ1, hΛ10]
  have hM_le : M_sim ≤ Real.exp (3 * Λ) := by
    refine max_le ?_ ?_
    · exact le_trans exp_exp_one_le_256 (by
        have h1 : (256 : ℝ) ≤ Real.exp Λ := by rw [hexpΛ]; linarith
        have h2 : Real.exp Λ ≤ Real.exp (3 * Λ) := Real.exp_le_exp.mpr (by linarith)
        linarith)
    · have hq1_le : ((q + 1 : ℕ) : ℝ) ≤ 9 * Λ := by push_cast; linarith
      have hΛ2_le : Λ ^ 2 ≤ 2 * Real.exp Λ := by
        have := sq_div_two_le_exp hΛ_pos.le; linarith
      have hR_nn : 0 ≤ R_tot := by dsimp only [R_tot, τD]; have := sa.scale_pos; positivity
      have hnum : 12 * R_tot * ((q + 1 : ℕ) : ℝ) / δ_sim ≤ 6760000 * (κ * τ / ε) * Λ ^ 2 := by
        have hdiv : 12 * R_tot * ((q + 1 : ℕ) : ℝ) / δ_sim =
            12 * R_tot * ((q + 1 : ℕ) : ℝ) * (128 * κ) / ε := by
          dsimp only [δ_sim]; field_simp [hκ_pos.ne', hε0.ne']
        rw [hdiv]
        have hprod : 12 * R_tot * ((q + 1 : ℕ) : ℝ) ≤ 12 * (489 * τ * Λ) * (9 * Λ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hR_le (by norm_num)) hq1_le (by positivity)
            (by positivity)
        have h1 : 12 * R_tot * ((q + 1 : ℕ) : ℝ) * (128 * κ) ≤
            (12 * (489 * τ * Λ) * (9 * Λ)) * (128 * κ) :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
        have h2 : (12 * (489 * τ * Λ) * (9 * Λ)) * (128 * κ) ≤ 6760000 * (κ * τ) * Λ ^ 2 := by
          have hpos : 0 ≤ κ * τ * Λ ^ 2 := by positivity
          nlinarith only [hpos]
        calc 12 * R_tot * ((q + 1 : ℕ) : ℝ) * (128 * κ) / ε
            ≤ (6760000 * (κ * τ) * Λ ^ 2) / ε :=
              div_le_div_of_nonneg_right (le_trans h1 h2) hε0.le
          _ = 6760000 * (κ * τ / ε) * Λ ^ 2 := by ring
      have hκτε : κ * τ / ε = Real.exp Λ / 80000 := by rw [hexpΛ]; ring
      have h170 : (170 : ℝ) ≤ Real.exp Λ := by rw [hexpΛ]; linarith
      calc 12 * R_tot * ((q + 1 : ℕ) : ℝ) / δ_sim
          ≤ 6760000 * (Real.exp Λ / 80000) * Λ ^ 2 := by rwa [← hκτε]
        _ ≤ 85 * Real.exp Λ * (2 * Real.exp Λ) := by
              have h85 : 6760000 * (Real.exp Λ / 80000) ≤ 85 * Real.exp Λ := by
                have := Real.exp_pos Λ; linarith
              exact mul_le_mul h85 hΛ2_le (sq_nonneg _) (by positivity)
        _ = 170 * (Real.exp Λ) ^ 2 := by ring
        _ ≤ Real.exp Λ * (Real.exp Λ) ^ 2 := mul_le_mul_of_nonneg_right h170 (sq_nonneg _)
        _ = Real.exp (3 * Λ) := by rw [← pow_succ', ← Real.exp_nat_mul]; push_cast; rfl
  have hM_ge_ee : Real.exp (Real.exp 1) ≤ M_sim := le_max_left _ _
  have hlogM_ge_e : Real.exp 1 ≤ Real.log M_sim := by
    calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ ≤ Real.log M_sim := Real.log_le_log (Real.exp_pos _) hM_ge_ee
  have hloglogM_ge1 : 1 ≤ Real.log (Real.log M_sim) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log M_sim) := Real.log_le_log (Real.exp_pos 1) hlogM_ge_e
  have hlogM_le : Real.log M_sim ≤ 3 * Λ := by
    calc Real.log M_sim ≤ Real.log (Real.exp (3 * Λ)) :=
          Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hM_ge_ee) hM_le
      _ = 3 * Λ := Real.log_exp (3 * Λ)
  have hlogRatio : Real.log M_sim / Real.log (Real.log M_sim) ≤ 3 * Λ := by
    calc Real.log M_sim / Real.log (Real.log M_sim)
        ≤ Real.log M_sim / 1 :=
          div_le_div_of_nonneg_left (le_trans (Real.exp_pos 1).le hlogM_ge_e) zero_lt_one
            hloglogM_ge1
      _ = Real.log M_sim := div_one _
      _ ≤ 3 * Λ := hlogM_le
  have hlogRatio_nn : 0 ≤ Real.log M_sim / Real.log (Real.log M_sim) :=
    div_nonneg (le_trans (Real.exp_pos 1).le hlogM_ge_e) (by linarith)
  have hQ_sim_le : (OracleCircuit.queryCount C_sim : ℝ) ≤ 158436 * τ * Λ ^ 2 := by
    have hq_eq : OracleCircuit.queryCount C_sim = OracleCircuit.queryCount C_sim_raw := by
      simp [C_sim]
    rw [hq_eq]
    calc (OracleCircuit.queryCount C_sim_raw : ℝ)
        ≤ 108 * R_tot * Real.log M_sim / Real.log (Real.log M_sim) := hQ_sim
      _ = 108 * R_tot * (Real.log M_sim / Real.log (Real.log M_sim)) := by ring
      _ ≤ 108 * (489 * τ * Λ) * (3 * Λ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hR_le (by norm_num)) hlogRatio
              hlogRatio_nn (by positivity)
      _ = 158436 * τ * Λ ^ 2 := by ring
  have hmb1 : (m : ℝ) + (b : ℝ) + 1 ≤ 2 * ((m : ℝ) + Λ ^ 3) := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hG_sim_le : (OracleCircuit.gateCount C_sim : ℝ) ≤
      13200000 * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by
    have hg_eq : OracleCircuit.gateCount C_sim = OracleCircuit.gateCount C_sim_raw := by
      simp [C_sim]
    rw [hg_eq]
    have hmain : 4491 * R_tot * ((m : ℝ) + (b : ℝ) + 1) *
        (Real.log M_sim / Real.log (Real.log M_sim)) ≤
        13176594 * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by
      calc 4491 * R_tot * ((m : ℝ) + (b : ℝ) + 1) *
            (Real.log M_sim / Real.log (Real.log M_sim))
          ≤ 4491 * (489 * τ * Λ) * (2 * ((m : ℝ) + Λ ^ 3)) * (3 * Λ) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hR_le (by norm_num))
                hmb1 (by positivity) (by positivity)) hlogRatio hlogRatio_nn (by positivity)
        _ = 13176594 * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by ring
    have h2_le : (2 : ℝ) ≤ 2 * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : (1 : ℝ) ≤ ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by
        nlinarith only [hm_nn, hΛ2_100, hΛ3_1000]
      nlinarith only [hτ1, h1]
    calc (OracleCircuit.gateCount C_sim_raw : ℝ)
        ≤ 4491 * R_tot * ((m : ℝ) + (b : ℝ) + 1) *
            (Real.log M_sim / Real.log (Real.log M_sim)) + 2 := by
          simpa [mul_div_assoc] using hG_sim
      _ ≤ 13176594 * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 + 2 * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 :=
          add_le_add hmain h2_le
      _ ≤ 13200000 * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hpos : 0 ≤ τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by positivity
          linarith
  have hK_le : (K_sim : ℝ) ≤ 27 * Λ := by
    have hspec := (taylorOrder_spec hM_ge_ee).2.2
    calc (K_sim : ℝ) ≤ 9 * Real.log M_sim / Real.log (Real.log M_sim) := hspec
      _ = 9 * (Real.log M_sim / Real.log (Real.log M_sim)) := by ring
      _ ≤ 9 * (3 * Λ) := mul_le_mul_of_nonneg_left hlogRatio (by norm_num)
      _ = 27 * Λ := by ring
  have hanc_sim_le : (anc_sim : ℝ) ≤ 1400 * ((m : ℝ) + Λ ^ 3) * Λ := by
    have hK1 : 1 ≤ K_sim := (taylorOrder_spec hM_ge_ee).1
    have hnat : anc_sim ≤ 25 * K_sim * (m + b + 1) + 1 :=
      Nat.add_le_add_right (taylorSegmentAncillas_le m b K_sim hK1) 1
    have hreal : (anc_sim : ℝ) ≤ 25 * (K_sim : ℝ) * ((m : ℝ) + (b : ℝ) + 1) + 1 := by
      exact_mod_cast hnat
    have h1 : 25 * (K_sim : ℝ) * ((m : ℝ) + (b : ℝ) + 1) ≤ 1350 * ((m : ℝ) + Λ ^ 3) * Λ := by
      calc 25 * (K_sim : ℝ) * ((m : ℝ) + (b : ℝ) + 1)
          ≤ 25 * (27 * Λ) * (2 * ((m : ℝ) + Λ ^ 3)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hK_le (by norm_num)) hmb1
              (by positivity) (by positivity)
        _ = 1350 * ((m : ℝ) + Λ ^ 3) * Λ := by ring
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h2 : (1 : ℝ) ≤ ((m : ℝ) + Λ ^ 3) * Λ := by nlinarith only [hm_nn, hΛ10, hΛ3_1000]
    linarith only [hreal, h1, h2]
  refine ⟨_, C_final, anc_state, ℓ + 1, _, dyadicIntervalPat ℓ, hanc_norm,
    fun i ↦ by simp, ?_, ?_, hprob, hdist⟩
  · have hQ_cast : (OracleCircuit.queryCount C_final : ℝ) =
        (2 * (k : ℝ) + 1) * (1 + (OracleCircuit.queryCount C_sim : ℝ)) := by
      exact_mod_cast hQ_fin
    rw [hQ_cast]
    have h2k1 : 2 * (k : ℝ) + 1 ≤ 129 * κ := by linarith only [hk_64, hκ1]
    have h1q : 1 + (OracleCircuit.queryCount C_sim : ℝ) ≤ 158437 * τ * Λ ^ 2 := by
      have h1 : (1 : ℝ) ≤ τ * Λ ^ 2 := by nlinarith only [hτ1, hΛ2_100]
      linarith only [hQ_sim_le, h1]
    calc (2 * (k : ℝ) + 1) * (1 + (OracleCircuit.queryCount C_sim : ℝ))
        ≤ (129 * κ) * (158437 * τ * Λ ^ 2) :=
          mul_le_mul h2k1 h1q (by positivity) (by positivity)
      _ ≤ 21000000 * κ * τ * Λ ^ 2 := by
          have hpos : 0 ≤ κ * τ * Λ ^ 2 := by positivity
          nlinarith only [hpos]
  · have hG_cast : (OracleCircuit.gateCount C_final : ℝ) ≤
        (2 * (k : ℝ) + 1) * ((OracleCircuit.gateCount C_sim : ℝ) +
          25 * (q : ℝ) * (2 : ℝ) ^ q + ((q : ℝ) * (q : ℝ) + (q : ℝ) + 2)) +
        (k : ℝ) * (12 * (ℓ : ℝ) + 12 * (((m : ℝ) + (q : ℝ)) + (anc_sim : ℝ) + (q : ℝ)) + 11) := by
      have h : (OracleCircuit.gateCount C_final : ℝ) ≤
          ((2 * k + 1 : ℕ) : ℝ) *
            ((OracleCircuit.gateCount C_sim + 25 * q * 2 ^ q + (q * q + q + 2) : ℕ) : ℝ) +
          (k : ℝ) * ((12 * ℓ + 12 * (((m + q) + anc_sim) + q) + 11 : ℕ) : ℝ) := by
        exact_mod_cast hG_fin
      push_cast at h; exact h
    have h2k1 : 2 * (k : ℝ) + 1 ≤ 129 * κ := by linarith only [hk_64, hκ1]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hℓ_le_q : (ℓ : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : ℓ ≤ q)
    have hprep_le : 25 * (q : ℝ) * (2 : ℝ) ^ q ≤ 10000 * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by
      calc 25 * (q : ℝ) * (2 : ℝ) ^ q
          ≤ 25 * (8 * Λ) * (50 * τ * Λ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hq_le (by norm_num)) h2q_le
              (by positivity) (by positivity)
        _ = 10000 * τ * Λ ^ 3 * 1 := by ring
        _ ≤ 10000 * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by
            have h1 : Λ ^ 3 ≤ ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by
              nlinarith only [hm_nn, hΛ2_100, hΛ3_1000]
            have h2 : 10000 * τ * Λ ^ 3 ≤ 10000 * τ * (((m : ℝ) + Λ ^ 3) * Λ ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            linarith only [h2]
    have hqft_le : (q : ℝ) * (q : ℝ) + (q : ℝ) + 2 ≤ 100 * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have h1 : (q : ℝ) * (q : ℝ) + (q : ℝ) + 2 ≤ 100 * Λ ^ 2 := by
        nlinarith only [hq_le, hq_nn, hΛ10]
      have h2 : (1 : ℝ) ≤ τ * ((m : ℝ) + Λ ^ 3) := by nlinarith only [hτ1, hm_nn, hΛ3_1000]
      nlinarith only [h1, h2, hΛ2_100]
    have hA_gate : (OracleCircuit.gateCount C_sim : ℝ) + 25 * (q : ℝ) * (2 : ℝ) ^ q +
        ((q : ℝ) * (q : ℝ) + (q : ℝ) + 2) ≤ 13220000 * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by
      have hpos : 0 ≤ τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by positivity
      linarith only [hG_sim_le, hprep_le, hqft_le, hpos]
    have hN_le : 12 * (ℓ : ℝ) + 12 * (((m : ℝ) + (q : ℝ)) + (anc_sim : ℝ) + (q : ℝ)) + 11 ≤
        20000 * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by
      have hτΛ2 : (1 : ℝ) ≤ τ * Λ ^ 2 := by nlinarith only [hτ1, hΛ2_100]
      have hbase : ((m : ℝ) + Λ ^ 3) * Λ ≤ τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by
        have h1 : (1 : ℝ) ≤ τ * Λ := by nlinarith only [hτ1, hΛ10]
        have h2 : 0 ≤ ((m : ℝ) + Λ ^ 3) * Λ := by positivity
        nlinarith only [h1, h2]
      have hm_le : (m : ℝ) ≤ τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by
        have h1 : (m : ℝ) ≤ ((m : ℝ) + Λ ^ 3) := by linarith only [hΛ3_1000]
        nlinarith only [h1, hτΛ2, hm_nn]
      have hΛ_le : Λ ≤ τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by
        have h1 : Λ ≤ ((m : ℝ) + Λ ^ 3) * Λ := by nlinarith only [hm_nn, hΛ10, hΛ3_1000]
        linarith only [h1, hbase]
      have h1_le : (1 : ℝ) ≤ τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by
        nlinarith only [hτΛ2, hm_nn, hΛ3_1000]
      linarith only [hℓ_le_q, hq_le, hanc_sim_le, hbase, hm_le, hΛ_le, h1_le]
    have hterm1 : (2 * (k : ℝ) + 1) * ((OracleCircuit.gateCount C_sim : ℝ) +
        25 * (q : ℝ) * (2 : ℝ) ^ q + ((q : ℝ) * (q : ℝ) + (q : ℝ) + 2)) ≤
        1705380000 * κ * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by
      calc _ ≤ (129 * κ) * (13220000 * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2) :=
            mul_le_mul h2k1 hA_gate (by positivity) (by positivity)
        _ = 1705380000 * κ * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by ring
    have hterm2 : (k : ℝ) * (12 * (ℓ : ℝ) +
        12 * (((m : ℝ) + (q : ℝ)) + (anc_sim : ℝ) + (q : ℝ)) + 11) ≤
        1280000 * κ * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by
      calc _ ≤ (64 * κ) * (20000 * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2) :=
            mul_le_mul hk_64 hN_le (by positivity) (by positivity)
        _ = 1280000 * κ * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by ring
    have hpos : 0 ≤ κ * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by positivity
    linarith only [hG_cast, hterm1, hterm2, hpos]

/-! ### Theorem 4 (, `main.tex:208-210`) -/

/-- **Theorem 4 (, `main.tex:208-210`)**:
For any `(d + 1)`-dimensional linear PDE discretized on `D = M^d = 2^{d r}` grid points into
`du/dt = -A u` (`A = H + i H̄` with `H = (A + A†)/2 ⪰ 0`, without requiring `[H, H̄] = 0`), given
sparse access `saTotal` to the `(d r + q)`-qubit Hermitian Schrödingerised matrix
`H_total = H ⊗ D + H̄ ⊗ 1` (`schrodingerisedTotalMatrix A q (2^ℓ)`) and the initial-state oracle
`U_init` on `d r` qubits, the Schrödingerisation quantum algorithm prepares
`|u(t)⟩ = exp(-t A)|u(0)⟩ / ‖exp(-t A)|u(0)⟩‖` to `ℓ²`-precision `ε ∈ (0, 1/2]` (with
post-selection success probability `≥ 1 / 2` on strictly ancilla wires) using:
- `O(κ · s · t · scaleTotal · log(κ τ_tot / ε))` oracle queries (independent of spatial
  dimension `d`), and
- `O(κ · (d · r + log³(κ τ_tot / ε)) · s · t · scaleTotal · log(κ τ_tot / ε))` elementary
  1- and 2-qubit gates (linear in `d`, logarithmic in `M = 2^r`, and polylogarithmic in `1/ε`). -/
theorem theorem_general_formulation :
    ∃ (C_Q C_G : ℝ), 0 < C_Q ∧ 0 < C_G ∧
    ∀ {d r q ℓ s b : ℕ} {scaleTotal : ℝ}
      {A : Matrix (Fin (d * r) → Bool) (Fin (d * r) → Bool) ℂ},
      (hermitianPart A).PosSemidef →
      ∀ (saTotal : SparseAccess (schrodingerisedTotalMatrix A q ((2 : ℝ) ^ ℓ)) s b scaleTotal)
        (U_init : Gate (d * r)) {t ε : ℝ},
      1 ≤ d → 1 ≤ r → 2 ≤ ℓ → ℓ + 2 ≤ q → 1 ≤ s → 0 ≤ t →
      let τ_tot := (s : ℝ) * t * scaleTotal
      1 ≤ τ_tot → 0 < ε → ε ≤ 1 / 2 →
      let u₀ := unitaryEquiv U_init (ket (zeroBits (d * r)))
      let u_t := Matrix.toEuclideanCLM (n := Fin (d * r) → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-(t : ℂ)) • A)) u₀
      let κ := ‖u₀‖ / ‖u_t‖
      let Λ := Real.log (80000 * κ * τ_tot / ε)
      t * ‖Matrix.toEuclideanCLM (n := Fin (d * r) → Bool) (𝕜 := ℂ) (hermitianPart A)‖ +
        6 + 2 * Λ ≤ (2 : ℝ) ^ ℓ →
      (2 : ℝ) ^ ℓ ≤ 4 * (τ_tot + 8 + 2 * Λ) →
      2 * Λ ≤ (2 : ℝ) ^ (q - ℓ) →
      (2 : ℝ) ^ (q - ℓ) ≤ 8 * Λ →
      512 * κ * τ_tot * (2 : ℝ) ^ (-(b : ℤ)) ≤ ε →
      (b : ℝ) ≤ (Real.log (128 * κ * τ_tot / ε)) ^ ((5 : ℝ) / 2) →
      ∃ (anc : ℕ) (C : OracleCircuit (statePrepOraclesGen saTotal U_init) (d * r + anc))
        (anc_state : Qubits anc) (k_win : ℕ)
        (winWires : Fin k_win → Fin (d * r + anc)) (winPat : Fin k_win → Bool),
        ‖anc_state‖ = 1 ∧
        (∀ i, d * r ≤ (winWires i).val) ∧
        (OracleCircuit.queryCount C : ℝ) ≤ C_Q * κ * τ_tot * Λ ∧
        (OracleCircuit.gateCount C : ℝ) ≤
          C_G * κ * ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ ∧
        let P := patternProj winWires winPat
        let Ψ := OracleCircuit.eval C (ket (zeroBits (d * r + anc)))
        (1 / 2 : ℝ) ≤ ‖P Ψ‖ ^ 2 ∧
        ‖((‖P Ψ‖⁻¹ : ℝ) : ℂ) • P Ψ -
          tensorQubits (((‖u_t‖⁻¹ : ℝ) : ℂ) • u_t) anc_state‖ ≤ ε := by
  obtain ⟨C_Q0, C_G0, hCQ0, hCG0, hHamSim⟩ := lemma_hamiltonian_simulation
  refine ⟨129 * (C_Q0 + 1), 1920 * C_G0 + 3500000, by positivity, by positivity, ?_⟩
  intro d r q ℓ s b scaleTotal A hH saTotal U_init t ε hd hr hℓ2 hq_ge hs ht τ_tot hτ1 hε0 hε1
    u₀ u_t κ Λ hL_lo hL_hi hΔ_lo hΔ_hi hb_prec hb_width
  have hu₀_norm : ‖u₀‖ = 1 := by dsimp only [u₀]; rw [LinearIsometryEquiv.norm_map, norm_ket]
  have hu₀_ne : u₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  have hut_ne : u_t ≠ 0 := exp_neg_smul_ne_zero A t hu₀_ne
  have hut_pos : 0 < ‖u_t‖ := norm_pos_iff.mpr hut_ne
  have hut_le : ‖u_t‖ ≤ ‖u₀‖ := norm_exp_neg_smul_le_of_posSemidef hH ht u₀
  have hκ1 : 1 ≤ κ := by dsimp only [κ]; rwa [one_le_div hut_pos]
  have hκ_pos : 0 < κ := by linarith
  have hX_ge : 160000 ≤ 80000 * κ * τ_tot / ε := by
    rw [le_div_iff₀ hε0]
    have hkt : 1 ≤ κ * τ_tot := one_le_mul_of_one_le_of_one_le hκ1 hτ1
    nlinarith only [hkt, hε0, hε1]
  have hΛ10 : 10 ≤ Λ := ten_le_log_of_ge_160000 hX_ge
  have hΛ_pos : 0 < Λ := by linarith
  have hΛ2_100 : 100 ≤ Λ ^ 2 := by nlinarith only [hΛ10]
  have hΛ3_1000 : 1000 ≤ Λ ^ 3 := by
    calc (1000 : ℝ) = 10 * 100 := by norm_num
      _ ≤ Λ * Λ ^ 2 := mul_le_mul hΛ10 hΛ2_100 (by norm_num) (by linarith)
      _ = Λ ^ 3 := by ring
  have hexpΛ : Real.exp Λ = 80000 * κ * τ_tot / ε := Real.exp_log (by linarith)
  let L : ℝ := (2 : ℝ) ^ ℓ
  have hL_pos : 0 < L := by positivity
  have h2q_eq : (2 : ℝ) ^ q = L * (2 : ℝ) ^ (q - ℓ) := by
    dsimp only [L]; rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have h2q_le : (2 : ℝ) ^ q ≤ 128 * τ_tot * Λ ^ 2 := by
    rw [h2q_eq]
    have hL_ub : L ≤ 16 * τ_tot * Λ := by dsimp only [L]; nlinarith only [hL_hi, hτ1, hΛ10]
    calc L * (2 : ℝ) ^ (q - ℓ) ≤ (16 * τ_tot * Λ) * (8 * Λ) :=
          mul_le_mul hL_ub hΔ_hi (by positivity) (by positivity)
      _ = 128 * τ_tot * Λ ^ 2 := by ring
  have hq_le : (q : ℝ) ≤ 8 * Λ := by
    refine nat_le_eight_mul_of_two_pow_le ?_
    have hΛ2_le : Λ ^ 2 ≤ 2 * Real.exp Λ := by
      have := sq_div_two_le_exp hΛ_pos.le; linarith
    have hτ_le_exp : τ_tot ≤ Real.exp Λ := by
      rw [hexpΛ, le_div_iff₀ hε0]; nlinarith only [hκ1, hτ1, hε0, hε1]
    have h256_le : (256 : ℝ) ≤ Real.exp Λ := by rw [hexpΛ]; linarith
    calc (2 : ℝ) ^ q ≤ 128 * τ_tot * Λ ^ 2 := h2q_le
      _ ≤ 128 * Real.exp Λ * (2 * Real.exp Λ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hτ_le_exp (by norm_num)) hΛ2_le
              (sq_nonneg _) (by positivity)
      _ = 256 * (Real.exp Λ) ^ 2 := by ring
      _ ≤ Real.exp Λ * (Real.exp Λ) ^ 2 := mul_le_mul_of_nonneg_right h256_le (sq_nonneg _)
      _ ≤ Real.exp Λ * (Real.exp Λ) ^ 3 := by
            have h1 : (1 : ℝ) ≤ Real.exp Λ := by linarith
            have hsq : (Real.exp Λ) ^ 2 ≤ (Real.exp Λ) ^ 3 := by nlinarith only [h1]
            exact mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
      _ = Real.exp (4 * Λ) := by rw [← pow_succ', ← Real.exp_nat_mul]; push_cast; rfl
  set σ : ℝ := (Real.sqrt (2 * Λ))⁻¹
  have hσ0 : 0 < σ := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hσ1 : σ ≤ 1 := by
    dsimp only [σ]
    rw [inv_le_one₀ (Real.sqrt_pos.mpr (by linarith))]
    exact Real.one_le_sqrt.mpr (by linarith)
  set η_pt : ℝ :=
    2 * Real.exp (-(1 : ℝ) / (2 * σ ^ 2)) +
    16 * Real.exp (-(L - t * ‖Matrix.toEuclideanCLM (n := Fin (d * r) → Bool) (𝕜 := ℂ)
      (hermitianPart A)‖ - 2) / 2) +
    6 * Real.exp (-(σ * (Real.pi * (2 ^ q : ℝ) / (2 * L))) ^ 2 / 2)
  have hexp_negΛ : Real.exp (-Λ) ≤ ε / (80000 * κ) := by
    rw [Real.exp_neg, hexpΛ, inv_div]
    exact div_le_div_of_nonneg_left hε0.le (by positivity) (by nlinarith only [hκ_pos, hτ1])
  have hη_le : η_pt ≤ 24 * (ε / (80000 * κ)) := by
    have ht1 : Real.exp (-(1 : ℝ) / (2 * σ ^ 2)) ≤ Real.exp (-Λ) := by
      refine Real.exp_le_exp.mpr (le_of_eq ?_)
      dsimp only [σ]
      rw [inv_pow, Real.sq_sqrt (by linarith)]
      field_simp [hΛ_pos.ne']
    have ht2 : Real.exp (-(L - t * ‖Matrix.toEuclideanCLM (n := Fin (d * r) → Bool) (𝕜 := ℂ)
        (hermitianPart A)‖ - 2) / 2) ≤ Real.exp (-Λ) :=
      Real.exp_le_exp.mpr (by dsimp only [L]; linarith)
    have ht3 : Real.exp (-(σ * (Real.pi * (2 ^ q : ℝ) / (2 * L))) ^ 2 / 2) ≤ Real.exp (-Λ) := by
      refine Real.exp_le_exp.mpr ?_
      have harg_eq : Real.pi * (2 ^ q : ℝ) / (2 * L) = Real.pi * (2 : ℝ) ^ (q - ℓ) / 2 := by
        rw [h2q_eq]; field_simp [hL_pos.ne']
      have harg_ge : 3 * Λ ≤ Real.pi * (2 ^ q : ℝ) / (2 * L) := by
        rw [harg_eq]
        calc 3 * Λ = 3 * (2 * Λ) / 2 := by ring
          _ ≤ Real.pi * (2 : ℝ) ^ (q - ℓ) / 2 :=
                div_le_div_of_nonneg_right
                  (mul_le_mul Real.pi_gt_three.le hΔ_lo (by positivity) Real.pi_pos.le)
                  (by norm_num)
      have hsq : (3 * Λ) ^ 2 ≤ (Real.pi * (2 ^ q : ℝ) / (2 * L)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) harg_ge 2
      have hσsq : σ ^ 2 = (2 * Λ)⁻¹ := by
        dsimp only [σ]; rw [inv_pow, Real.sq_sqrt (by linarith)]
      have hprod : (σ * (Real.pi * (2 ^ q : ℝ) / (2 * L))) ^ 2 / 2 ≥ Λ := by
        rw [mul_pow, hσsq]
        have h1 : (2 * Λ)⁻¹ * (3 * Λ) ^ 2 / 2 ≤
            (2 * Λ)⁻¹ * (Real.pi * (2 ^ q : ℝ) / (2 * L)) ^ 2 / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by norm_num)
        have h2 : (2 * Λ)⁻¹ * (3 * Λ) ^ 2 / 2 = (9 / 4) * Λ := by field_simp [hΛ_pos.ne']; ring
        linarith
      linarith
    dsimp only [η_pt]; linarith
  -- Invoke Lemma 2 (`lemma_hamiltonian_simulation`) on `saTotal` with `δ_sim = ε / (128 * κ)`
  set δ_sim : ℝ := ε / (128 * κ)
  have hδ_sim_pos : 0 < δ_sim := by positivity
  have hτ_abs : (s : ℝ) * |t| * scaleTotal = τ_tot := by rw [abs_of_nonneg ht]
  have hratio_eq : τ_tot / δ_sim = 128 * κ * τ_tot / ε := by
    dsimp only [δ_sim]; field_simp [hκ_pos.ne', hε0.ne']
  have hratio_ge : Real.exp (Real.exp 1) ≤ τ_tot / δ_sim := by
    rw [hratio_eq]
    have h256 : (256 : ℝ) ≤ 128 * κ * τ_tot / ε := by
      rw [le_div_iff₀ hε0]
      have h1 : 1 ≤ κ * τ_tot := one_le_mul_of_one_le_of_one_le hκ1 hτ1
      calc 256 * ε ≤ 256 * (1 / 2) := mul_le_mul_of_nonneg_left hε1 (by norm_num)
        _ = 128 * 1 := by norm_num
        _ ≤ 128 * (κ * τ_tot) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 128 * κ * τ_tot := by ring
    exact le_trans exp_exp_one_le_256 h256
  have hb_sim : 4 * τ_tot * (2 : ℝ) ^ (-(b : ℤ)) ≤ δ_sim := by
    dsimp only [δ_sim]
    rw [le_div_iff₀ (by positivity)]
    have h2b_nn : 0 ≤ (2 : ℝ) ^ (-(b : ℤ)) := by positivity
    calc 4 * τ_tot * (2 : ℝ) ^ (-(b : ℤ)) * (128 * κ)
        = 512 * κ * τ_tot * (2 : ℝ) ^ (-(b : ℤ)) := by ring
      _ ≤ ε := hb_prec
  obtain ⟨anc_sim, C_sim_raw, hAnc_sim, hQ_sim, hG_sim, hE_sim⟩ :=
    hHamSim saTotal t δ_sim hs (by rwa [hτ_abs]) hδ_sim_pos
      (by rwa [hτ_abs]) (by rwa [hτ_abs]) (by rwa [hτ_abs, hratio_eq])
  rw [hτ_abs] at hAnc_sim hQ_sim hG_sim
  set C_sim : OracleCircuit (statePrepOraclesGen saTotal U_init) ((d * r + q) + anc_sim) :=
    OracleCircuit.liftOracles (sparseOracles_subset_statePrepOraclesGen saTotal U_init) C_sim_raw
  have hC_sim_err : ∀ Φ : Qubits (d * r + q),
      ‖OracleCircuit.eval C_sim (tensorQubits Φ (ket (zeroBits anc_sim))) -
        tensorQubits (blockDiagFreqTarget (hermitianPart A) (skewHermitianPart A) q L t Φ)
          (ket (zeroBits anc_sim))‖ ≤ δ_sim * ‖Φ‖ := by
    intro Φ
    have hEq := blockDiagFreqTarget_eq_exp_schrodingerisedTotalMatrix A q L t Φ
    have hE := hE_sim Φ
    dsimp only [C_sim]
    rw [OracleCircuit.eval_liftOracles, hEq]
    exact hE
  have hδ_tot : 64 * κ * (δ_sim + 5 * η_pt) ≤ ε := by
    have h1 : 64 * κ * δ_sim = ε / 2 := by dsimp only [δ_sim]; field_simp [hκ_pos.ne']; ring
    have h2 : 64 * κ * (5 * η_pt) ≤ 7680 * ε / 80000 := by
      have hη5 : 5 * η_pt ≤ 120 * (ε / (80000 * κ)) := by linarith
      calc 64 * κ * (5 * η_pt)
          ≤ 64 * κ * (120 * (ε / (80000 * κ))) := mul_le_mul_of_nonneg_left hη5 (by positivity)
        _ = 7680 * ε / 80000 := by field_simp [hκ_pos.ne']; ring
    calc 64 * κ * (δ_sim + 5 * η_pt)
        = 64 * κ * δ_sim + 64 * κ * (5 * η_pt) := by ring
      _ ≤ ε / 2 + 7680 * ε / 80000 := add_le_add (le_of_eq h1) h2
      _ ≤ ε := by linarith
  have hU_mem : (⟨d * r, U_init⟩ : Σ k, Gate k) ∈ statePrepOraclesGen saTotal U_init :=
    mem_statePrepOraclesGen_init saTotal U_init
  obtain ⟨k, C_final, anc_state, hanc_norm, hk_64, hQ_fin, hG_fin, hprob, hdist⟩ :=
    schrodingerisation_postselect_core (statePrepOraclesGen_inv_closed saTotal U_init)
      hH U_init hU_mem hℓ2 hq_ge ht hσ0 hσ1 (by linarith) hε0 hε1 C_sim hC_sim_err hδ_tot
  have hlogR_ge_e : Real.exp 1 ≤ Real.log (τ_tot / δ_sim) := by
    calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (τ_tot / δ_sim) := Real.log_le_log (Real.exp_pos _) hratio_ge
  have hloglogR_ge1 : 1 ≤ Real.log (Real.log (τ_tot / δ_sim)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log (τ_tot / δ_sim)) := Real.log_le_log (Real.exp_pos 1) hlogR_ge_e
  have hlogR_le : Real.log (τ_tot / δ_sim) ≤ Λ := by
    rw [hratio_eq]
    refine Real.log_le_log (by positivity) ?_
    have hkt : 0 ≤ κ * τ_tot := by positivity
    exact div_le_div_of_nonneg_right (by linarith) hε0.le
  have hlogRatio : Real.log (τ_tot / δ_sim) / Real.log (Real.log (τ_tot / δ_sim)) ≤ Λ := by
    calc Real.log (τ_tot / δ_sim) / Real.log (Real.log (τ_tot / δ_sim))
        ≤ Real.log (τ_tot / δ_sim) / 1 :=
          div_le_div_of_nonneg_left (le_trans (Real.exp_pos 1).le hlogR_ge_e) zero_lt_one
            hloglogR_ge1
      _ = Real.log (τ_tot / δ_sim) := div_one _
      _ ≤ Λ := hlogR_le
  have hlogRatio_nn : 0 ≤ Real.log (τ_tot / δ_sim) / Real.log (Real.log (τ_tot / δ_sim)) :=
    div_nonneg (le_trans (Real.exp_pos 1).le hlogR_ge_e) (by linarith)
  have hlog25_le : (Real.log (τ_tot / δ_sim)) ^ ((5 : ℝ) / 2) ≤ Λ ^ 3 := by
    have hlog1 : (1 : ℝ) ≤ Real.log (τ_tot / δ_sim) := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
    calc (Real.log (τ_tot / δ_sim)) ^ ((5 : ℝ) / 2)
        ≤ (Real.log (τ_tot / δ_sim)) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
      _ = (Real.log (τ_tot / δ_sim)) ^ (3 : ℕ) := Real.rpow_natCast _ 3
      _ ≤ Λ ^ 3 := pow_le_pow_left₀ (by linarith) hlogR_le 3
  have hQ_sim_le : (OracleCircuit.queryCount C_sim : ℝ) ≤ C_Q0 * τ_tot * Λ := by
    have hq_eq : OracleCircuit.queryCount C_sim = OracleCircuit.queryCount C_sim_raw := by
      simp [C_sim]
    rw [hq_eq]
    calc (OracleCircuit.queryCount C_sim_raw : ℝ)
        ≤ C_Q0 * τ_tot * (Real.log (τ_tot / δ_sim) / Real.log (Real.log (τ_tot / δ_sim))) := by
          simpa [mul_div_assoc] using hQ_sim
      _ ≤ C_Q0 * τ_tot * Λ := mul_le_mul_of_nonneg_left hlogRatio (by positivity)
  have hdr_q : (((d * r + q : ℕ) : ℝ) + (Real.log (τ_tot / δ_sim)) ^ ((5 : ℝ) / 2)) ≤
      2 * ((d : ℝ) * (r : ℝ) + Λ ^ 3) := by
    push_cast
    have hdr_nn : 0 ≤ (d : ℝ) * (r : ℝ) := by positivity
    have h8Λ : 8 * Λ ≤ Λ ^ 3 := by
      calc 8 * Λ ≤ 100 * Λ := by linarith
        _ ≤ Λ ^ 2 * Λ := mul_le_mul_of_nonneg_right hΛ2_100 (by linarith)
        _ = Λ ^ 3 := by ring
    linarith
  have hG_sim_le : (OracleCircuit.gateCount C_sim : ℝ) ≤
      2 * C_G0 * ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ := by
    have hg_eq : OracleCircuit.gateCount C_sim = OracleCircuit.gateCount C_sim_raw := by
      simp [C_sim]
    rw [hg_eq]
    calc (OracleCircuit.gateCount C_sim_raw : ℝ)
        ≤ C_G0 * τ_tot * (((d * r + q : ℕ) : ℝ) + (Real.log (τ_tot / δ_sim)) ^ ((5 : ℝ) / 2)) *
            (Real.log (τ_tot / δ_sim) / Real.log (Real.log (τ_tot / δ_sim))) := by
          simpa [mul_div_assoc] using hG_sim
      _ ≤ C_G0 * τ_tot * (2 * ((d : ℝ) * (r : ℝ) + Λ ^ 3)) * Λ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdr_q (by positivity)) hlogRatio
              hlogRatio_nn (by positivity)
      _ = 2 * C_G0 * ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ := by ring
  have hanc_sim_le : (anc_sim : ℝ) ≤ 2 * C_G0 * ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ := by
    calc (anc_sim : ℝ)
        ≤ C_G0 * τ_tot * (((d * r + q : ℕ) : ℝ) + (Real.log (τ_tot / δ_sim)) ^ ((5 : ℝ) / 2)) *
            (Real.log (τ_tot / δ_sim) / Real.log (Real.log (τ_tot / δ_sim))) := by
          simpa [mul_div_assoc] using hAnc_sim
      _ ≤ C_G0 * τ_tot * (2 * ((d : ℝ) * (r : ℝ) + Λ ^ 3)) * Λ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdr_q (by positivity)) hlogRatio
              hlogRatio_nn (by positivity)
      _ = 2 * C_G0 * ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ := by ring
  refine ⟨_, C_final, anc_state, ℓ + 1, _, dyadicIntervalPat ℓ, hanc_norm,
    fun i ↦ by simp, ?_, ?_, hprob, hdist⟩
  · have hQ_cast : (OracleCircuit.queryCount C_final : ℝ) =
        (2 * (k : ℝ) + 1) * (1 + (OracleCircuit.queryCount C_sim : ℝ)) := by
      exact_mod_cast hQ_fin
    rw [hQ_cast]
    have h2k1 : 2 * (k : ℝ) + 1 ≤ 129 * κ := by linarith
    have h1q : 1 + (OracleCircuit.queryCount C_sim : ℝ) ≤ (C_Q0 + 1) * τ_tot * Λ := by
      have h1 : (1 : ℝ) ≤ τ_tot * Λ := by nlinarith only [hτ1, hΛ10]
      linarith
    calc (2 * (k : ℝ) + 1) * (1 + (OracleCircuit.queryCount C_sim : ℝ))
        ≤ (129 * κ) * ((C_Q0 + 1) * τ_tot * Λ) :=
          mul_le_mul h2k1 h1q (by positivity) (by positivity)
      _ = 129 * (C_Q0 + 1) * κ * τ_tot * Λ := by ring
  · have hG_cast : (OracleCircuit.gateCount C_final : ℝ) ≤
        (2 * (k : ℝ) + 1) * ((OracleCircuit.gateCount C_sim : ℝ) +
          25 * (q : ℝ) * (2 : ℝ) ^ q + ((q : ℝ) * (q : ℝ) + (q : ℝ) + 2)) +
        (k : ℝ) * (12 * (ℓ : ℝ) +
          12 * ((((d : ℝ) * (r : ℝ)) + (q : ℝ)) + (anc_sim : ℝ) + (q : ℝ)) + 11) := by
      have h : (OracleCircuit.gateCount C_final : ℝ) ≤
          ((2 * k + 1 : ℕ) : ℝ) *
            ((OracleCircuit.gateCount C_sim + 25 * q * 2 ^ q + (q * q + q + 2) : ℕ) : ℝ) +
          (k : ℝ) * ((12 * ℓ + 12 * (((d * r + q) + anc_sim) + q) + 11 : ℕ) : ℝ) := by
        exact_mod_cast hG_fin
      push_cast at h; exact h
    have h2k1 : 2 * (k : ℝ) + 1 ≤ 129 * κ := by linarith
    have hdr_nn : 0 ≤ (d : ℝ) * (r : ℝ) := by positivity
    have hℓ_le_q : (ℓ : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : ℓ ≤ q)
    have hprep_le : 25 * (q : ℝ) * (2 : ℝ) ^ q ≤
        25600 * ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ := by
      calc 25 * (q : ℝ) * (2 : ℝ) ^ q
          ≤ 25 * (8 * Λ) * (128 * τ_tot * Λ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hq_le (by norm_num)) h2q_le
              (by positivity) (by positivity)
        _ = 25600 * Λ ^ 3 * τ_tot := by ring
        _ ≤ 25600 * ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ := by
            have h1 : Λ ^ 3 ≤ ((d : ℝ) * (r : ℝ) + Λ ^ 3) * Λ := by
              nlinarith only [hdr_nn, hΛ10, hΛ3_1000]
            have h2 : 25600 * Λ ^ 3 * τ_tot ≤
                25600 * (((d : ℝ) * (r : ℝ) + Λ ^ 3) * Λ) * τ_tot :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by linarith)
            linarith
    have hqft_le : (q : ℝ) * (q : ℝ) + (q : ℝ) + 2 ≤
        100 * ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ := by
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have h1 : (q : ℝ) * (q : ℝ) + (q : ℝ) + 2 ≤ 100 * Λ ^ 2 := by
        nlinarith only [hq_le, hq_nn, hΛ10]
      have h2 : Λ ^ 2 ≤ ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ := by
        have hΛ3_ge : Λ ≤ (d : ℝ) * (r : ℝ) + Λ ^ 3 := by
          have h8Λ : 8 * Λ ≤ Λ ^ 3 := by
            calc 8 * Λ ≤ 100 * Λ := by linarith
              _ ≤ Λ ^ 2 * Λ := mul_le_mul_of_nonneg_right hΛ2_100 (by linarith)
              _ = Λ ^ 3 := by ring
          linarith
        have h3 : Λ ≤ ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot := by
          nlinarith only [hΛ3_ge, hτ1, hΛ10]
        nlinarith only [h3, hΛ10]
      linarith
    have hA_gate : (OracleCircuit.gateCount C_sim : ℝ) + 25 * (q : ℝ) * (2 : ℝ) ^ q +
        ((q : ℝ) * (q : ℝ) + (q : ℝ) + 2) ≤
        (2 * C_G0 + 25700) * ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ := by
      linarith only [hG_sim_le, hprep_le, hqft_le]
    have hN_le : 12 * (ℓ : ℝ) +
        12 * ((((d : ℝ) * (r : ℝ)) + (q : ℝ)) + (anc_sim : ℝ) + (q : ℝ)) + 11 ≤
        (24 * C_G0 + 400) * ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ := by
      have hτΛ : (1 : ℝ) ≤ τ_tot * Λ := by nlinarith only [hτ1, hΛ10]
      have hbase1 : (d : ℝ) * (r : ℝ) ≤ ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ := by
        have h1 : (d : ℝ) * (r : ℝ) ≤ (d : ℝ) * (r : ℝ) + Λ ^ 3 := by linarith only [hΛ3_1000]
        nlinarith only [h1, hτΛ, hdr_nn]
      have hbase2 : Λ ≤ ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ := by
        have h1 : (1 : ℝ) ≤ ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot := by
          nlinarith only [hdr_nn, hτ1, hΛ3_1000]
        nlinarith only [h1, hΛ10]
      have hbase3 : (1 : ℝ) ≤ ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ := by
        nlinarith only [hτΛ, hdr_nn, hΛ3_1000]
      linarith only [hℓ_le_q, hq_le, hanc_sim_le, hbase1, hbase2, hbase3]
    have hterm1 : (2 * (k : ℝ) + 1) * ((OracleCircuit.gateCount C_sim : ℝ) +
        25 * (q : ℝ) * (2 : ℝ) ^ q + ((q : ℝ) * (q : ℝ) + (q : ℝ) + 2)) ≤
        (258 * C_G0 + 3315300) * κ * ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ := by
      calc _ ≤ (129 * κ) * ((2 * C_G0 + 25700) * ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ) :=
            mul_le_mul h2k1 hA_gate (by positivity) (by positivity)
        _ = (258 * C_G0 + 3315300) * κ * ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ := by ring
    have hterm2 : (k : ℝ) * (12 * (ℓ : ℝ) +
        12 * ((((d : ℝ) * (r : ℝ)) + (q : ℝ)) + (anc_sim : ℝ) + (q : ℝ)) + 11) ≤
        (1536 * C_G0 + 25600) * κ * ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ := by
      calc _ ≤ (64 * κ) * ((24 * C_G0 + 400) * ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ) :=
            mul_le_mul hk_64 hN_le (by positivity) (by positivity)
        _ = (1536 * C_G0 + 25600) * κ * ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ := by ring
    have hpos : 0 ≤ κ * ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ := by positivity
    have hposG : 0 ≤ C_G0 * κ * ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ := by positivity
    linarith only [hG_cast, hterm1, hterm2, hpos, hposG]

/-! ### End-to-End Application Corollaries (Section 3.1 & Section 4) -/

/-- **End-to-end Section 3.1 Ground State Preparation via Theorem 3 (`main.tex:172-174`,
Appendix C)**: Given sparse access to a `2^m × 2^m` positive-semidefinite Hamiltonian `H` with
ground eigenvalue `E₀ ≥ 0`, spectral gap `Δ > 0`, and initial state `|u(0)⟩ = U_init |0^m⟩` with
nonzero overlap `α₀ = |⟨E_{i₀} | u(0)⟩|`, evolving to `t` satisfying the Appendix C fidelity
criterion `(1 - α₀²) exp(-2 Δ t) ≤ ε_fid α₀²` simultaneously guarantees:
1. Ground-state fidelity `|⟨u(t)/‖u(t)‖ | E_{i₀}⟩|² ≥ 1 - ε_fid`,
2. Norm ratio `κ = ‖u(0)‖ / ‖u(t)‖ ≤ exp(E₀ t) / α₀`, and
3. A concrete Schrödingerisation quantum circuit preparing `|u(t)⟩` to `ℓ²`-error `ε` with
   success probability `≥ 1 / 2` and query/gate counts scaling as
   `Õ((exp(E₀ t) / α₀) · s · t · scale)` (recovering `Õ(s · scale / (α₀ · Δ))` whenever
   `E₀ t = O(1)`). -/
theorem ground_state_schrodingerisation_complexity :
    ∃ (C_Q C_G : ℝ), 0 < C_Q ∧ 0 < C_G ∧
    ∀ {m s b : ℕ} {scale : ℝ} {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
      (sa : SparseAccess H s b scale),
      H.PosSemidef →
      ∀ (U_init : Gate m) {i₀ : Fin m → Bool} {Δ t ε ε_fid : ℝ},
      let u₀ := unitaryEquiv U_init (ket (zeroBits m))
      let E₀ := sa.isHermitian.eigenvalues i₀
      let α₀ := ‖sa.isHermitian.eigenvectorBasis.repr u₀ i₀‖
      let u_t := Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-(t : ℂ)) • H)) u₀
      let κ := ‖u₀‖ / ‖u_t‖
      let τ := (s : ℝ) * t * scale
      let Λ := Real.log (80000 * κ * τ / ε)
      1 ≤ s → 0 ≤ t → 1 ≤ τ → 0 < ε → ε ≤ 1 / 2 → 0 < ε_fid →
      sa.isHermitian.eigenvectorBasis.repr u₀ i₀ ≠ 0 →
      (∀ j, j ≠ i₀ → E₀ + Δ ≤ sa.isHermitian.eigenvalues j) →
      (1 - α₀ ^ 2) * Real.exp (-2 * Δ * t) ≤ ε_fid * α₀ ^ 2 →
      20000 * κ * τ * Λ * (2 : ℝ) ^ (-(b : ℤ)) ≤ ε →
      (b : ℝ) ≤ Λ ^ 3 →
      (1 - ε_fid ≤
        ‖inner ℂ (((‖u_t‖⁻¹ : ℝ) : ℂ) • u_t) (sa.isHermitian.eigenvectorBasis i₀)‖ ^ 2) ∧
      κ ≤ Real.exp (E₀ * t) / α₀ ∧
      ∃ (anc : ℕ) (C : OracleCircuit (OracleCircuit.statePrepOracles sa U_init) (m + anc))
        (anc_state : Qubits anc) (k_win : ℕ)
        (winWires : Fin k_win → Fin (m + anc)) (winPat : Fin k_win → Bool),
        ‖anc_state‖ = 1 ∧
        (∀ i, m ≤ (winWires i).val) ∧
        (OracleCircuit.queryCount C : ℝ) ≤ C_Q * (Real.exp (E₀ * t) / α₀) * τ * Λ ^ 2 ∧
        (OracleCircuit.gateCount C : ℝ) ≤
          C_G * (Real.exp (E₀ * t) / α₀) * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 ∧
        let P := patternProj winWires winPat
        let Ψ := OracleCircuit.eval C (ket (zeroBits (m + anc)))
        (1 / 2 : ℝ) ≤ ‖P Ψ‖ ^ 2 ∧
        ‖((‖P Ψ‖⁻¹ : ℝ) : ℂ) • P Ψ -
          tensorQubits (((‖u_t‖⁻¹ : ℝ) : ℂ) • u_t) anc_state‖ ≤ ε := by
  obtain ⟨C_Q, C_G, hCQ, hCG, hThm3⟩ := theorem_heat_equation
  refine ⟨C_Q, C_G, hCQ, hCG, ?_⟩
  intro m s b scale H sa hH U_init i₀ Δ t ε ε_fid u₀ E₀ α₀ u_t κ τ Λ
    hs ht hτ1 hε0 hε1 hεf hα₀ hgap hfid hb_prec hb_width
  have hu₀_norm : ‖u₀‖ = 1 := by dsimp only [u₀]; rw [LinearIsometryEquiv.norm_map, norm_ket]
  obtain ⟨_, hut_pos, hκ_le, hfid_ge⟩ :=
    ground_state_fidelity_ge sa.isHermitian hu₀_norm hα₀ hgap hεf ht hfid
  obtain ⟨anc, C, anc_state, k_win, winWires, winPat, hanc_norm, hanc_wires,
    hQ, hG, hprob, hdist⟩ :=
    hThm3 sa hH U_init hs ht hτ1 hε0 hε1 hb_prec hb_width
  have hQ' : (OracleCircuit.queryCount C : ℝ) ≤ C_Q * (Real.exp (E₀ * t) / α₀) * τ * Λ ^ 2 := by
    calc (OracleCircuit.queryCount C : ℝ) ≤ C_Q * κ * τ * Λ ^ 2 := hQ
      _ ≤ C_Q * (Real.exp (E₀ * t) / α₀) * τ * Λ ^ 2 := by
          have : 0 ≤ τ * Λ ^ 2 := by positivity
          have h1 : C_Q * κ ≤ C_Q * (Real.exp (E₀ * t) / α₀) :=
            mul_le_mul_of_nonneg_left hκ_le hCQ.le
          nlinarith
  have hG' : (OracleCircuit.gateCount C : ℝ) ≤
      C_G * (Real.exp (E₀ * t) / α₀) * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by
    have hΛ_nn : 0 ≤ Λ := by
      have hH_psd : (hermitianPart H).PosSemidef := by
        rwa [hermitianPart_of_isHermitian sa.isHermitian]
      have hut_le : ‖u_t‖ ≤ ‖u₀‖ := norm_exp_neg_smul_le_of_posSemidef hH_psd ht u₀
      have hκ1 : 1 ≤ κ := by dsimp only [κ]; rwa [one_le_div hut_pos]
      have hX_ge : 160000 ≤ 80000 * κ * τ / ε := by rw [le_div_iff₀ hε0]; nlinarith
      linarith [ten_le_log_of_ge_160000 hX_ge]
    calc (OracleCircuit.gateCount C : ℝ) ≤ C_G * κ * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := hG
      _ ≤ C_G * (Real.exp (E₀ * t) / α₀) * τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by
          have : 0 ≤ τ * ((m : ℝ) + Λ ^ 3) * Λ ^ 2 := by positivity
          have h1 : C_G * κ ≤ C_G * (Real.exp (E₀ * t) / α₀) :=
            mul_le_mul_of_nonneg_left hκ_le hCG.le
          nlinarith
  exact ⟨hfid_ge, hκ_le, anc, C, anc_state, k_win, winWires, winPat,
    hanc_norm, hanc_wires, hQ', hG', hprob, hdist⟩

/-- **End-to-end Section 3.1 Gibbs State Preparation via Theorem 3 (`main.tex:175`)**:
For any `2^m × 2^m` positive-semidefinite Hamiltonian `H` at inverse temperature `β ≥ 0`, given
sparse access to `H_ext = reindex (H ⊗ₖ 1)` on `2 m` qubits and a circuit `U_max` preparing the
maximally entangled state `|Φ⁺⟩` on `2 m` qubits, evolving for `t = β / 2` prepares the
thermofield double state `|Ψ(β)⟩` (whose partial trace is `ρ_Gibbs(β) = Z⁻¹ exp(-β H)`) to
`ℓ²`-precision `ε` with query/gate complexity scaling as `Õ(√(2^m / Z) · s · β · scale)`. -/
theorem gibbs_state_schrodingerisation_complexity :
    ∃ (C_Q C_G : ℝ), 0 < C_Q ∧ 0 < C_G ∧
    ∀ {m s b : ℕ} {scale : ℝ} {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
      (hH : H.PosSemidef)
      (saExt : SparseAccess
        (Matrix.reindex (splitBitsEquiv m m).symm (splitBitsEquiv m m).symm
          (H ⊗ₖ (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ))) s b scale)
      (U_max : Gate (m + m)),
      unitaryEquiv U_max (ket (zeroBits (m + m))) =
        (WithLp.toLp 2 fun w ↦
          (Cslib.Quantum.maxEntangled (Fin m → Bool)).ofLp (splitBitsEquiv m m w)) →
      ∀ {β ε : ℝ},
      1 ≤ s → 0 ≤ β →
      let τ := (s : ℝ) * (β / 2) * scale
      1 ≤ τ → 0 < ε → ε ≤ 1 / 2 →
      let Z : ℝ := ∑ j : Fin m → Bool, Real.exp (-(β * hH.isHermitian.eigenvalues j))
      let κ := Real.sqrt (((2 ^ m : ℕ) : ℝ) / Z)
      let Λ := Real.log (80000 * κ * τ / ε)
      20000 * κ * τ * Λ * (2 : ℝ) ^ (-(b : ℤ)) ≤ ε →
      (b : ℝ) ≤ Λ ^ 3 →
      0 < Z ∧
      Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState (thermofieldDoubleState H β)) =
        ((Z : ℂ)⁻¹) • NormedSpace.exp (-(β • H)) ∧
      ∃ (anc : ℕ) (C : OracleCircuit (OracleCircuit.statePrepOracles saExt U_max) ((m + m) + anc))
        (anc_state : Qubits anc) (k_win : ℕ)
        (winWires : Fin k_win → Fin ((m + m) + anc)) (winPat : Fin k_win → Bool),
        ‖anc_state‖ = 1 ∧
        (∀ i, m + m ≤ (winWires i).val) ∧
        (OracleCircuit.queryCount C : ℝ) ≤ C_Q * κ * τ * Λ ^ 2 ∧
        (OracleCircuit.gateCount C : ℝ) ≤ C_G * κ * τ * (((m + m : ℕ) : ℝ) + Λ ^ 3) * Λ ^ 2 ∧
        let P := patternProj winWires winPat
        let Ψ := OracleCircuit.eval C (ket (zeroBits ((m + m) + anc)))
        let tfd_vec : Qubits (m + m) :=
          WithLp.toLp 2 fun w ↦ (thermofieldDoubleState H β).ofLp (splitBitsEquiv m m w)
        (1 / 2 : ℝ) ≤ ‖P Ψ‖ ^ 2 ∧
        ‖((‖P Ψ‖⁻¹ : ℝ) : ℂ) • P Ψ - tensorQubits tfd_vec anc_state‖ ≤ ε := by
  obtain ⟨C_Q, C_G, hCQ, hCG, hThm3⟩ := theorem_heat_equation
  refine ⟨C_Q, C_G, hCQ, hCG, ?_⟩
  intro m s b scale H hH saExt U_max hU_max β ε hs hβ τ hτ1 hε0 hε1 Z κ Λ hb_prec hb_width
  have hH_ext_psd :
      (Matrix.reindex (splitBitsEquiv m m).symm (splitBitsEquiv m m).symm
        (H ⊗ₖ (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ))).PosSemidef :=
    posSemidef_reindex (splitBitsEquiv m m) (hH.kronecker Matrix.PosSemidef.one)
  obtain ⟨hZ_pos, hZ_cast, _, _, hratio_gibbs⟩ := gibbs_state_norm_ratio hH.isHermitian β
  obtain ⟨_, _, hρ_eq, _⟩ := gibbs_state_partialTrace_eq hH.isHermitian β
  have hZ_eq_re : (NormedSpace.exp (-(β • H))).trace.re = Z := by
    rw [trace_exp_neg_smul_eq hH.isHermitian β, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Complex.ofReal_re _
  let iso : EuclideanSpace ℂ ((Fin m → Bool) × (Fin m → Bool)) ≃ₗᵢ[ℂ] Qubits (m + m) :=
    (LinearEquiv.mk
      { toFun := fun φ : EuclideanSpace ℂ ((Fin m → Bool) × (Fin m → Bool)) ↦
          WithLp.toLp 2 fun w : Fin (m + m) → Bool ↦ φ.ofLp (splitBitsEquiv m m w)
        map_add' := fun _ _ ↦ by ext w; rfl
        map_smul' := fun _ _ ↦ by ext w; rfl }
      (fun ψ : Qubits (m + m) ↦
        WithLp.toLp 2 fun p : (Fin m → Bool) × (Fin m → Bool) ↦
          ψ.ofLp ((splitBitsEquiv m m).symm p))
      (fun φ ↦ by ext p; dsimp only; rw [Equiv.apply_symm_apply])
      (fun ψ ↦ by ext w; dsimp only; rw [Equiv.symm_apply_apply])).isometryOfInner fun φ₁ φ₂ ↦ by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      exact Fintype.sum_equiv (splitBitsEquiv m m) _ _ fun _ ↦ rfl
  have hiso_ofLp : ∀ (φ : EuclideanSpace ℂ ((Fin m → Bool) × (Fin m → Bool)))
      (w : Fin (m + m) → Bool), (iso φ).ofLp w = φ.ofLp (splitBitsEquiv m m w) := fun _ _ ↦ rfl
  have hiso_exp : ∀ φ : EuclideanSpace ℂ ((Fin m → Bool) × (Fin m → Bool)),
      Matrix.toEuclideanCLM (n := Fin (m + m) → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-((β / 2 : ℝ) : ℂ)) •
          Matrix.reindex (splitBitsEquiv m m).symm (splitBitsEquiv m m).symm
            (H ⊗ₖ (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)))) (iso φ) =
      iso (Matrix.toEuclideanCLM (n := (Fin m → Bool) × (Fin m → Bool)) (𝕜 := ℂ)
        (NormedSpace.exp (((-(β / 2) : ℝ) : ℂ) •
          (H ⊗ₖ (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)))) φ) := by
    intro φ
    set M := ((-(β / 2) : ℝ) : ℂ) • (H ⊗ₖ (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ))
    have hreidx_smul : (-((β / 2 : ℝ) : ℂ)) •
        Matrix.reindex (splitBitsEquiv m m).symm (splitBitsEquiv m m).symm
          (H ⊗ₖ (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)) =
        Matrix.reindex (splitBitsEquiv m m).symm (splitBitsEquiv m m).symm M := by
      ext x y
      simp only [M, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, smul_eq_mul]
      push_cast; ring
    rw [hreidx_smul, toEuclideanCLM_exp, toEuclideanCLM_exp]
    set T1 := Matrix.toEuclideanCLM (n := Fin (m + m) → Bool) (𝕜 := ℂ)
      (Matrix.reindex (splitBitsEquiv m m).symm (splitBitsEquiv m m).symm M)
    set T2 := Matrix.toEuclideanCLM (n := (Fin m → Bool) × (Fin m → Bool)) (𝕜 := ℂ) M
    have hconj1 : ∀ ψ, T1 (iso ψ) = iso (T2 ψ) := fun ψ ↦ by
      ext w
      rw [hiso_ofLp, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
        Matrix.mulVec, dotProduct, dotProduct]
      exact Fintype.sum_equiv (splitBitsEquiv m m) _ _ fun z ↦ by
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, hiso_ofLp]
    have hconjPow : ∀ (n : ℕ) (ψ : EuclideanSpace ℂ ((Fin m → Bool) × (Fin m → Bool))),
        (T1 ^ n) (iso ψ) = iso ((T2 ^ n) ψ) := fun n ↦ by
      induction n with
      | zero => intro ψ; simp
      | succ k ih =>
        intro ψ
        rw [pow_succ', pow_succ']
        change T1 ((T1 ^ k) (iso ψ)) = iso (T2 ((T2 ^ k) ψ))
        rw [ih, hconj1]
    rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
    let ev1 := ContinuousLinearMap.apply ℂ (Qubits (m + m)) (iso φ)
    let ev2 := ContinuousLinearMap.apply ℂ
      (EuclideanSpace ℂ ((Fin m → Bool) × (Fin m → Bool))) φ
    have h1 := ((NormedSpace.expSeries_summable' (𝕂 := ℂ) T1).hasSum.map ev1
      ev1.continuous).tsum_eq
    have h2 := (((NormedSpace.expSeries_summable' (𝕂 := ℂ) T2).hasSum.map ev2
      ev2.continuous).map iso.toLinearMap iso.continuous).tsum_eq
    change ev1 _ = iso.toLinearMap (ev2 _)
    rw [← h1, ← h2]
    congr 1; funext n
    change (((n.factorial : ℂ)⁻¹) • (T1 ^ n)) (iso φ) =
      iso ((((n.factorial : ℂ)⁻¹) • (T2 ^ n)) φ)
    rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, map_smul, hconjPow]
  have hU_iso : unitaryEquiv U_max (ket (zeroBits (m + m))) =
      iso (Cslib.Quantum.maxEntangled (Fin m → Bool)) := hU_max
  have hut_eq : Matrix.toEuclideanCLM (n := Fin (m + m) → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-((β / 2 : ℝ) : ℂ)) •
          Matrix.reindex (splitBitsEquiv m m).symm (splitBitsEquiv m m).symm
            (H ⊗ₖ (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ))))
        (unitaryEquiv U_max (ket (zeroBits (m + m)))) =
      iso (thermofieldDoubleUnnorm H β) := by
    rw [hU_iso, hiso_exp, thermofieldDoubleUnnorm_eq]
  have hκ_eq : ‖unitaryEquiv U_max (ket (zeroBits (m + m)))‖ /
      ‖Matrix.toEuclideanCLM (n := Fin (m + m) → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-((β / 2 : ℝ) : ℂ)) •
          Matrix.reindex (splitBitsEquiv m m).symm (splitBitsEquiv m m).symm
            (H ⊗ₖ (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ))))
        (unitaryEquiv U_max (ket (zeroBits (m + m))))‖ = κ := by
    rw [hut_eq, hU_iso, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hratio_gibbs,
      hZ_eq_re]
    have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
    rw [hcard]
  have hnorm_tfd : (((‖Matrix.toEuclideanCLM (n := Fin (m + m) → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-((β / 2 : ℝ) : ℂ)) •
          Matrix.reindex (splitBitsEquiv m m).symm (splitBitsEquiv m m).symm
            (H ⊗ₖ (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ))))
        (unitaryEquiv U_max (ket (zeroBits (m + m))))‖⁻¹ : ℝ) : ℂ)) •
      Matrix.toEuclideanCLM (n := Fin (m + m) → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-((β / 2 : ℝ) : ℂ)) •
          Matrix.reindex (splitBitsEquiv m m).symm (splitBitsEquiv m m).symm
            (H ⊗ₖ (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ))))
        (unitaryEquiv U_max (ket (zeroBits (m + m)))) =
      WithLp.toLp 2 fun w ↦ (thermofieldDoubleState H β).ofLp (splitBitsEquiv m m w) := by
    rw [hut_eq, LinearIsometryEquiv.norm_map]
    ext w
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hiso_ofLp, thermofieldDoubleState_eq]
    rfl
  have hb_prec' : 20000 *
      (‖unitaryEquiv U_max (ket (zeroBits (m + m)))‖ /
        ‖Matrix.toEuclideanCLM (n := Fin (m + m) → Bool) (𝕜 := ℂ)
          (NormedSpace.exp ((-((β / 2 : ℝ) : ℂ)) •
            Matrix.reindex (splitBitsEquiv m m).symm (splitBitsEquiv m m).symm
              (H ⊗ₖ (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ))))
          (unitaryEquiv U_max (ket (zeroBits (m + m))))‖) * τ *
      Real.log (80000 *
        (‖unitaryEquiv U_max (ket (zeroBits (m + m)))‖ /
          ‖Matrix.toEuclideanCLM (n := Fin (m + m) → Bool) (𝕜 := ℂ)
            (NormedSpace.exp ((-((β / 2 : ℝ) : ℂ)) •
              Matrix.reindex (splitBitsEquiv m m).symm (splitBitsEquiv m m).symm
                (H ⊗ₖ (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ))))
            (unitaryEquiv U_max (ket (zeroBits (m + m))))‖) * τ / ε) *
      (2 : ℝ) ^ (-(b : ℤ)) ≤ ε := by
    rw [hκ_eq]; exact hb_prec
  have hb_width' : (b : ℝ) ≤
      Real.log (80000 *
        (‖unitaryEquiv U_max (ket (zeroBits (m + m)))‖ /
          ‖Matrix.toEuclideanCLM (n := Fin (m + m) → Bool) (𝕜 := ℂ)
            (NormedSpace.exp ((-((β / 2 : ℝ) : ℂ)) •
              Matrix.reindex (splitBitsEquiv m m).symm (splitBitsEquiv m m).symm
                (H ⊗ₖ (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ))))
            (unitaryEquiv U_max (ket (zeroBits (m + m))))‖) * τ / ε) ^ 3 := by
    rw [hκ_eq]; exact hb_width
  obtain ⟨anc, C, anc_state, k_win, winWires, winPat, hanc_norm, hanc_wires,
    hQ, hG, hprob, hdist⟩ :=
    hThm3 saExt hH_ext_psd U_max hs (by linarith) hτ1 hε0 hε1 hb_prec' hb_width'
  rw [hκ_eq] at hQ hG
  rw [hnorm_tfd] at hdist
  refine ⟨by rwa [← hZ_eq_re], ?_, anc, C, anc_state, k_win, winWires, winPat,
    hanc_norm, hanc_wires, hQ, hG, hprob, hdist⟩
  rwa [hZ_cast, hZ_eq_re] at hρ_eq

/-- **End-to-end Section 4 Linear Transport Preparation via Theorem 4 (`main.tex:177-188`,
Appendix D)**: For a discretized linear transport operator `A = H_coll + i L_adv` on `d * r`
phase-space qubits (where `H_coll = reindex (1 ⊗ (Σ - σ))` is the positive-semidefinite
dissipative scattering operator and `L_adv` is the Hermitian advection operator), applying
Theorem 4 to sparse access to `H_total = H_coll ⊗ D + L_adv ⊗ 1` prepares the normalized Wigner
state `|W(t)⟩ = exp(-t A) |W(0)⟩ / ‖exp(-t A) |W(0)⟩‖` to precision `ε` with query complexity
`O(κ · s · t · scaleTotal · log(κ τ_tot / ε))` and gate complexity
`O(κ · (d · r + log³(κ τ_tot / ε)) · s · t · scaleTotal · log(κ τ_tot / ε))` (linear in
dimension `d` and polylogarithmic in grid size and `1/ε`). -/
theorem linear_transport_schrodingerisation_complexity :
    ∃ (C_Q C_G : ℝ), 0 < C_Q ∧ 0 < C_G ∧
    ∀ {d r m_x m_k q ℓ s b : ℕ} {scaleTotal : ℝ}
      (hmk : m_x + m_k = d * r)
      (L_adv : Matrix (Fin (d * r) → Bool) (Fin (d * r) → Bool) ℂ),
      L_adv.IsHermitian →
      ∀ (Sigma_diag : (Fin m_k → Bool) → ℝ)
        (σ_scat : Matrix (Fin m_k → Bool) (Fin m_k → Bool) ℂ),
        (Matrix.diagonal (fun k ↦ (Sigma_diag k : ℂ)) - σ_scat).PosSemidef →
      let e_xk : (Fin (d * r) → Bool) ≃ (Fin m_x → Bool) × (Fin m_k → Bool) :=
        (Equiv.arrowCongr (finCongr hmk.symm) (Equiv.refl Bool)).trans (splitBitsEquiv m_x m_k)
      let H_coll : Matrix (Fin (d * r) → Bool) (Fin (d * r) → Bool) ℂ :=
        Matrix.reindex e_xk.symm e_xk.symm
          ((1 : Matrix (Fin m_x → Bool) (Fin m_x → Bool) ℂ) ⊗ₖ
            (Matrix.diagonal (fun k ↦ (Sigma_diag k : ℂ)) - σ_scat))
      let A : Matrix (Fin (d * r) → Bool) (Fin (d * r) → Bool) ℂ :=
        H_coll + Complex.I • L_adv
      ∀ (saTotal : SparseAccess (schrodingerisedTotalMatrix A q ((2 : ℝ) ^ ℓ)) s b scaleTotal)
        (U_init : Gate (d * r)) {t ε : ℝ},
        1 ≤ d → 1 ≤ r → 2 ≤ ℓ → ℓ + 2 ≤ q → 1 ≤ s → 0 ≤ t →
        let τ_tot := (s : ℝ) * t * scaleTotal
        1 ≤ τ_tot → 0 < ε → ε ≤ 1 / 2 →
        let W₀ := unitaryEquiv U_init (ket (zeroBits (d * r)))
        let W_t := Matrix.toEuclideanCLM (n := Fin (d * r) → Bool) (𝕜 := ℂ)
          (NormedSpace.exp ((-(t : ℂ)) • A)) W₀
        let κ := ‖W₀‖ / ‖W_t‖
        let Λ := Real.log (80000 * κ * τ_tot / ε)
        t * ‖Matrix.toEuclideanCLM (n := Fin (d * r) → Bool) (𝕜 := ℂ) H_coll‖ +
          6 + 2 * Λ ≤ (2 : ℝ) ^ ℓ →
        (2 : ℝ) ^ ℓ ≤ 4 * (τ_tot + 8 + 2 * Λ) →
        2 * Λ ≤ (2 : ℝ) ^ (q - ℓ) →
        (2 : ℝ) ^ (q - ℓ) ≤ 8 * Λ →
        512 * κ * τ_tot * (2 : ℝ) ^ (-(b : ℤ)) ≤ ε →
        (b : ℝ) ≤ (Real.log (128 * κ * τ_tot / ε)) ^ ((5 : ℝ) / 2) →
        ∃ (anc : ℕ) (C : OracleCircuit (statePrepOraclesGen saTotal U_init) (d * r + anc))
          (anc_state : Qubits anc) (k_win : ℕ)
          (winWires : Fin k_win → Fin (d * r + anc)) (winPat : Fin k_win → Bool),
          ‖anc_state‖ = 1 ∧
          (∀ i, d * r ≤ (winWires i).val) ∧
          (OracleCircuit.queryCount C : ℝ) ≤ C_Q * κ * τ_tot * Λ ∧
          (OracleCircuit.gateCount C : ℝ) ≤
            C_G * κ * ((d : ℝ) * (r : ℝ) + Λ ^ 3) * τ_tot * Λ ∧
          let P := patternProj winWires winPat
          let Ψ := OracleCircuit.eval C (ket (zeroBits (d * r + anc)))
          (1 / 2 : ℝ) ≤ ‖P Ψ‖ ^ 2 ∧
          ‖((‖P Ψ‖⁻¹ : ℝ) : ℂ) • P Ψ -
            tensorQubits (((‖W_t‖⁻¹ : ℝ) : ℂ) • W_t) anc_state‖ ≤ ε := by
  obtain ⟨C_Q, C_G, hCQ, hCG, hThm4⟩ := theorem_general_formulation
  refine ⟨C_Q, C_G, hCQ, hCG, ?_⟩
  intro d r m_x m_k q ℓ s b scaleTotal hmk L_adv hL_adv Sigma_diag σ_scat hColl_psd
    e_xk H_coll A saTotal U_init t ε hd hr hℓ2 hq_ge hs ht τ_tot hτ1 hε0 hε1 W₀ W_t κ Λ
    hL_lo hL_hi hΔ_lo hΔ_hi hb_prec hb_width
  have hH_coll_psd : H_coll.PosSemidef :=
    posSemidef_reindex e_xk (Matrix.PosSemidef.one.kronecker hColl_psd)
  have hhermA : hermitianPart A = H_coll :=
    hermitianPart_add_I_smul hH_coll_psd.isHermitian hL_adv
  have hH_psd : (hermitianPart A).PosSemidef := by rwa [hhermA]
  exact hThm4 hH_psd saTotal U_init hd hr hℓ2 hq_ge hs ht hτ1 hε0 hε1
    (by rwa [hhermA]) hL_hi hΔ_lo hΔ_hi hb_prec hb_width

end Papers.arxiv_2212_13969
