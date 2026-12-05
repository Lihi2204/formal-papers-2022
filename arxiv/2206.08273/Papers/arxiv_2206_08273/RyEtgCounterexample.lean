module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxi Li, Ruilin Ye, Xuanqiang Zhao, and
   Xin Wang, "Concentration of Data Encoding in Parameterized Quantum Circuits",
   arXiv:2206.08273 (v1), https://arxiv.org/abs/2206.08273, Advances in Neural Information
   Processing Systems (NeurIPS), 2022, 35: 19456-19469. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2206_08273.GeneralCircuit

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multi-Qubit $Y$-Mixing Instantiation and Counterexample to Generalization (II)

Formalizes multi-qubit parallel two-qubit entangling layers `pairedLayer`, proves equivalence to
ordered products of embedded two-qubit gates and establishes `IsYMixingUnitary` for arbitrary even
qubit counts `2 * k` on `CNOT`/`CZ` layers, and gives compiling counterexamples refuting the
unguarded Generalization (II) singular-value and $\lfloor D / 2 \rfloor$ divergence claims in
*Concentration of Data Encoding in Parameterized Quantum Circuits* (`arXiv:2206.08273v1`,
Supplementary Material Section B, line 1088).

## Main declarations

- `pairIndexEquiv`, `pairQubitEquiv`, `pairedLayer`, `pairedLayer_eq_prod_embedTwoQubit`,
  `isYMixingUnitary_pairedLayer`, `isYMixingUnitary_pairedLayer_cnotGate`,
  `isYMixingUnitary_pairedLayer_czGate`, `petzRenyiD2_integral_ryEtg_pairedCnot_le`:
  multi-qubit `IsYMixingUnitary` instantiation on $2k$-qubit parallel `CNOT`/`CZ` pairs.
- `singVal_ryTwoLayer_counterexample`: disproof of the unguarded two-layer singular-value claim
  $s_1(\mathcal{T}_{d-1}\mathcal{E}_{d-1}\mathcal{T}_d) \le \mathrm{e}^{-\sigma_0^2 / 2}$ for
  general CNOT layers on $n = 4$ qubits.
- `gen_ii_ryEtg_counterexample`: concrete $n = 4$, $D = 10$, $\sigma_0 = 1$ CNOT counterexample
  showing that Generalization (II) fails without `IsYMixingUnitary`.

## Source correspondence

- Appendix B, Generalization (II) (`arXiv_v1.tex` line 1088): `pairedLayer`,
  `isYMixingUnitary_pairedLayer_cnotGate`, `isYMixingUnitary_pairedLayer_czGate`,
  `petzRenyiD2_integral_ryEtg_pairedCnot_le`, `singVal_ryTwoLayer_counterexample`,
  `gen_ii_ryEtg_counterexample`.

## Formalization notes

- **Generalization (II) (`arXiv_v1.tex` line 1088)**: For $n \ge 3$ qubits, a layer of two-qubit
  `CNOT` or `CZ` gates need not mix nonzero $Y$-type Pauli strings out of $\{I, Y\}^n$, so
  $\mathcal{T}_{d-1}\mathcal{E}_{d-1}\mathcal{T}_d$ can have singular value $1$
  (`singVal_ryTwoLayer_counterexample`) and the $\lfloor D / 2 \rfloor$ concentration bound fails
  for $n = 4, D = 10$ with $\mathrm{CNOT}_{0,1}$ and $\mathrm{CNOT}_{2,3}$
  (`gen_ii_ryEtg_counterexample`). The bound holds when all entangling layers satisfy
  `IsYMixingUnitary`, such as parallel `CNOT`/`CZ` pairs covering all $2k$ qubits.
-/

public section

namespace Papers.arxiv_2206_08273

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

/-! ### Multi-Qubit Parallel Two-Qubit Layers and `IsYMixingUnitary` -/

section MultiQubitYMixing

/-- Canonical bijection `Fin k × Fin 2 ≃ Fin (2 * k)` pairing qubit `(2m, 2m + 1)`. -/
def pairIndexEquiv (k : ℕ) : Fin k × Fin 2 ≃ Fin (2 * k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))

theorem pairIndexEquiv_ne (k : ℕ) (m : Fin k) :
    pairIndexEquiv k (m, 0) ≠ pairIndexEquiv k (m, 1) :=
  fun h ↦ by simpa using (pairIndexEquiv k).injective h

/-- Equivalence between `QubitIndex (2 * k)` and `k` pairs of two-qubit indices. -/
def pairQubitEquiv (k : ℕ) : QubitIndex (2 * k) ≃ (Fin k → QubitIndex 2) where
  toFun r m b := r (pairIndexEquiv k (m, b))
  invFun s i := s ((pairIndexEquiv k).symm i).1 ((pairIndexEquiv k).symm i).2
  left_inv r := by funext i; simp
  right_inv s := by funext m b; simp

@[simp, grind =] theorem pairQubitEquiv_apply (k : ℕ) (r : QubitIndex (2 * k))
    (m : Fin k) (b : Fin 2) : pairQubitEquiv k r m b = r (pairIndexEquiv k (m, b)) := by rfl

/-- Parallel layer of $k$ two-qubit operators on disjoint qubit pairs in $2k$ qubits. -/
def pairedLayer (k : ℕ) (G : Fin k → Matrix (QubitIndex 2) (QubitIndex 2) ℂ) :
    Matrix (QubitIndex (2 * k)) (QubitIndex (2 * k)) ℂ :=
  (Matrix.piKronecker G).submatrix (pairQubitEquiv k) (pairQubitEquiv k)

theorem pairedLayer_def (k : ℕ) (G : Fin k → Matrix (QubitIndex 2) (QubitIndex 2) ℂ) :
    pairedLayer k G =
      (Matrix.piKronecker G).submatrix (pairQubitEquiv k) (pairQubitEquiv k) := by rfl

@[simp, grind =] theorem pairedLayer_apply (k : ℕ)
    (G : Fin k → Matrix (QubitIndex 2) (QubitIndex 2) ℂ) (r c : QubitIndex (2 * k)) :
    pairedLayer k G r c = ∏ m : Fin k, G m (pairQubitEquiv k r m) (pairQubitEquiv k c m) := by
  simp [pairedLayer_def, Matrix.piKronecker_apply]

@[simp, grind =] theorem pairedLayer_one (k : ℕ) :
    pairedLayer k (fun _ ↦ (1 : Matrix (QubitIndex 2) (QubitIndex 2) ℂ)) = 1 := by
  ext r c; rw [pairedLayer_def, Matrix.piKronecker_one, Matrix.submatrix_apply]
  by_cases h : r = c
  · subst h; simp
  · simp [h, (pairQubitEquiv k).injective.ne h]

@[simp, grind =] theorem pairedLayer_conjTranspose (k : ℕ)
    (G : Fin k → Matrix (QubitIndex 2) (QubitIndex 2) ℂ) :
    (pairedLayer k G)ᴴ = pairedLayer k (fun m ↦ (G m)ᴴ) := by
  ext r c; simp [pairedLayer_def]

theorem pairedLayer_mul (k : ℕ) (G H : Fin k → Matrix (QubitIndex 2) (QubitIndex 2) ℂ) :
    pairedLayer k G * pairedLayer k H = pairedLayer k (fun m ↦ G m * H m) := by
  ext r c; rw [Matrix.mul_apply]
  simp only [pairedLayer_def, Matrix.submatrix_apply]
  rw [(pairQubitEquiv k).sum_comp fun y ↦
    Matrix.piKronecker G (pairQubitEquiv k r) y * Matrix.piKronecker H y (pairQubitEquiv k c)]
  rw [← Matrix.mul_apply, Matrix.piKronecker_mul]

@[simp, grind =] theorem pairedLayer_trace (k : ℕ)
    (G : Fin k → Matrix (QubitIndex 2) (QubitIndex 2) ℂ) :
    (pairedLayer k G).trace = ∏ m : Fin k, (G m).trace := by
  rw [Matrix.trace]
  simp only [pairedLayer_def, Matrix.diag_apply, Matrix.submatrix_apply]
  rw [(pairQubitEquiv k).sum_comp fun y ↦ Matrix.piKronecker G y y]
  exact Matrix.trace_piKronecker G

/-- Unitarity of `pairedLayer k G` when each two-qubit block `G m` is unitary. -/
theorem conjTranspose_mul_pairedLayer (k : ℕ)
    {G : Fin k → Matrix (QubitIndex 2) (QubitIndex 2) ℂ} (hG : ∀ m, (G m)ᴴ * G m = 1) :
    (pairedLayer k G)ᴴ * pairedLayer k G = 1 := by
  rw [pairedLayer_conjTranspose, pairedLayer_mul]; simp [hG]

private lemma pairedLayer_update_one_eq_embedTwoQubit (k : ℕ) (m : Fin k)
    (M : Matrix (QubitIndex 2) (QubitIndex 2) ℂ) :
    pairedLayer k (Function.update (fun _ ↦ 1) m M) =
      embedTwoQubit (pairIndexEquiv k (m, 0)) (pairIndexEquiv k (m, 1))
        (pairIndexEquiv_ne k m) M := by
  ext r c; rw [pairedLayer_apply, embedTwoQubit_apply]
  have hiff : (∀ j : Fin (2 * k), j ≠ pairIndexEquiv k (m, 0) →
      j ≠ pairIndexEquiv k (m, 1) → r j = c j) ↔
      (∀ m' : Fin k, m' ≠ m → pairQubitEquiv k r m' = pairQubitEquiv k c m') := by
    refine ⟨fun h m' hm' ↦ funext fun b ↦ ?_, fun h j hj0 hj1 ↦ ?_⟩
    · refine h _ (fun heq ↦ hm' (congrArg Prod.fst ((pairIndexEquiv k).injective heq)))
        (fun heq ↦ hm' (congrArg Prod.fst ((pairIndexEquiv k).injective heq)))
    · obtain ⟨⟨m', b⟩, rfl⟩ := (pairIndexEquiv k).surjective j
      have hm' : m' ≠ m := fun heq ↦ by
        subst heq; fin_cases b; exacts [hj0 rfl, hj1 rfl]
      exact congrFun (h m' hm') b
  by_cases hc : ∀ m' : Fin k, m' ≠ m → pairQubitEquiv k r m' = pairQubitEquiv k c m'
  · rw [ite_eq_left (hiff.mpr hc),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), Function.update_self,
      Finset.prod_eq_one fun m' hm' ↦ by
        rw [Finset.mem_erase] at hm'
        rw [Function.update_of_ne hm'.1, hc m' hm'.1, Matrix.one_apply_eq], mul_one]
    congr 1 <;> ext b <;> fin_cases b <;> simp
  · rw [ite_eq_right (mt hiff.mp hc)]
    push Not at hc; obtain ⟨m', hm', hne⟩ := hc
    exact Finset.prod_eq_zero (Finset.mem_univ m') (by
      rw [Function.update_of_ne hm', Matrix.one_apply_ne hne])

private lemma pairedLayer_eq_prod_update (k : ℕ) :
    ∀ (l : List (Fin k)), l.Nodup →
      ∀ (G : Fin k → Matrix (QubitIndex 2) (QubitIndex 2) ℂ),
        (l.map fun m ↦ pairedLayer k (Function.update (fun _ ↦ 1) m (G m))).prod =
          pairedLayer k fun m ↦ if m ∈ l then G m else 1
  | [], _, _ => by simp
  | m :: ms, hnodup, G => by
    have hms := List.nodup_cons.mp hnodup
    rw [List.map_cons, List.prod_cons, pairedLayer_eq_prod_update k ms hms.2 G, pairedLayer_mul]
    congr 1; funext j
    by_cases hjm : j = m
    · subst hjm; simp [hms.1]
    · simp [hjm]

/-- Every `pairedLayer k G` equals the ordered product of the $k$ embedded two-qubit gates on
pairs `(pairIndexEquiv k (m, 0), pairIndexEquiv k (m, 1))`. -/
theorem pairedLayer_eq_prod_embedTwoQubit (k : ℕ)
    (G : Fin k → Matrix (QubitIndex 2) (QubitIndex 2) ℂ) :
    pairedLayer k G = (List.ofFn fun m : Fin k ↦
      embedTwoQubit (pairIndexEquiv k (m, 0)) (pairIndexEquiv k (m, 1))
        (pairIndexEquiv_ne k m) (G m)).prod := by
  have h := pairedLayer_eq_prod_update k (List.finRange k) (List.nodup_finRange k) G
  rw [show (fun m : Fin k ↦ if m ∈ List.finRange k then G m else 1) = G from
    funext fun m ↦ by simp [List.mem_finRange]] at h
  rw [← h, List.ofFn_eq_map]
  congr 1; exact List.map_congr_left fun m _ ↦ pairedLayer_update_one_eq_embedTwoQubit k m (G m)

private lemma pauliString_eq_pairedLayer (k : ℕ) (α : Fin (2 * k) → Fin 4) :
    pauliString α = pairedLayer k fun m : Fin k ↦
      twoQubitTensor (pauliBasis (α (pairIndexEquiv k (m, 0))))
        (pauliBasis (α (pairIndexEquiv k (m, 1)))) := by
  ext r c; rw [pauliString_apply, pairedLayer_apply]
  rw [← (pairIndexEquiv k).prod_comp fun i ↦ pauliBasis (α i) (r i) (c i),
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Fin.prod_univ_two, twoQubitTensor_apply]; rfl

private lemma pairedLayer_pauliTransition_trace (k : ℕ)
    (G : Fin k → Matrix (QubitIndex 2) (QubitIndex 2) ℂ) (α β : Fin (2 * k) → Fin 4) :
    (pairedLayer k G * pauliString α * (pairedLayer k G)ᴴ * pauliString β).trace =
      ∏ m : Fin k, (G m * twoQubitTensor (pauliBasis (α (pairIndexEquiv k (m, 0))))
        (pauliBasis (α (pairIndexEquiv k (m, 1)))) * (G m)ᴴ *
        twoQubitTensor (pauliBasis (β (pairIndexEquiv k (m, 0))))
          (pauliBasis (β (pairIndexEquiv k (m, 1))))).trace := by
  rw [pauliString_eq_pairedLayer k α, pauliString_eq_pairedLayer k β,
    pairedLayer_conjTranspose, pairedLayer_mul, pairedLayer_mul, pairedLayer_mul,
    pairedLayer_trace]

/-- If every two-qubit block `G m` satisfies `IsYMixingUnitary`, then `pairedLayer k G` satisfies
`IsYMixingUnitary` on `2 * k` qubits. -/
theorem isYMixingUnitary_pairedLayer {k : ℕ}
    {G : Fin k → Matrix (QubitIndex 2) (QubitIndex 2) ℂ} (hG : ∀ m, IsYMixingUnitary (G m)) :
    IsYMixingUnitary (pairedLayer k G) := by
  rw [isYMixingUnitary_def]
  refine ⟨conjTranspose_mul_pairedLayer k fun m ↦ (isYMixingUnitary_def _ |>.mp (hG m)).1,
    fun α β hα hβ ↦ ?_⟩
  rw [isYPauliString_def] at hα hβ
  have hne : ∃ i₀ : Fin (2 * k), α.1 i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact α.2 (funext fun i ↦ (hall i).trans (pauliZero_apply (2 * k) i).symm)
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨⟨m₀, b₀⟩, hm₀_eq⟩ := (pairIndexEquiv k).surjective i₀
  let a₂ : Fin 2 → Fin 4 := ![α.1 (pairIndexEquiv k (m₀, 0)), α.1 (pairIndexEquiv k (m₀, 1))]
  let b₂ : Fin 2 → Fin 4 := ![β.1 (pairIndexEquiv k (m₀, 0)), β.1 (pairIndexEquiv k (m₀, 1))]
  have ha₂_ne : a₂ ≠ pauliZero 2 := fun h ↦ hi₀ <| by
    have h0 := congrFun h b₀
    rw [pauliZero_apply] at h0
    rw [← hm₀_eq]
    fin_cases b₀ <;> simpa [a₂] using h0
  have ha₂_y : IsYPauliString a₂ := by
    rw [isYPauliString_def]; intro b
    fin_cases b <;> [exact hα (pairIndexEquiv k (m₀, 0)); exact hα (pairIndexEquiv k (m₀, 1))]
  have hfactor : (G m₀ * twoQubitTensor (pauliBasis (α.1 (pairIndexEquiv k (m₀, 0))))
      (pauliBasis (α.1 (pairIndexEquiv k (m₀, 1)))) * (G m₀)ᴴ *
      twoQubitTensor (pauliBasis (β.1 (pairIndexEquiv k (m₀, 0))))
        (pauliBasis (β.1 (pairIndexEquiv k (m₀, 1))))).trace = 0 := by
    by_cases hb₂ : b₂ = pauliZero 2
    · have hb0 : β.1 (pairIndexEquiv k (m₀, 0)) = 0 := by simpa [b₂] using congrFun hb₂ 0
      have hb1 : β.1 (pairIndexEquiv k (m₀, 1)) = 0 := by simpa [b₂] using congrFun hb₂ 1
      rw [hb0, hb1]
      simp_rw [twoQubitTensor_pauliBasis]
      rw [show (![0, 0] : Fin 2 → Fin 4) = pauliZero 2 from
        funext fun b ↦ by fin_cases b <;> simp [pauliZero_apply], pauliString_zero, mul_one,
        Matrix.trace_conj_of_conjTranspose_mul_self (isYMixingUnitary_def _ |>.mp (hG m₀)).1,
        trace_pauliString]
      change (if a₂ = pauliZero 2 then (2 : ℂ) ^ 2 else 0) = 0
      rw [ite_eq_right ha₂_ne]
    · have hb₂_y : IsYPauliString b₂ := by
        rw [isYPauliString_def]; intro b
        fin_cases b <;> [exact hβ (pairIndexEquiv k (m₀, 0)); exact hβ (pairIndexEquiv k (m₀, 1))]
      have h0 := (isYMixingUnitary_def _ |>.mp (hG m₀)).2 ⟨a₂, ha₂_ne⟩ ⟨b₂, hb₂⟩ ha₂_y hb₂_y
      rw [tracelessSubmatrix_apply, pauliTransition_apply] at h0
      have hre : ((G m₀ * pauliString a₂ * (G m₀)ᴴ * pauliString b₂).trace).re = 0 := by
        rcases mul_eq_zero.mp h0 with hinv | htr
        · norm_num at hinv
        · exact htr
      have hA_herm : (G m₀ * pauliString a₂ * (G m₀)ᴴ).IsHermitian := by
        rw [IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          pauliString_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc]
      have htr_conj : star (G m₀ * pauliString a₂ * (G m₀)ᴴ * pauliString b₂).trace =
          (G m₀ * pauliString a₂ * (G m₀)ᴴ * pauliString b₂).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA_herm.eq,
          (isHermitian_pauliString b₂).eq, Matrix.trace_mul_comm]
      have him : ((G m₀ * pauliString a₂ * (G m₀)ᴴ * pauliString b₂).trace).im = 0 := by
        have h := congrArg Complex.im htr_conj
        simp only [RCLike.star_def, Complex.conj_im] at h; linarith
      have htr0 : (G m₀ * pauliString a₂ * (G m₀)ᴴ * pauliString b₂).trace = 0 :=
        Complex.ext hre him
      simpa only [twoQubitTensor_pauliBasis, a₂, b₂] using htr0
  rw [tracelessSubmatrix_apply, pauliTransition_apply, pairedLayer_pauliTransition_trace,
    Finset.prod_eq_zero (Finset.mem_univ m₀) hfactor, Complex.zero_re, mul_zero]

/-- Parallel `CNOT` layer covering all `2 * k` qubits satisfies `IsYMixingUnitary`. -/
theorem isYMixingUnitary_pairedLayer_cnotGate (k : ℕ) :
    IsYMixingUnitary (pairedLayer k fun _ ↦ cnotGate) :=
  isYMixingUnitary_pairedLayer fun _ ↦ isYMixingUnitary_cnotGate

/-- Parallel `CZ` layer covering all `2 * k` qubits satisfies `IsYMixingUnitary`. -/
theorem isYMixingUnitary_pairedLayer_czGate (k : ℕ) :
    IsYMixingUnitary (pairedLayer k fun _ ↦ czGate) :=
  isYMixingUnitary_pairedLayer fun _ ↦ isYMixingUnitary_czGate

/-- Concrete $2k$-qubit `CNOT`-paired realization of the repaired Generalization (II)
concentration bound for `R_y`-only circuits. -/
theorem petzRenyiD2_integral_ryEtg_pairedCnot_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {k D : ℕ} {X : Fin (2 * k) × Fin D → Ω → ℝ}
    {μ σ : Fin (2 * k) → Fin D → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ j d, HasLaw (X (j, d))
      (gaussianReal (μ j d) ⟨(σ j d) ^ 2, sq_nonneg (σ j d)⟩) P)
    {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d, σ₀ ≤ σ j d) :
    let Etg : Fin (D - 1) → Matrix (QubitIndex (2 * k)) (QubitIndex (2 * k)) ℂ :=
      fun _ ↦ pairedLayer k fun _ ↦ cnotGate
    petzRenyiD2 (∫ ω, ryEtgEncodedState (fun j d ↦ X (j, d) ω) Etg ∂P)
        (maxMixedState (2 * k)) ≤
      log2 (1 + ((2 : ℝ) ^ (2 * k) - 1) * Real.exp (-((D / 2 : ℕ) : ℝ) * σ₀ ^ 2)) :=
  petzRenyiD2_integral_ryEtgEncodedState_le hX_indep hX_law
    (fun _ ↦ isYMixingUnitary_pairedLayer_cnotGate k) hσ₀ hσ

end MultiQubitYMixing

/-! ### Counterexamples to Generalization (II) Without `IsYMixingUnitary` -/

section GenIICounterexample

private lemma rotYTransition_of_isY {n : ℕ} (μ σ : Fin n → ℝ)
    {α β : Fin n → Fin 4} (h : IsYPauliString α ∨ IsYPauliString β) :
    Matrix.piKronecker (fun j ↦ rotYTransition (μ j) (σ j)) α β = if α = β then 1 else 0 := by
  rw [isYPauliString_def, isYPauliString_def] at h
  have hentry j : rotYTransition (μ j) (σ j) (α j) (β j) = if α j = β j then 1 else 0 := by
    have hj := h.imp (fun hα ↦ hα j) (fun hβ ↦ hβ j)
    generalize α j = a at hj ⊢; generalize β j = b at hj ⊢
    fin_cases a <;> fin_cases b <;> simp_all [rotYTransition_def]
  rw [Matrix.piKronecker_apply]; by_cases hab : α = β; · subst hab; simp [hentry]
  · simp only [hab, ↓reduceIte]; obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hentry j, hj])

private lemma pauliTransition_cnot23_col_yyii (α : Fin 4 → Fin 4) :
    pauliTransition (embedTwoQubit 2 3 (by decide) cnotGate) α ![3, 3, 0, 0] =
      if α = ![3, 3, 0, 0] then 1 else 0 := by
  rw [pauliTransition_embedTwoQubit_cnotGate]
  have hp : cnotPauliPerm (α 2, α 3) = (0, 0) ↔ α 2 = 0 ∧ α 3 = 0 := by
    constructor
    · intro h
      have h' := congrArg cnotPauliPerm h
      rw [cnotPauliPerm_involutive, cnotPauliPerm_zero_zero] at h'
      exact Prod.mk.inj h'
    · rintro ⟨h2, h3⟩; simp [h2, h3]
  have hfun : Function.update (Function.update α 2 (cnotPauliPerm (α 2, α 3)).1) 3
      (cnotPauliPerm (α 2, α 3)).2 = ![3, 3, 0, 0] ↔ α = ![3, 3, 0, 0] := by
    refine ⟨fun heq ↦ funext fun j ↦ ?_,
      fun heq ↦ by subst heq; ext j; fin_cases j <;> simp [cnotPauliPerm_def]⟩
    have h0 : α 0 = 3 := by simpa using congrFun heq 0
    have h1 : α 1 = 3 := by simpa using congrFun heq 1
    have h2 : (cnotPauliPerm (α 2, α 3)).1 = 0 := by simpa using congrFun heq 2
    have h3 : (cnotPauliPerm (α 2, α 3)).2 = 0 := by simpa using congrFun heq 3
    have h23 := hp.mp (Prod.ext h2 h3)
    fin_cases j <;> simp [h0, h1, h23.1, h23.2]
  by_cases hα : α = ![3, 3, 0, 0]
  · subst hα
    rw [ite_eq_left (hfun.mpr rfl), ite_eq_left rfl]
    simp [cnotPauliSign_def]
  · rw [ite_eq_right (mt hfun.mp hα), ite_eq_right hα]

private lemma pauliTransition_cnot01_col_yyii (α : Fin 4 → Fin 4) :
    pauliTransition (embedTwoQubit 0 1 (by decide) cnotGate) α ![3, 3, 0, 0] =
      if α = ![2, 1, 0, 0] then -1 else 0 := by
  rw [pauliTransition_embedTwoQubit_cnotGate]
  have hp : cnotPauliPerm (α 0, α 1) = (3, 3) ↔ α 0 = 2 ∧ α 1 = 1 := by
    constructor
    · intro h
      have h' := congrArg cnotPauliPerm h
      rw [cnotPauliPerm_involutive] at h'; simp only [cnotPauliPerm_def] at h'
      exact Prod.mk.inj h'
    · rintro ⟨h0, h1⟩; simp [h0, h1, cnotPauliPerm_def]
  have hfun : Function.update (Function.update α 0 (cnotPauliPerm (α 0, α 1)).1) 1
      (cnotPauliPerm (α 0, α 1)).2 = ![3, 3, 0, 0] ↔ α = ![2, 1, 0, 0] := by
    refine ⟨fun heq ↦ funext fun j ↦ ?_,
      fun heq ↦ by subst heq; ext j; fin_cases j <;> simp [cnotPauliPerm_def]⟩
    have h0 : (cnotPauliPerm (α 0, α 1)).1 = 3 := by simpa using congrFun heq 0
    have h1 : (cnotPauliPerm (α 0, α 1)).2 = 3 := by simpa using congrFun heq 1
    have h2 : α 2 = 0 := by simpa using congrFun heq 2
    have h3 : α 3 = 0 := by simpa using congrFun heq 3
    have h01 := hp.mp (Prod.ext h0 h1)
    fin_cases j <;> simp [h01.1, h01.2, h2, h3]
  by_cases hα : α = ![2, 1, 0, 0]
  · subst hα
    rw [ite_eq_left (hfun.mpr rfl), ite_eq_left rfl]
    simp [cnotPauliSign_def]
  · rw [ite_eq_right (mt hfun.mp hα), ite_eq_right hα]

/-- Counterexample refuting the intermediate singular-value claim of Generalization (II)
(`arXiv_v1.tex` line 1088): for `n = 4` and `Etg = embedTwoQubit 0 1 _ cnotGate` (a single CNOT
gate), the matrix $\mathcal{T}_{d-1} \mathcal{E}_{d-1} \mathcal{T}_d$ has singular value $1$,
exceeding $\mathrm{e}^{-\sigma_0^2 / 2}$ for every $\sigma_0 > 0$. -/
theorem singVal_ryTwoLayer_counterexample (μ₁ σ₁ μ₂ σ₂ : Fin 4 → ℝ) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) :
    let 𝒯₁ := tracelessSubmatrix (Matrix.piKronecker fun j ↦ rotYTransition (μ₁ j) (σ₁ j))
    let ℰ := tracelessSubmatrix (pauliTransition (embedTwoQubit 0 1 (by decide) cnotGate))
    let 𝒯₂ := tracelessSubmatrix (Matrix.piKronecker fun j ↦ rotYTransition (μ₂ j) (σ₂ j))
    ¬ ∀ i, (Matrix.toEuclideanLin (𝒯₁ * ℰ * 𝒯₂)).singularValues i ≤ Real.exp (-σ₀ ^ 2 / 2) := by
  intro 𝒯₁ ℰ 𝒯₂ hsing
  let M := 𝒯₁ * ℰ * 𝒯₂
  have hpsd := posSemidef_sub_mul_conjTranspose_of_singularValues_le (Q := M) hsing
  let γ : Fin 4 → Fin 4 := ![0, 0, 3, 0]
  have hγ_ne : γ ≠ pauliZero 4 := by
    intro h; have := congrFun h 2; simp [γ] at this
  have hγ_y : IsYPauliString γ := by rw [isYPauliString_def]; intro j; fin_cases j <;> simp [γ]
  let α₀ : TracelessPauli 4 := ⟨γ, hγ_ne⟩
  let v : TracelessPauli 4 → ℝ := Pi.single α₀ 1
  have hℰ_row (β : TracelessPauli 4) : ℰ α₀ β = if β = α₀ then 1 else 0 := by
    dsimp only [ℰ]
    rw [tracelessSubmatrix_apply, pauliTransition_embedTwoQubit_cnotGate]
    have hupd : Function.update (Function.update α₀.1 0 (cnotPauliPerm (α₀.1 0, α₀.1 1)).1) 1
        (cnotPauliPerm (α₀.1 0, α₀.1 1)).2 = α₀.1 := by
      ext j; fin_cases j <;> simp [α₀, γ, cnotPauliPerm_def]
    rw [hupd, show (α₀.1 0, α₀.1 1) = (0, 0) from rfl, cnotPauliSign_zero_zero]
    by_cases hβ : β = α₀
    · subst hβ; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (fun h ↦ hβ (Subtype.ext h.symm)), ite_eq_right hβ]
  have hT_row (μ' σ' : Fin 4 → ℝ) (β : TracelessPauli 4) :
      tracelessSubmatrix (Matrix.piKronecker fun j ↦ rotYTransition (μ' j) (σ' j)) α₀ β =
        if β = α₀ then 1 else 0 := by
    rw [tracelessSubmatrix_apply, rotYTransition_of_isY μ' σ' (Or.inl hγ_y)]
    by_cases h : β = α₀
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (fun h' ↦ h (Subtype.ext h'.symm)), ite_eq_right h]
  have hMT : Mᵀ *ᵥ v = v := by
    have hmul_row (A : Matrix (TracelessPauli 4) (TracelessPauli 4) ℝ)
        (hA : ∀ β, A α₀ β = if β = α₀ then 1 else 0) : Aᵀ *ᵥ v = v := by
      ext β; rw [mulVec, dotProduct, Fintype.sum_eq_single α₀]
      · simp [Matrix.transpose_apply, hA, v, Pi.single_apply]
      · intro α hα; simp [v, Pi.single_eq_of_ne hα]
    change (𝒯₁ * ℰ * 𝒯₂)ᵀ *ᵥ v = v
    rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hmul_row 𝒯₁ (hT_row μ₁ σ₁), hmul_row ℰ hℰ_row, hmul_row 𝒯₂ (hT_row μ₂ σ₂)]
  have hquad := hpsd.dotProduct_mulVec_nonneg v
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, star_trivial, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hMT, show v ⬝ᵥ v = 1 by simp [dotProduct, v, Pi.single_apply], mul_one,
    show Real.exp (-σ₀ ^ 2 / 2) ^ 2 = Real.exp (-σ₀ ^ 2) by rw [sq, ← Real.exp_add]; ring_nf,
    sub_nonneg] at hquad
  have hlt : Real.exp (-σ₀ ^ 2) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  linarith

private lemma alternatingChain_col_eq_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α₀ : ι) :
    ∀ (D : ℕ) (T : Fin D → Matrix ι ι ℝ) (E : Fin (D - 1) → Matrix ι ι ℝ),
      (∀ d α, T d α α₀ = if α = α₀ then 1 else 0) →
      (∀ i α, E i α α₀ = if α = α₀ then 1 else 0) →
      ∀ α, alternatingChain D T E α α₀ = if α = α₀ then 1 else 0
  | 0, _, _, _, _, α => by simp [Matrix.one_apply]
  | 1, T, _, hT, _, α => by simp [alternatingChain_one, hT 0 α]
  | D + 2, T, E, hT, hE, α => by
    have hih := alternatingChain_col_eq_single α₀ (D + 1) (fun d ↦ T d.succ) (fun i ↦ E i.succ)
      (fun d ↦ hT d.succ) (fun i ↦ hE i.succ)
    have hE0 : ∀ α, E (0 : Fin (D + 1)) α α₀ = if α = α₀ then 1 else 0 := hE (0 : Fin (D + 1))
    rw [alternatingChain_succ_succ, Matrix.mul_assoc, Matrix.mul_apply,
      Fintype.sum_eq_single α₀]
    · rw [Matrix.mul_apply, Fintype.sum_eq_single α₀]
      · rw [hT 0 α, hE0 α₀, ite_eq_left rfl, hih α₀, ite_eq_left rfl, mul_one, mul_one]
      · intro γ hγ; rw [hih γ, ite_eq_right hγ, mul_zero]
    · intro β hβ; rw [Matrix.mul_apply, Finset.sum_eq_zero]
      · rw [mul_zero]
      · intro γ _; by_cases hγ : γ = α₀
        · subst hγ; rw [hE0 β, ite_eq_right hβ, zero_mul]
        · rw [hih γ, ite_eq_right hγ, mul_zero]

/-- Concrete $4$-qubit, depth-$10$, CNOT-entangled counterexample showing that the unguarded
Generalization (II) bound in `arXiv_v1.tex` (line 1088) does not hold without an additional
$Y$-mixing condition such as `IsYMixingUnitary`. -/
theorem gen_ii_ryEtg_counterexample :
    let n : ℕ := 4; let D : ℕ := 10; let σ₀ : ℝ := 1
    let μ : Fin n → Fin D → ℝ := fun j d ↦ if j = 0 ∧ d = 0 then Real.pi / 2 else 0
    let σ : Fin n → Fin D → ℝ := fun _ _ ↦ σ₀
    let Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ := fun i ↦
      if (i : ℕ) = 0 then embedTwoQubit 0 1 (by decide) cnotGate
      else embedTwoQubit 2 3 (by decide) cnotGate
    let Ω := Fin n × Fin D → ℝ
    let P : Measure Ω := Measure.pi fun p ↦
      gaussianReal (μ p.1 p.2) ⟨(σ p.1 p.2) ^ 2, sq_nonneg (σ p.1 p.2)⟩
    0 < σ₀ ∧ (∀ j d, σ₀ ≤ σ j d) ∧
    iIndepFun (fun p (ω : Ω) ↦ ω p) P ∧
    (∀ j d, HasLaw (fun ω : Ω ↦ ω (j, d))
      (gaussianReal (μ j d) ⟨(σ j d) ^ 2, sq_nonneg (σ j d)⟩) P) ∧
    (∀ i, (Etg i)ᴴ * Etg i = 1) ∧
    log2 (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-((D / 2 : ℕ) : ℝ) * σ₀ ^ 2)) <
      petzRenyiD2 (∫ ω, ryEtgEncodedState (fun j d ↦ ω (j, d)) Etg ∂P)
        (maxMixedState n) := by
  intro n D σ₀ μ σ Etg Ω P
  let ν : Fin n × Fin D → Measure ℝ := fun p ↦
    gaussianReal (μ p.1 p.2) ⟨(σ p.1 p.2) ^ 2, sq_nonneg (σ p.1 p.2)⟩
  have : ∀ p, IsProbabilityMeasure (ν p) :=
    fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have hX_indep : iIndepFun (fun p (ω : Ω) ↦ ω p) P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hX_law : ∀ j d, HasLaw (fun ω : Ω ↦ ω (j, d))
      (gaussianReal (μ j d) ⟨(σ j d) ^ 2, sq_nonneg (σ j d)⟩) P :=
    fun j d ↦ (measurePreserving_eval ν (j, d)).hasLaw
  have hEtg : ∀ i : Fin (D - 1), (Etg i)ᴴ * Etg i = 1 := fun i ↦ by
    dsimp only [Etg]; split_ifs
    · exact conjTranspose_mul_embedTwoQubit 0 1 (by decide) conjTranspose_mul_cnotGate
    · exact conjTranspose_mul_embedTwoQubit 2 3 (by decide) conjTranspose_mul_cnotGate
  refine ⟨by norm_num [σ₀], fun _ _ ↦ le_rfl, hX_indep, hX_law, hEtg, ?_⟩
  rw [integral_ryEtgEncodedState_eq hX_indep hX_law hEtg, expectedRyEtgState_def,
    petzRenyiD2_pauliExpand_maxMixedState]
  let T : Fin D → Matrix (Fin n → Fin 4) (Fin n → Fin 4) ℝ :=
    fun d ↦ Matrix.piKronecker fun j ↦ rotYTransition (μ j d) (σ j d)
  let E : Fin (D - 1) → Matrix (Fin n → Fin 4) (Fin n → Fin 4) ℝ :=
    fun i ↦ pauliTransition (Etg i)
  let π : (Fin n → Fin 4) → ℝ := vecMul (zeroStatePauliCoords n) (alternatingChain D T E)
  let α₀ : Fin n → Fin 4 := ![3, 3, 0, 0]
  have hne : pauliZero n ≠ α₀ := fun h ↦ by
    have := congrFun h 0; simp [α₀] at this
  have hπ0 : π (pauliZero n) = 1 / 16 := by
    have hTr d β : T d (pauliZero n) β = if β = pauliZero n then 1 else 0 := by
      rw [show T d = Matrix.piKronecker fun j ↦ rotYTransition (μ j d) (σ j d) from rfl,
        Matrix.piKronecker_apply]
      by_cases h : β = pauliZero n
      · subst h; simp [pauliZero_apply]
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
        rw [pauliZero_apply] at hj; rw [ite_eq_right h]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [pauliZero_apply, hj])
    have hTc d α : T d α (pauliZero n) = if α = pauliZero n then 1 else 0 := by
      rw [show T d = Matrix.piKronecker fun j ↦ rotYTransition (μ j d) (σ j d) from rfl,
        Matrix.piKronecker_apply]
      by_cases h : α = pauliZero n
      · subst h; simp [pauliZero_apply]
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
        rw [pauliZero_apply] at hj; rw [ite_eq_right h]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [pauliZero_apply, hj])
    have hcol := alternatingChain_col_eq_single (pauliZero n) D T E hTc
      (fun i α ↦ pauliTransition_zero_right (hEtg i) α)
    change vecMul (zeroStatePauliCoords n) (alternatingChain D T E) (pauliZero n) = 1 / 16
    rw [vecMul, dotProduct, Fintype.sum_eq_single (pauliZero n)]
    · rw [hcol (pauliZero n), ite_eq_left rfl, mul_one, zeroStatePauliCoords_def]
      norm_num [n]
    · intro α hα; rw [hcol α, ite_eq_right hα, mul_zero]
  have hπα₀ : π α₀ = -(1 / 16 : ℝ) * Real.exp (-1) := by
    let Mtail := alternatingChain 9 (fun d : Fin 9 ↦ T d.succ) (fun i : Fin 8 ↦ E i.succ)
    have hα₀_y : IsYPauliString α₀ := by
      rw [isYPauliString_def]; intro j; fin_cases j <;> simp [α₀]
    have hMtail : ∀ α, Mtail α α₀ = if α = α₀ then 1 else 0 :=
      alternatingChain_col_eq_single α₀ 9 _ _
        (fun d α ↦ rotYTransition_of_isY (μ · d.succ) (σ · d.succ) (Or.inr hα₀_y))
        (fun i α ↦ by
          have hi : (i.succ : ℕ) ≠ 0 := Nat.succ_ne_zero i
          change pauliTransition (Etg i.succ) α α₀ = _
          simp only [Etg, hi, ↓reduceIte]
          exact pauliTransition_cnot23_col_yyii α)
    have hE0 : ∀ α, E ⟨0, by norm_num [D]⟩ α α₀ = if α = ![2, 1, 0, 0] then -1 else 0 := by
      intro α; change pauliTransition (Etg ⟨0, by norm_num [D]⟩) α α₀ = _
      simp only [Etg, ↓reduceIte]; exact pauliTransition_cnot01_col_yyii α
    have hchain_eq : alternatingChain D T E = T 0 * (E ⟨0, by norm_num [D]⟩ * Mtail) := by
      dsimp only [D, Mtail]; rw [alternatingChain_succ_succ, Matrix.mul_assoc]; rfl
    have hEM : ∀ α, (E ⟨0, by norm_num [D]⟩ * Mtail) α α₀ =
        if α = ![2, 1, 0, 0] then -1 else 0 := by
      intro α; rw [Matrix.mul_apply, Fintype.sum_eq_single α₀]
      · rw [hMtail α₀, ite_eq_left rfl, mul_one, hE0 α]
      · intro β hβ; rw [hMtail β, ite_eq_right hβ, mul_zero]
    have hTM : ∀ α, alternatingChain D T E α α₀ = -T 0 α ![2, 1, 0, 0] := fun α ↦ by
      rw [hchain_eq, Matrix.mul_apply, Fintype.sum_eq_single ![2, 1, 0, 0]]
      · rw [hEM ![2, 1, 0, 0], ite_eq_left rfl, mul_neg_one]
      · intro β hβ; rw [hEM β, ite_eq_right hβ, mul_zero]
    change vecMul (zeroStatePauliCoords n) (alternatingChain D T E) α₀ = _
    rw [vecMul, dotProduct]
    simp_rw [hTM]
    rw [Fintype.sum_eq_single ![1, 1, 0, 0]]
    · have hzero : zeroStatePauliCoords n ![1, 1, 0, 0] = 1 / 16 := by
        rw [zeroStatePauliCoords_def]; dsimp only
        rw [ite_eq_left (fun j ↦ by fin_cases j <;> simp)]
        norm_num [n]
      have hT0 : T 0 ![1, 1, 0, 0] ![2, 1, 0, 0] = Real.exp (-1) := by
        rw [show T 0 = Matrix.piKronecker fun j ↦ rotYTransition (μ j 0) (σ j 0) from rfl,
          Matrix.piKronecker_apply, Fin.prod_univ_four]
        have h0 : rotYTransition (μ 0 0) (σ 0 0) 1 2 = Real.exp (-1 / 2 : ℝ) := by
          simp [μ, σ, σ₀, rotYTransition_def]
        have h1 : rotYTransition (μ 1 0) (σ 1 0) 1 1 = Real.exp (-1 / 2 : ℝ) := by
          simp [μ, σ, σ₀, rotYTransition_def]
        have h2 : rotYTransition (μ 2 0) (σ 2 0) 0 0 = 1 := rotYTransition_zero_row _ _ 0
        have h3 : rotYTransition (μ 3 0) (σ 3 0) 0 0 = 1 := rotYTransition_zero_row _ _ 0
        change rotYTransition (μ 0 0) (σ 0 0) 1 2 * rotYTransition (μ 1 0) (σ 1 0) 1 1 *
          rotYTransition (μ 2 0) (σ 2 0) 0 0 * rotYTransition (μ 3 0) (σ 3 0) 0 0 = Real.exp (-1)
        rw [h0, h1, h2, h3, mul_one, mul_one, ← Real.exp_add]
        congr 1; ring
      rw [hzero, hT0]; ring
    · intro α hα
      by_cases hz : ∀ j : Fin 4, α j = 0 ∨ α j = 1
      · have hex : ∃ j : Fin 4, α j ≠ (![1, 1, 0, 0] : Fin 4 → Fin 4) j :=
          Function.ne_iff.mp hα
        obtain ⟨j, hj⟩ := hex
        have hTz : T 0 α ![2, 1, 0, 0] = 0 := by
          rw [show T 0 = Matrix.piKronecker fun i ↦ rotYTransition (μ i 0) (σ i 0) from rfl,
            Matrix.piKronecker_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          have hzj := hz j
          rcases j with ⟨k, hk⟩; interval_cases k
          · have h0' : α 0 = 0 := by rcases hzj with h0 | h1; exacts [h0, absurd h1 hj]
            change rotYTransition (μ 0 0) (σ 0 0) (α 0) 2 = 0
            rw [h0']; simp [rotYTransition_zero_row]
          · have h1' : α 1 = 0 := by rcases hzj with h0 | h1; exacts [h0, absurd h1 hj]
            change rotYTransition (μ 1 0) (σ 1 0) (α 1) 1 = 0
            rw [h1']; simp [rotYTransition_zero_row]
          · have h2' : α 2 = 1 := by rcases hzj with h0 | h1; exacts [absurd h0 hj, h1]
            change rotYTransition (μ 2 0) (σ 2 0) (α 2) 0 = 0
            rw [h2']; simp [rotYTransition_zero_col]
          · have h3' : α 3 = 1 := by rcases hzj with h0 | h1; exacts [absurd h0 hj, h1]
            change rotYTransition (μ 3 0) (σ 3 0) (α 3) 0 = 0
            rw [h3']; simp [rotYTransition_zero_col]
        rw [hTz, neg_zero, mul_zero]
      · rw [zeroStatePauliCoords_def]; dsimp only
        rw [ite_eq_right (fun h ↦ hz fun j ↦ h j), zero_mul]
  have hsum_ge : (π (pauliZero n)) ^ 2 + (π α₀) ^ 2 ≤ ∑ α : Fin n → Fin 4, (π α) ^ 2 := by
    rw [← Finset.sum_pair (f := fun α ↦ π α ^ 2) hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hlow : 1 + Real.exp (-2) ≤ (4 : ℝ) ^ n * ∑ α : Fin n → Fin 4, (π α) ^ 2 := by
    have h4 : (4 : ℝ) ^ n = 256 := by norm_num [n]
    have hmul : (4 : ℝ) ^ n * ((π (pauliZero n)) ^ 2 + (π α₀) ^ 2) = 1 + Real.exp (-2) := by
      rw [h4, hπ0, hπα₀, mul_add, neg_mul, neg_sq, mul_pow, ← Real.exp_nat_mul]
      norm_num; ring
    linarith [mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ n)]
  have hexp_gap : ((2 : ℝ) ^ n - 1) * Real.exp (-((D / 2 : ℕ) : ℝ) * σ₀ ^ 2) <
      Real.exp (-2) := by
    have he3 : (15 : ℝ) < Real.exp 3 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h3 : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h3; norm_num at h3 ⊢; linarith
    have hpow : (2 : ℝ) ^ n - 1 = 15 := by norm_num [n]
    have harg : -((D / 2 : ℕ) : ℝ) * σ₀ ^ 2 = -5 := by norm_num [D, σ₀]
    rw [hpow, harg, show (-5 : ℝ) = -3 + -2 by ring, Real.exp_add, ← mul_assoc]
    have hdiv : 15 * Real.exp (-3) < 1 := by
      rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 3)]; linarith
    simpa only [one_mul] using mul_lt_mul_of_pos_right hdiv (Real.exp_pos (-2))
  have hdiv_pos : 0 < 1 + ((2 : ℝ) ^ n - 1) * Real.exp (-((D / 2 : ℕ) : ℝ) * σ₀ ^ 2) := by
    positivity
  rw [log2_def, log2_def]
  exact Real.logb_lt_logb one_lt_two hdiv_pos (lt_of_lt_of_le (by linarith) hlow)

end GenIICounterexample

end Papers.arxiv_2206_08273
