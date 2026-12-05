module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrikant Utagi, Subhashish Banerjee, R.
   Srikanth, "On the eternal non-Markovianity of non-unital quantum channels", arXiv:2203.10625
   (v1), https://arxiv.org/abs/2203.10625, DOI: https://doi.org/10.1142/S0219749923500399.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Papers.arxiv_2203_10625.Defs

/-!
# Qudit Generalized Amplitude Damping and Non-Unital Divisibility

Section II.A of Shrikant Utagi, Subhashish Banerjee, and R. Srikanth, *On the eternal
non-Markovianity of non-unital quantum channels* (`arXiv:2203.10625v1`, L222--269).

## Main declarations

- `Papers.arxiv_2203_10625.quditADKraus`, `Papers.arxiv_2203_10625.quditADChannel`,
  `Papers.arxiv_2203_10625.quditGADChannel`, `Papers.arxiv_2203_10625.quditGADFixedPoint`:
  $d$-level AD/GAD Kraus operators, channels, and fixed point $\mathfrak{F} = \mathrm{diag}(p)$.
- `Papers.arxiv_2203_10625.quditGADChannel_apply_entries`,
  `Papers.arxiv_2203_10625.isQuantumChannel_quditGADChannel`,
  `Papers.arxiv_2203_10625.quditGADChannel_fixedPoint_iff`: entrywise action, CPTP proof, and
  uniqueness of the unit-trace fixed point.
- `Papers.arxiv_2203_10625.quditGAD_printed_eq_Egad_counterexample`,
  `Papers.arxiv_2203_10625.quditGAD_fin3_cpIndivisible_every_interval`: counterexamples to
  literal / and full $d = 3$ CP-divisibility.
- `Papers.arxiv_2203_10625.quditGADChannel_initial_traceNorm_deriv_nonpos`,
  `Papers.arxiv_2203_10625.quditGADChannel_sub_fixedPoint_initial_deriv_nonpos`,
  `Papers.arxiv_2203_10625.quditGADDiagChannel`,
  `Papers.arxiv_2203_10625.not_isEternallyCPIndivisible_quditGADDiagChannel`: initial trace-norm
  monotonicity and impossibility of eternal CP-indivisibility in the
  non-unital part.

## Source correspondence

- `arXiv_version.tex` L224--268.

## Formalization Notes

-  and  (`arXiv_version.tex` L254, L259) hold only when
  $d = 2$ and $\rho_{ii} = p_i$ (`quditGADChannel_sub_fixedPoint_traceNorm_eq_sqrt`), failing on
  general density matrices (`quditGAD_printed_eq_Egad_counterexample`).
- For $d = 3$ with $p = (2/5, 2/5, 1/5)$ and $\lambda(t) = 1 - e^{-2t}$, the full qudit GAD
  channel is CP-indivisible on every $[a, b]$ (`quditGAD_fin3_cpIndivisible_every_interval`), so
   holds specifically for the non-unital diagonal part `quditGADDiagChannel`
  (`not_isEternallyCPIndivisible_quditGADDiagChannel`).
-/

public section
noncomputable section

namespace Papers.arxiv_2203_10625
open Matrix Complex
open scoped MatrixOrder ComplexOrder

/-! ### 1. Qudit Amplitude Damping and GAD Channels -/

section MatrixParts
variable {n : Type*} [DecidableEq n]
private lemma single_diag_of_ne {k i j : n} (hij : i ≠ j) (v : ℂ) :
    Matrix.single k k v i j = 0 := by
  rw [Matrix.single_apply]; exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) hij

/-- Diagonal stationary state $\mathfrak{F} = \sum_l p_l |l\rangle\langle l|$ (L236). -/
def quditGADFixedPoint (p : n → ℝ) : Matrix n n ℂ := Matrix.diagonal fun l ↦ (p l : ℂ)
theorem quditGADFixedPoint_def (p : n → ℝ) :
    quditGADFixedPoint p = Matrix.diagonal fun l ↦ (p l : ℂ) := by rfl
@[simp] theorem quditGADFixedPoint_apply (p : n → ℝ) (i j : n) :
    quditGADFixedPoint p i j = if i = j then (p i : ℂ) else 0 := by
  simp [quditGADFixedPoint_def, Matrix.diagonal_apply]

/-- Off-diagonal part $\mathfrak{G}$ of a matrix $\rho$ (`arXiv_version.tex` L257). -/
def quditOffDiagPart (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else ρ i j
theorem quditOffDiagPart_def (ρ : Matrix n n ℂ) :
    quditOffDiagPart ρ = Matrix.of fun i j ↦ if i = j then 0 else ρ i j := by rfl
@[simp] theorem quditOffDiagPart_apply (ρ : Matrix n n ℂ) (i j : n) :
    quditOffDiagPart ρ i j = if i = j then 0 else ρ i j := by rfl
end MatrixParts

section ChannelDefs
variable {n : Type*} [Fintype n] [DecidableEq n]
private lemma diagonal_eq_sum_single (d : n → ℂ) :
    Matrix.diagonal d = ∑ i : n, d i • Matrix.single i i 1 := by
  ext a b; by_cases hab : a = b
  · subst hab; rw [Matrix.diagonal_apply_eq, Matrix.sum_apply, Finset.sum_eq_single a]
    exacts [by simp, fun i _ hia ↦ by simp [hia], by simp]
  · simp [Matrix.diagonal_apply_ne _ hab, Matrix.sum_apply, single_diag_of_ne hab]
private lemma sum_erase_single_diag (l : n) :
    ∑ k ∈ Finset.univ.erase l, Matrix.single k k (1 : ℂ) = 1 - Matrix.single l l 1 := by
  have h := Finset.add_sum_erase Finset.univ (fun k : n ↦ Matrix.single k k (1 : ℂ))
    (Finset.mem_univ l); have h1 : ∑ i : n, Matrix.single i i (1 : ℂ) = 1 := by
    simpa using (diagonal_eq_sum_single (fun _ : n ↦ (1 : ℂ))).symm
  exact eq_sub_of_add_eq' (h1 ▸ h)

/-- Kraus operators $E_{l,j}$ of the $d$-level AD channel $\mathcal{E}_l$. -/
def quditADKraus (l : n) (lam : ℝ) (j : n) : Matrix n n ℂ := if j = l then
    Matrix.single l l 1 + Real.sqrt (1 - lam) • ∑ k ∈ Finset.univ.erase l, Matrix.single k k 1
  else Real.sqrt lam • Matrix.single l j 1
theorem quditADKraus_def (l : n) (lam : ℝ) (j : n) : quditADKraus l lam j = if j = l then
      Matrix.single l l 1 + Real.sqrt (1 - lam) • ∑ k ∈ Finset.univ.erase l, Matrix.single k k 1
    else Real.sqrt lam • Matrix.single l j 1 := by rfl
/-- Diagonal form of the principal Kraus operator $E_{l,l}$. -/
theorem quditADKraus_self (l : n) (lam : ℝ) : quditADKraus l lam l =
    Matrix.diagonal fun k ↦ if k = l then 1 else (Real.sqrt (1 - lam) : ℂ) := by
  simp only [quditADKraus_def, ↓reduceIte, sum_erase_single_diag]; ext i j; by_cases hij : i = j
  · subst hij; by_cases hil : i = l
    exacts [by subst hil; simp, by simp [hil, Ne.symm hil, Complex.real_smul]]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij, single_diag_of_ne hij]
/-- Off-principal Kraus operator $E_{l,j} = \sqrt{\lambda}\,|l\rangle\langle j|$ for $j \ne l$. -/
theorem quditADKraus_of_ne {l j : n} (lam : ℝ) (hjl : j ≠ l) :
    quditADKraus l lam j = Real.sqrt lam • Matrix.single l j 1 := by simp [quditADKraus_def, hjl]

/-- The $l$-th $d$-level amplitude damping superoperator $\mathcal{E}_l$ (L228--234). -/
def quditADChannel (l : n) (lam : ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  krausChannel (quditADKraus l lam)
theorem quditADChannel_def (l : n) (lam : ℝ) :
    quditADChannel l lam = krausChannel (quditADKraus l lam) := by rfl
@[simp] theorem quditADChannel_apply (l : n) (lam : ℝ) (ρ : Matrix n n ℂ) :
    quditADChannel l lam ρ = ∑ j : n, quditADKraus l lam j * ρ * (quditADKraus l lam j)ᴴ := by
  simp [quditADChannel_def, krausChannel_apply]

/-- The $d$-level GAD channel $\mathcal{E}_G = \sum_l p_l \mathcal{E}_l$. -/
def quditGADChannel (p : n → ℝ) (lam : ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  ∑ l : n, p l • quditADChannel l lam
theorem quditGADChannel_def (p : n → ℝ) (lam : ℝ) :
    quditGADChannel p lam = ∑ l : n, p l • quditADChannel l lam := by rfl
@[simp] theorem quditGADChannel_apply (p : n → ℝ) (lam : ℝ) (ρ : Matrix n n ℂ) :
    quditGADChannel p lam ρ = ∑ l : n, p l • quditADChannel l lam ρ := by simp [quditGADChannel_def]

/-! ### 2. Channel Properties, Entrywise Formulas, Unitality, and Fixed Points -/

omit [DecidableEq n] in private lemma isCP_kraus {ι : Type*} [Fintype ι] (K : ι → Matrix n n ℂ) :
    IsCompletelyPositiveMap (krausChannel K) :=
  (isCompletelyPositiveMap_iff_isCompletelyPositive _).mpr
    (isCompletelyPositive_of_eq_sum_mul_conjTranspose K fun ρ ↦ krausChannel_apply K ρ)
private lemma single_mul_mul_conjTranspose_single (l j : n) (ρ : Matrix n n ℂ) :
    Matrix.single l j (1 : ℂ) * ρ * (Matrix.single l j (1 : ℂ))ᴴ = ρ j j • Matrix.single l l 1 := by
  ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · by_cases hal : l = a <;> by_cases hbl : l = b <;>
        simp [conjTranspose_apply, Matrix.single_apply, hal, hbl]
    exacts [fun x _ hxj ↦ by simp [Ne.symm hxj], by simp]
  exacts [fun x _ hxj ↦ by simp [conjTranspose_apply, Ne.symm hxj], by simp]

/-- Entrywise action of the component channel $\mathcal{E}_l$ for $\lambda \in [0, 1]$. -/
theorem quditADChannel_apply_entries (l : n) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (ρ : Matrix n n ℂ) :
    (∀ i : n, quditADChannel l lam ρ i i =
        (if i = l then (lam : ℂ) * ρ.trace else 0) + (1 - lam : ℂ) * ρ i i) ∧
      (∀ i j : n, i ≠ j → quditADChannel l lam ρ i j =
        (if l = i ∨ l = j then (Real.sqrt (1 - lam) : ℂ) else (1 - lam : ℂ)) * ρ i j) := by
  have hsq : ((Real.sqrt (1 - lam) : ℂ) * (Real.sqrt (1 - lam) : ℂ)) = (1 - lam : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt (sub_nonneg.mpr hlam1)
  have hmain (a b : n) : quditADChannel l lam ρ a b =
      (if a = l then (1 : ℂ) else (Real.sqrt (1 - lam) : ℂ)) * ρ a b *
        (if b = l then (1 : ℂ) else (Real.sqrt (1 - lam) : ℂ)) +
      if a = l ∧ b = l then (lam : ℂ) * ∑ j ∈ Finset.univ.erase l, ρ j j else 0 := by
    rw [quditADChannel_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    simp only [Matrix.add_apply, Matrix.sum_apply]; congr 1
    · rw [quditADKraus_self, diagonal_conjTranspose]
      have hstar : star (fun k : n ↦ if k = l then (1 : ℂ) else (Real.sqrt (1 - lam) : ℂ)) =
          fun k : n ↦ if k = l then (1 : ℂ) else (Real.sqrt (1 - lam) : ℂ) := by
        ext k; by_cases hk : k = l <;> simp [hk]
      rw [hstar, mul_diagonal, diagonal_mul]
    · have hoff : ∀ j ∈ Finset.univ.erase l,
          (quditADKraus l lam j * ρ * (quditADKraus l lam j)ᴴ) a b =
            if a = l ∧ b = l then (lam : ℂ) * ρ j j else 0 := fun j hj ↦ by
        rw [quditADKraus_of_ne lam (Finset.ne_of_mem_erase hj)]
        simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
          single_mul_mul_conjTranspose_single, smul_smul, Real.mul_self_sqrt hlam0]
        by_cases ha : a = l <;> by_cases hb : b = l
        exacts [by subst ha hb; simp [Complex.real_smul], by subst ha; simp [hb, Ne.symm hb],
          by subst hb; simp [ha, Ne.symm ha], by simp [ha, Ne.symm ha]]
      rw [Finset.sum_congr rfl hoff]; by_cases hab : a = l ∧ b = l <;> simp [hab, ← Finset.mul_sum]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [hmain i i]; by_cases hil : i = l
    · subst hil; have htr : ρ.trace = ρ i i + ∑ j ∈ Finset.univ.erase i, ρ j j := by
        simp only [trace, diag_apply]
        exact (Finset.add_sum_erase _ (fun j ↦ ρ j j) (Finset.mem_univ i)).symm
      have herase : ∑ j ∈ Finset.univ.erase i, ρ j j = ρ.trace - ρ i i := by linear_combination -htr
      simp only [↓reduceIte, and_self, one_mul, mul_one, herase]; ring
    · simp only [hil, ↓reduceIte, false_and, add_zero]; linear_combination ρ i i * hsq
  · rw [hmain i j]; have hnot : ¬ (i = l ∧ j = l) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)
    simp only [hnot, ↓reduceIte, add_zero]; by_cases hli : l = i
    · subst hli; simp only [↓reduceIte, hij.symm, true_or, one_mul]; ring
    · by_cases hlj : l = j; exacts [by subst hlj; simp [Ne.symm hli], by
        simp only [Ne.symm hli, Ne.symm hlj, hli, hlj, ↓reduceIte, or_self]
        linear_combination ρ i j * hsq]

/-- Entrywise action of $\mathcal{E}_G$ for $\sum_l p_l = 1$ and $\lambda \in [0, 1]$. -/
theorem quditGADChannel_apply_entries {p : n → ℝ} {lam : ℝ}
    (hpsum : ∑ l, p l = 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (ρ : Matrix n n ℂ) :
    (∀ i : n, quditGADChannel p lam ρ i i =
        (lam : ℂ) * ρ.trace * (p i : ℂ) + (1 - lam : ℂ) * ρ i i) ∧
      (∀ i j : n, i ≠ j → quditGADChannel p lam ρ i j =
        (((p i + p j) * Real.sqrt (1 - lam) + (1 - p i - p j) * (1 - lam) : ℝ) : ℂ) * ρ i j) := by
  have hpsumC : ∑ l : n, (p l : ℂ) = 1 := by exact_mod_cast hpsum
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [quditGADChannel_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      (quditADChannel_apply_entries _ hlam0 hlam1 ρ).1 i, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hpsumC, one_mul, Finset.sum_eq_single i]
    exacts [by simp [mul_comm, mul_left_comm], fun l _ hli ↦ by simp [Ne.symm hli], by simp]
  · simp only [quditGADChannel_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      (quditADChannel_apply_entries _ hlam0 hlam1 ρ).2 i j hij, ← mul_assoc, ← Finset.sum_mul]
    congr 1; have hsplit (l : n) :
        (p l : ℂ) * (if l = i ∨ l = j then (Real.sqrt (1 - lam) : ℂ) else (1 - lam : ℂ)) =
          (p l : ℂ) * (1 - lam : ℂ) +
            (if l = i then (p i : ℂ) * ((Real.sqrt (1 - lam) : ℂ) - (1 - lam : ℂ)) else 0) +
            (if l = j then (p j : ℂ) * ((Real.sqrt (1 - lam) : ℂ) - (1 - lam : ℂ)) else 0) := by
      by_cases hli : l = i
      · subst hli; simp only [true_or, ↓reduceIte, hij, add_zero]; ring
      · by_cases hlj : l = j
        exacts [by subst hlj; simp only [hli, or_true, ↓reduceIte]; ring, by simp [hli, hlj]]
    simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hpsumC,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]; push_cast; ring

/-- Each component amplitude damping map $\mathcal{E}_l$ is CPTP for $\lambda \in [0, 1]$. -/
theorem isQuantumChannel_quditADChannel (l : n) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) : IsQuantumChannel (quditADChannel l lam) := by
  rw [isQuantumChannel_iff, quditADChannel_def]
  refine ⟨isCP_kraus _, isTracePreservingMap_iff.mpr fun ρ ↦ ?_⟩; rw [← quditADChannel_def]
  simp only [trace, diag_apply, (quditADChannel_apply_entries l hlam0 hlam1 ρ).1]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum]
  simp only [Finset.mem_univ, ↓reduceIte]; ring

/-- $\mathcal{E}_G$ is CPTP for every probability vector $p$ and $\lambda \in [0, 1]$. -/
theorem isQuantumChannel_quditGADChannel {p : n → ℝ} {lam : ℝ}
    (hp : ∀ l, 0 ≤ p l) (hpsum : ∑ l, p l = 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsQuantumChannel (quditGADChannel p lam) := by
  let K : n × n → Matrix n n ℂ := fun q ↦ Real.sqrt (p q.1) • quditADKraus q.1 lam q.2
  have heq : quditGADChannel p lam = krausChannel K := by
    ext ρ a b; simp only [quditGADChannel_apply, quditADChannel_apply, krausChannel_apply,
      Fintype.sum_prod_type, K, conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.sum_apply, Matrix.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.mul_self_sqrt (hp l)]
  rw [isQuantumChannel_iff]; refine ⟨heq ▸ isCP_kraus K, isTracePreservingMap_iff.mpr fun ρ ↦ ?_⟩
  have hpsumC : ∑ l : n, (p l : ℂ) = 1 := by exact_mod_cast hpsum
  simp only [trace, diag_apply, (quditGADChannel_apply_entries hpsum hlam0 hlam1 ρ).1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpsumC, mul_one, ← Finset.mul_sum]; ring

/-- $\mathfrak{F} = \mathrm{diag}(p)$ is a density matrix for every probability vector $p$. -/
theorem isDensityMatrix_quditGADFixedPoint {p : n → ℝ}
    (hp : ∀ l, 0 ≤ p l) (hpsum : ∑ l, p l = 1) : (quditGADFixedPoint p).IsDensityMatrix := by
  rw [isDensityMatrix_iff, quditGADFixedPoint_def]
  exact ⟨PosSemidef.diagonal fun l ↦ by simpa using hp l, by rw [trace_diagonal]; norm_cast⟩

/-- At $\lambda = 0$, the qudit GAD channel reduces to the identity map. -/
theorem quditGADChannel_zero {p : n → ℝ} (hpsum : ∑ l, p l = 1) :
    quditGADChannel p 0 = LinearMap.id := by
  ext ρ i j; have hent := quditGADChannel_apply_entries hpsum le_rfl zero_le_one ρ
  by_cases hij : i = j; · subst hij; simpa using hent.1 i
  have h := hent.2 i j hij; simp only [sub_zero, Real.sqrt_one, mul_one] at h
  rw [h, LinearMap.id_apply]; push_cast; ring

/-- The qudit GAD channel is unital for $\lambda \in (0, 1]$ if and only if $p_l = 1/|n|$. -/
theorem isUnitalMap_quditGADChannel_iff {p : n → ℝ} {lam : ℝ}
    (hpsum : ∑ l, p l = 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    IsUnitalMap (quditGADChannel p lam) ↔ ∀ l : n, p l = (Fintype.card n : ℝ)⁻¹ := by
  have hcard_ne : (Fintype.card n : ℝ) ≠ 0 := fun h0 ↦ by
    have : IsEmpty n := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp h0); simp at hpsum
  have hent := quditGADChannel_apply_entries hpsum hlam0.le hlam1 (1 : Matrix n n ℂ)
  rw [isUnitalMap_iff]; refine ⟨fun hunital l ↦ ?_, fun hunif ↦ ?_⟩
  · have hll := congr_arg (fun M : Matrix n n ℂ ↦ (M l l).re) hunital
    have hd := hent.1 l; rw [trace_one, one_apply_eq] at hd; rw [hd, one_apply_eq] at hll
    have hre : lam * (Fintype.card n : ℝ) * p l + (1 - lam) = 1 := by simpa using hll
    rcases mul_eq_zero.mp (show lam * ((Fintype.card n : ℝ) * p l - 1) = 0 by linarith) with h0 | h1
    exacts [by linarith, by field_simp [hcard_ne]; linarith]
  · ext i j; by_cases hij : i = j
    · subst hij; rw [hent.1 i, trace_one, one_apply_eq, hunif i]; push_cast
      have hcardC : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast hcard_ne
      field_simp [hcardC]; ring
    · rw [hent.2 i j hij, one_apply_ne hij, mul_zero]

/-- $\mathfrak{F} = \mathrm{diag}(p)$ is fixed by $\mathcal{E}_G$ for $\lambda \in [0, 1]$. -/
theorem quditGADChannel_fixedPoint {p : n → ℝ} {lam : ℝ}
    (hpsum : ∑ l, p l = 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    quditGADChannel p lam (quditGADFixedPoint p) = quditGADFixedPoint p := by
  have hent := quditGADChannel_apply_entries hpsum hlam0 hlam1 (quditGADFixedPoint p)
  have htr : (quditGADFixedPoint p).trace = 1 := by
    rw [quditGADFixedPoint_def, trace_diagonal]; exact_mod_cast hpsum
  ext i j; by_cases hij : i = j
  exacts [by subst hij; rw [hent.1 i, htr]; simp; ring, by rw [hent.2 i j hij]; simp [hij]]

/-- Unique unit-trace fixed point of $\mathcal{E}_G$ for $\lambda \in (0, 1]$ (L236). -/
theorem quditGADChannel_fixedPoint_iff {p : n → ℝ} {lam : ℝ} {ρ : Matrix n n ℂ}
    (hp : ∀ l, 0 ≤ p l) (hpsum : ∑ l, p l = 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (htr : ρ.trace = 1) :
    quditGADChannel p lam ρ = ρ ↔ ρ = quditGADFixedPoint p := by
  refine ⟨fun hfix ↦ ?_, fun hρ ↦ hρ ▸ quditGADChannel_fixedPoint hpsum hlam0.le hlam1⟩
  have hent := quditGADChannel_apply_entries hpsum hlam0.le hlam1 ρ
  have hsqrt_lt : Real.sqrt (1 - lam) < 1 :=
    (Real.sqrt_lt_sqrt (by linarith) (by linarith)).trans_eq Real.sqrt_one
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam0.ne'
  ext i j; by_cases hij : i = j
  · subst hij; have hii : quditGADChannel p lam ρ i i = ρ i i := congr_fun (congr_fun hfix i) i
    rw [hent.1 i, htr, mul_one] at hii; simp only [quditGADFixedPoint_apply, ↓reduceIte]
    exact mul_left_cancel₀ hlamC (by linear_combination -hii)
  · have hij_eq : quditGADChannel p lam ρ i j = ρ i j := congr_fun (congr_fun hfix i) j
    rw [hent.2 i j hij] at hij_eq; simp only [quditGADFixedPoint_apply, hij, ↓reduceIte]
    have hw_le : p i + p j ≤ 1 := by
      have hpair := Finset.sum_le_univ_sum_of_nonneg (s := ({i, j} : Finset n)) hp
      rwa [Finset.sum_pair hij, hpsum] at hpair
    have hw_nonneg : 0 ≤ p i + p j := add_nonneg (hp i) (hp j)
    have hmu_lt : (p i + p j) * Real.sqrt (1 - lam) + (1 - p i - p j) * (1 - lam) < 1 := by
      by_cases hw0 : p i + p j = 0; exacts [by rw [sub_sub, hw0]; linarith,
        by have hw_pos : 0 < p i + p j := lt_of_le_of_ne hw_nonneg (Ne.symm hw0); nlinarith]
    exact mul_left_cancel₀ (sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hmu_lt.ne))
      (by linear_combination hij_eq)

/-- Unique unit-trace fixed point $|l\rangle\langle l|$ of $\mathcal{E}_l$ for $\lambda > 0$. -/
theorem quditADChannel_fixedPoint_iff (l : n) {lam : ℝ} {ρ : Matrix n n ℂ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (htr : ρ.trace = 1) :
    quditADChannel l lam ρ = ρ ↔ ρ = Matrix.single l l 1 := by
  let p : n → ℝ := fun k ↦ if k = l then 1 else 0
  have hp : ∀ k, 0 ≤ p k := fun k ↦ by dsimp [p]; split_ifs <;> norm_num
  have hch : quditGADChannel p lam = quditADChannel l lam := by
    rw [quditGADChannel_def, Finset.sum_eq_single l]
    exacts [by simp [p], fun k _ hkl ↦ by simp [p, hkl], by simp]
  have hfp : quditGADFixedPoint p = Matrix.single l l 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hil : i = l
      exacts [by subst hil; simp [p], by simp [p, hil, Ne.symm hil]]
    · simp [hij, single_diag_of_ne hij]
  rw [← hch, quditGADChannel_fixedPoint_iff hp (by simp [p]) hlam0 hlam1 htr, hfp]
private lemma quditGADChannel_single_diag {p : n → ℝ} {lam : ℝ}
    (hpsum : ∑ l, p l = 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (k : n) :
    quditGADChannel p lam (Matrix.single k k 1) =
      (lam : ℂ) • quditGADFixedPoint p + (1 - lam : ℂ) • Matrix.single k k 1 := by
  have hent := quditGADChannel_apply_entries hpsum hlam0 hlam1 (Matrix.single k k 1)
  ext i j; by_cases hij : i = j
  · subst hij; rw [hent.1 i, trace_single_eq_same]; by_cases hik : i = k
    exacts [by subst hik; simp, by simp [Ne.symm hik]]
  · rw [hent.2 i j hij, single_diag_of_ne hij, mul_zero]; simp [hij, single_diag_of_ne hij]
private lemma quditGADChannel_single_offdiag {p : n → ℝ} {lam : ℝ}
    (hpsum : ∑ l, p l = 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {a b : n} (hab : a ≠ b) :
    quditGADChannel p lam (Matrix.single a b 1) =
      (((p a + p b) * Real.sqrt (1 - lam) + (1 - p a - p b) * (1 - lam) : ℝ) : ℂ) •
        Matrix.single a b 1 := by
  have hent := quditGADChannel_apply_entries hpsum hlam0 hlam1 (Matrix.single a b 1)
  have hdiag0 (i : n) : Matrix.single a b (1 : ℂ) i i = 0 := by
    rw [Matrix.single_apply]
    exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.trans h2.symm) hab
  have htr : (Matrix.single a b (1 : ℂ)).trace = 0 := by simp [trace, diag_apply, hdiag0]
  ext i j; by_cases hij : i = j
  exacts [by subst hij; rw [hent.1 i, htr, hdiag0 i]; simp [hdiag0 i],
    by rw [hent.2 i j hij]; by_cases hia : a = i <;> by_cases hjb : b = j <;> simp [hia, hjb]]
end ChannelDefs

/-! ### 3. Source Discrepancy Counterexamples (, , and $d = 3$) -/
/-- Counterexample on `Fin 2` refuting  and  on density states. -/
theorem quditGAD_printed_eq_Egad_counterexample :
    let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]; let lam : ℝ := 1 / 2
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
    (∀ l, 0 ≤ p l) ∧ ∑ l, p l = 1 ∧ ρ.IsDensityMatrix ∧
      quditGADChannel p lam ρ ≠ lam • quditGADFixedPoint p +
        ((1 - lam) • quditGADFixedPoint p + Real.sqrt (1 - lam) • quditOffDiagPart ρ) ∧
      (quditGADChannel p lam ρ - quditGADFixedPoint p).traceNorm ≠
        Real.sqrt (1 - lam) * (quditOffDiagPart ρ).traceNorm := by
  intro p lam ρ; have hp : ∀ l : Fin 2, 0 ≤ p l := fun l ↦ by fin_cases l <;> norm_num [p]
  have hpsum : ∑ l : Fin 2, p l = 1 := by simp [Fin.sum_univ_two, p]; norm_num
  have hρ : ρ.IsDensityMatrix := by
    rw [isDensityMatrix_iff]; refine ⟨?_, by simp [ρ]⟩
    have hdiag : ρ = Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (1 : ℂ) else 0) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ρ]
    rw [hdiag]; exact PosSemidef.diagonal fun k ↦ by fin_cases k <;> simp
  have hent := quditGADChannel_apply_entries (lam := lam) hpsum (by norm_num) (by norm_num) ρ
  have h00 : quditGADChannel p lam ρ 0 0 = (2 / 3 : ℂ) := by
    rw [hent.1 0, hρ.trace]; simp [p, lam, ρ]; norm_num
  refine ⟨hp, hpsum, hρ, fun heq ↦ ?_, ?_⟩
  · have hval := congr_fun (congr_fun heq 0) 0; rw [h00] at hval
    simp only [Matrix.add_apply, Matrix.smul_apply, quditGADFixedPoint_apply, ↓reduceIte,
      quditOffDiagPart_apply, smul_zero, add_zero, p, lam, Matrix.cons_val_zero,
      Complex.real_smul] at hval; norm_num at hval
  · have hoff_zero : quditOffDiagPart ρ = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [quditOffDiagPart, ρ]
    rw [hoff_zero, traceNorm_zero, mul_zero]; intro htr0
    have hval := congr_fun (congr_fun (sub_eq_zero.mp (traceNorm_eq_zero_iff.mp htr0)) 0) 0
    rw [h00, quditGADFixedPoint_apply] at hval; simp [p] at hval; norm_num at hval

/-- Threshold obstruction to CP intermediate maps for the non-unital $d = 3$ GAD channel. -/
theorem quditGAD_fin3_not_cp_intermediate_of_exp_gt {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂)
    (hexp : Real.exp (-(t₂ - t₁)) > (96 + 88 * Real.exp (-t₁) + 16 * Real.exp (-t₁) ^ 2) /
      (264 - 48 * Real.exp (-t₁) - 16 * Real.exp (-t₁) ^ 2)) :
    let p : Fin 3 → ℝ := ![2 / 5, 2 / 5, 1 / 5]; let lam : ℝ → ℝ := fun t ↦ 1 - Real.exp (-2 * t)
    ¬ ∃ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ, IsCompletelyPositiveMap Φ ∧
      quditGADChannel p (lam t₂) = Φ.comp (quditGADChannel p (lam t₁)) := by
  intro p lam ⟨Φ, hΦ, hcomp⟩; set r : ℝ := Real.exp (-t₁); set s : ℝ := Real.exp (-(t₂ - t₁))
  have hr0 : 0 < r := Real.exp_pos _; have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs0 : 0 < s := Real.exp_pos _; have hs1 : s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrs0 : 0 < r * s := mul_pos hr0 hs0; have hrs1 : r * s < 1 := by nlinarith
  have hlam_t1 : lam t₁ = 1 - r ^ 2 := by simp only [lam, r, sq, ← Real.exp_add]; congr 1; ring_nf
  have hlam_t2 : lam t₂ = 1 - (r * s) ^ 2 := by
    have hmul : r * s = Real.exp (-t₂) := by simp only [r, s, ← Real.exp_add]; congr 1; ring
    simp only [lam, hmul, sq, ← Real.exp_add]; congr 1; ring_nf
  have hpsum : ∑ l : Fin 3, p l = 1 := by simp [Fin.sum_univ_three, p]; norm_num
  have hΦ_fix : Φ (quditGADFixedPoint p) = quditGADFixedPoint p := by
    have hf1 := quditGADChannel_fixedPoint (lam := lam t₁) hpsum (by nlinarith) (by nlinarith)
    have hf2 := quditGADChannel_fixedPoint (lam := lam t₂) hpsum (by nlinarith) (by nlinarith)
    have h := congr_arg Φ hf1.symm; rwa [← LinearMap.comp_apply, ← hcomp, hf2] at h
  have hΦ_diag (k : Fin 3) : (Φ (Matrix.single k k 1) k k).re = (1 - s ^ 2) * p k + s ^ 2 := by
    have hact := LinearMap.ext_iff.mp hcomp (Matrix.single k k 1)
    rw [LinearMap.comp_apply, hlam_t1, hlam_t2,
      quditGADChannel_single_diag hpsum (by nlinarith) (by nlinarith) k,
      quditGADChannel_single_diag hpsum (by nlinarith) (by nlinarith) k,
      map_add, map_smul, map_smul, hΦ_fix] at hact; have hkk := congr_fun (congr_fun hact k) k
    simp only [Matrix.add_apply, Matrix.smul_apply, quditGADFixedPoint_apply, ↓reduceIte,
      Matrix.single_apply_same, smul_eq_mul, mul_one] at hkk; push_cast at hkk
    have hval : Φ (Matrix.single k k 1) k k = (((1 - s ^ 2) * p k + s ^ 2 : ℝ) : ℂ) :=
      mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr0.ne'))
        (by push_cast; linear_combination -hkk); rw [hval, ofReal_re]
  have hΦ_off {a b : Fin 3} (hab : a ≠ b) : (Φ (Matrix.single a b 1) a b).re =
      s * ((p a + p b) + (1 - p a - p b) * r * s) / ((p a + p b) + (1 - p a - p b) * r) := by
    have hact := LinearMap.ext_iff.mp hcomp (Matrix.single a b 1)
    rw [LinearMap.comp_apply, hlam_t1, hlam_t2,
      quditGADChannel_single_offdiag hpsum (by nlinarith) (by nlinarith) hab,
      quditGADChannel_single_offdiag hpsum (by nlinarith) (by nlinarith) hab,
      sub_sub_cancel, sub_sub_cancel, Real.sqrt_sq hr0.le, Real.sqrt_sq hrs0.le, map_smul] at hact
    have hab_eq := congr_arg Complex.re (congr_fun (congr_fun hact a) b)
    simp only [Matrix.smul_apply, Matrix.single_apply_same, smul_eq_mul, mul_one,
      mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hab_eq
    have hpab_pos : 0 < (p a + p b) + (1 - p a - p b) * r := by
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> simp [p] <;> nlinarith
    apply mul_left_cancel₀ (show (0 : ℝ) < (p a + p b) * r + (1 - p a - p b) * r ^ 2 by
      nlinarith).ne'; rw [← hab_eq, mul_div_assoc', eq_div_iff hpab_pos.ne']; ring
  have hchoi := (isCompletelyPositiveMap_iff_choiBipartiteMatrix_posSemidef Φ).mp hΦ
  let w := ![1, 1, (-2 : ℝ)]; let v : Fin 3 × Fin 3 → ℂ := fun q ↦ if q.1 = q.2 then w q.1 else 0
  have hnonneg : 0 ≤ (star v ⬝ᵥ (choiBipartiteMatrix Φ) *ᵥ v).re :=
    (Complex.nonneg_iff.mp (hchoi.dotProduct_mulVec_nonneg v)).1
  have hquad : 3 * (star v ⬝ᵥ (choiBipartiteMatrix Φ) *ᵥ v).re =
      ((1 - s) * ((96 + 88 * r + 16 * r ^ 2) - (264 - 48 * r - 16 * r ^ 2) * s)) /
        (5 * (4 + r) * (3 + 2 * r)) := by
    have hc : star v ⬝ᵥ (choiBipartiteMatrix Φ) *ᵥ v = ∑ a : Fin 3, ∑ b : Fin 3,
        (w a : ℂ) * ((3 : ℝ)⁻¹ • Φ (Matrix.single a b 1) a b) * (w b : ℂ) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_eq_single a]
      · simp only [Pi.star_apply, v, ↓reduceIte, Complex.star_def, conj_ofReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.sum_eq_single b]
        exacts [by simp [choiBipartiteMatrix_apply, mul_assoc],
          fun j _ hjb ↦ by simp [Ne.symm hjb], by simp]
      exacts [fun i _ hia ↦ by simp [v, Ne.symm hia], by simp]
    have hexpand : 3 * (star v ⬝ᵥ (choiBipartiteMatrix Φ) *ᵥ v).re =
        ∑ a : Fin 3, ∑ b : Fin 3, w a * w b * (Φ (Matrix.single a b 1) a b).re := by
      rw [hc]; simp only [Complex.re_sum, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
        zero_mul, sub_zero, mul_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hexpand, Fin.sum_univ_three]; simp only [Fin.sum_univ_three]
    rw [hΦ_diag 0, hΦ_diag 1, hΦ_diag 2, hΦ_off (by decide), hΦ_off (by decide),
      hΦ_off (by decide), hΦ_off (by decide), hΦ_off (by decide), hΦ_off (by decide),
      show w 0 = 1 from rfl, show w 1 = 1 from rfl, show w 2 = -2 from rfl,
      show p 0 = 2 / 5 from rfl, show p 1 = 2 / 5 from rfl, show p 2 = 1 / 5 from rfl]
    field_simp [show (4 + r : ℝ) ≠ 0 by linarith, show (3 + 2 * r : ℝ) ≠ 0 by linarith]; ring
  have hB_pos : 0 < 264 - 48 * r - 16 * r ^ 2 := by nlinarith
  have hnum_neg : (96 + 88 * r + 16 * r ^ 2) - (264 - 48 * r - 16 * r ^ 2) * s < 0 := by
    linarith [(div_lt_iff₀ hB_pos).mp hexp]
  have hneg : 3 * (star v ⬝ᵥ (choiBipartiteMatrix Φ) *ᵥ v).re < 0 := hquad.symm ▸
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hnum_neg) (by positivity)
  linarith

/-- On `Fin 3`, the non-unital GAD family $\mathcal{E}_G(p, 1 - e^{-2t})$ with $p = (2/5, 2/5, 1/5)$
consists of CPTP channels starting at `id` and fails CP-divisibility on every $[a, b]$. -/
theorem quditGAD_fin3_cpIndivisible_every_interval :
    let p : Fin 3 → ℝ := ![2 / 5, 2 / 5, 1 / 5]; let lam : ℝ → ℝ := fun t ↦ 1 - Real.exp (-2 * t)
    (∀ t ≥ 0, IsQuantumChannel (quditGADChannel p (lam t))) ∧
      quditGADChannel p (lam 0) = LinearMap.id ∧ ¬ IsUnitalMap (quditGADChannel p (lam 1)) ∧
      (∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → ∃ t₁ t₂ : ℝ, a < t₁ ∧ t₁ < t₂ ∧ t₂ < b ∧
        ¬ ∃ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ, IsCompletelyPositiveMap Φ ∧
          quditGADChannel p (lam t₂) = Φ.comp (quditGADChannel p (lam t₁))) ∧
      ¬ IsCPDivisible (fun t ↦ quditGADChannel p (lam t)) := by
  intro p lam; have hp : ∀ l : Fin 3, 0 ≤ p l := fun l ↦ by fin_cases l <;> norm_num [p]
  have hpsum : ∑ l : Fin 3, p l = 1 := by simp [Fin.sum_univ_three, p]; norm_num
  have hint : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → ∃ t₁ t₂ : ℝ, a < t₁ ∧ t₁ < t₂ ∧ t₂ < b ∧
      ¬ ∃ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ, IsCompletelyPositiveMap Φ ∧
        quditGADChannel p (lam t₂) = Φ.comp (quditGADChannel p (lam t₁)) := fun a b ha hab ↦ by
    let t₁ := (a + b) / 2; have ht₁_gt_a : a < t₁ := by dsimp [t₁]; linarith
    have ht₁_pos : 0 < t₁ := lt_of_le_of_lt ha ht₁_gt_a; let r := Real.exp (-t₁)
    have hr0 : 0 < r := Real.exp_pos _; have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    let A := 96 + 88 * r + 16 * r ^ 2; let B := 264 - 48 * r - 16 * r ^ 2
    have hB_pos : 0 < B := by dsimp [B]; nlinarith
    have hBA_pos : 0 < B - A := (show B - A = (1 - r) * (168 + 32 * r) by dsimp [A, B]; ring) ▸
      mul_pos (by linarith) (by linarith)
    let δ := min ((b - t₁) / 2) ((B - A) / (2 * B))
    have hδ_pos : 0 < δ := lt_min (by dsimp [t₁]; linarith) (div_pos hBA_pos (by linarith))
    refine ⟨t₁, t₁ + δ, ht₁_gt_a, by linarith,
      by have hle := min_le_left ((b - t₁) / 2) ((B - A) / (2 * B)); dsimp [t₁] at hle ⊢; linarith,
      quditGAD_fin3_not_cp_intermediate_of_exp_gt ht₁_pos (by linarith) ?_⟩
    rw [show -(t₁ + δ - t₁) = -δ by ring, gt_iff_lt, div_lt_iff₀ hB_pos]
    have h := mul_le_mul_of_nonneg_left (min_le_right ((b - t₁) / 2) ((B - A) / (2 * B))) hB_pos.le
    rw [show B * ((B - A) / (2 * B)) = (B - A) / 2 by field_simp [hB_pos.ne']] at h
    nlinarith [Real.add_one_le_exp (-δ)]
  refine ⟨fun t ht ↦ isQuantumChannel_quditGADChannel hp hpsum
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
      (by simp only [lam]; linarith [Real.exp_pos (-2 * t)]),
    by rw [show lam 0 = 0 by simp [lam]]; exact quditGADChannel_zero hpsum, ?_, hint, fun hCP ↦ ?_⟩
  · rw [isUnitalMap_quditGADChannel_iff hpsum (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
      (by linarith [Real.exp_pos (-2 * (1 : ℝ))])]
    intro hunif; have h0 := hunif 0; norm_num [p] at h0
  · obtain ⟨t₁, t₂, ht₁, ht₁₂, _, hno⟩ := hint le_rfl zero_lt_one
    obtain ⟨Φ, hΦ, hcomp⟩ := isCPDivisible_iff.mp hCP ht₁.le ht₁₂.le
    exact hno ⟨Φ, hΦ.isCompletelyPositiveMap, hcomp⟩

/-! ### 4. Repaired Positive Results and Impossibility of Eternal Non-Unital CP-Indivisibility -/

private lemma nonpos_of_hasDerivWithinAt_Ici {f : ℝ → ℝ} {D : ℝ}
    (hderiv : HasDerivWithinAt f D (Set.Ici 0) 0) (hle : ∀ t ≥ 0, f t ≤ f 0) : D ≤ 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hderiv; let u : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hu_pos (k : ℕ) : 0 < u k := by dsimp [u]; positivity
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhdsWithin 0 (Set.Ici 0 \ {0})) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall fun k ↦ ⟨(hu_pos k).le, (hu_pos k).ne'⟩⟩
  refine le_of_tendsto' (hderiv.comp hu_tendsto) fun k ↦ ?_
  simp only [Function.comp_apply, slope_def_field, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle (u k) (hu_pos k).le)) (hu_pos k).le

/-- On `Fin 2`, when $\rho_{ii} = p_i$ with $p_0 + p_1 = 1$ and $\lambda \in [0, 1]$, both
 and  hold exact. -/
theorem quditGADChannel_sub_fixedPoint_traceNorm_eq_sqrt
    {p : Fin 2 → ℝ} {lam : ℝ} {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hpsum : p 0 + p 1 = 1) (hdiag : ∀ i : Fin 2, ρ i i = p i) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    quditGADChannel p lam ρ - quditGADFixedPoint p = Real.sqrt (1 - lam) • quditOffDiagPart ρ ∧
      (quditGADChannel p lam ρ - quditGADFixedPoint p).traceNorm =
        Real.sqrt (1 - lam) * (quditOffDiagPart ρ).traceNorm := by
  have hpsum' : ∑ l : Fin 2, p l = 1 := by rwa [Fin.sum_univ_two]
  have htr : ρ.trace = 1 := by
    simp only [trace, diag_apply, Fin.sum_univ_two, hdiag 0, hdiag 1]; exact_mod_cast hpsum
  have hent := quditGADChannel_apply_entries hpsum' hlam0 hlam1 ρ
  have hmat : quditGADChannel p lam ρ - quditGADFixedPoint p =
      Real.sqrt (1 - lam) • quditOffDiagPart ρ := by
    ext i j; by_cases hij : i = j
    · subst hij; rw [Matrix.sub_apply, hent.1 i, htr, hdiag i]; simp; ring
    · have hpij : p i + p j = 1 := by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
      rw [Matrix.sub_apply, hent.2 i j hij, sub_sub, hpij, sub_self]; simp [hij, Complex.real_smul]
  refine ⟨hmat, ?_⟩; rw [hmat, ← Complex.coe_smul, traceNorm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

section AllDimPositive
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Unconditional initial-time bipartite trace-norm bound refuting . -/
theorem quditGADChannel_initial_traceNorm_deriv_nonpos
    (k : Type*) [Fintype k] {p : n → ℝ} {lam : ℝ → ℝ} (hp : ∀ l, 0 ≤ p l) (hpsum : ∑ l, p l = 1)
    (hlam0 : lam 0 = 0) (hlam : ∀ t ≥ 0, 0 ≤ lam t ∧ lam t ≤ 1)
    {ρ₁ ρ₂ : Matrix (k × n) (k × n) ℂ} (hρ₁ : ρ₁.IsHermitian) (hρ₂ : ρ₂.IsHermitian) :
    (∀ t ≥ 0, (idTensorMap k (quditGADChannel p (lam t)) (ρ₁ - ρ₂)).traceNorm ≤
        (idTensorMap k (quditGADChannel p (lam 0)) (ρ₁ - ρ₂)).traceNorm) ∧ ∀ {D : ℝ},
      HasDerivWithinAt (fun t ↦ (idTensorMap k (quditGADChannel p (lam t)) (ρ₁ - ρ₂)).traceNorm)
        D (Set.Ici 0) 0 → D ≤ 0 := by
  have hle (t : ℝ) (ht : t ≥ 0) : (idTensorMap k (quditGADChannel p (lam t)) (ρ₁ - ρ₂)).traceNorm ≤
      (idTensorMap k (quditGADChannel p (lam 0)) (ρ₁ - ρ₂)).traceNorm := by
    rw [hlam0, quditGADChannel_zero hpsum, idTensorMap_id, LinearMap.id_apply]
    have hch := isQuantumChannel_quditGADChannel hp hpsum (hlam t ht).1 (hlam t ht).2
    exact traceNorm_apply_le_of_isPositiveMap
      (hch.isCompletelyPositiveMap.isPositiveMap_idTensorMap k)
      hch.isTracePreservingMap.idTensorMap (hρ₁.sub hρ₂)
  exact ⟨hle, fun hderiv ↦ nonpos_of_hasDerivWithinAt_Ici hderiv hle⟩

/-- Unconditional single-system initial-time trace-norm inequality (, L264). -/
theorem quditGADChannel_sub_fixedPoint_initial_deriv_nonpos
    {p : n → ℝ} {lam : ℝ → ℝ} (hp : ∀ l, 0 ≤ p l) (hpsum : ∑ l, p l = 1)
    (hlam0 : lam 0 = 0) (hlam : ∀ t ≥ 0, 0 ≤ lam t ∧ lam t ≤ 1)
    {ρ_S : Matrix n n ℂ} (hρ : ρ_S.IsHermitian) :
    (∀ t ≥ 0, (quditGADChannel p (lam t) ρ_S - quditGADFixedPoint p).traceNorm ≤
        (ρ_S - quditGADFixedPoint p).traceNorm) ∧ ∀ {D : ℝ}, HasDerivWithinAt
        (fun t ↦ (quditGADChannel p (lam t) ρ_S - quditGADFixedPoint p).traceNorm)
        D (Set.Ici 0) 0 → D ≤ 0 := by
  have hF := (isDensityMatrix_quditGADFixedPoint hp hpsum).isHermitian
  have hle (t : ℝ) (ht : t ≥ 0) : (quditGADChannel p (lam t) ρ_S - quditGADFixedPoint p).traceNorm ≤
      (ρ_S - quditGADFixedPoint p).traceNorm := by
    have hch := isQuantumChannel_quditGADChannel hp hpsum (hlam t ht).1 (hlam t ht).2
    conv_lhs => rw [← quditGADChannel_fixedPoint hpsum (hlam t ht).1 (hlam t ht).2, ← map_sub]
    exact traceNorm_apply_le_of_isPositiveMap hch.isPositiveMap hch.isTracePreservingMap (hρ.sub hF)
  refine ⟨hle, fun hderiv ↦ nonpos_of_hasDerivWithinAt_Ici hderiv fun t ht ↦ ?_⟩
  rw [hlam0, quditGADChannel_zero hpsum, LinearMap.id_apply]; exact hle t ht

/-- Diagonal population channel carrying the non-unital shift $\tau(t)$ of $\mathcal{E}_G$. -/
def quditGADDiagChannel (p : n → ℝ) (lam : ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun ρ := Matrix.diagonal fun i ↦ (lam : ℂ) * ρ.trace * (p i : ℂ) + (1 - lam : ℂ) * ρ i i
  map_add' ρ₁ ρ₂ := by
    ext i j; by_cases hij : i = j; exacts [by subst hij; simp [trace_add]; ring, by simp [hij]]
  map_smul' c ρ := by
    ext i j; by_cases hij : i = j; exacts [by subst hij; simp [trace_smul]; ring, by simp [hij]]
theorem quditGADDiagChannel_def (p : n → ℝ) (lam : ℝ) : ⇑(quditGADDiagChannel p lam) = fun ρ ↦
    Matrix.diagonal fun i ↦ (lam : ℂ) * ρ.trace * (p i : ℂ) + (1 - lam : ℂ) * ρ i i := by rfl
@[simp] theorem quditGADDiagChannel_apply (p : n → ℝ) (lam : ℝ) (ρ : Matrix n n ℂ) :
    quditGADDiagChannel p lam ρ =
      Matrix.diagonal fun i ↦ (lam : ℂ) * ρ.trace * (p i : ℂ) + (1 - lam : ℂ) * ρ i i := by rfl

/-- `quditGADDiagChannel p lam` is CPTP for probability vector $p$ and $\lambda \in [0, 1]$. -/
theorem isQuantumChannel_quditGADDiagChannel {p : n → ℝ} {lam : ℝ}
    (hp : ∀ l, 0 ≤ p l) (hpsum : ∑ l, p l = 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsQuantumChannel (quditGADDiagChannel p lam) := by
  let pinch : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := krausChannel fun i : n ↦ Matrix.single i i 1
  have hpinch (σ : Matrix n n ℂ) : pinch σ = Matrix.diagonal fun i ↦ σ i i := by
    simp only [pinch, krausChannel_apply, single_mul_mul_conjTranspose_single,
      ← diagonal_eq_sum_single]
  have hpinch_ch : IsQuantumChannel pinch := isQuantumChannel_iff.mpr ⟨isCP_kraus _,
    isTracePreservingMap_iff.mpr fun σ ↦ by rw [hpinch, trace_diagonal]; rfl⟩
  have heq : quditGADDiagChannel p lam = pinch.comp (quditGADChannel p lam) := by
    ext ρ i j; rw [LinearMap.comp_apply, hpinch, quditGADDiagChannel_apply]; by_cases hij : i = j
    exacts [by subst hij; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
      (quditGADChannel_apply_entries hpsum hlam0 hlam1 ρ).1 i], by simp [hij]]
  exact heq ▸ hpinch_ch.comp (isQuantumChannel_quditGADChannel hp hpsum hlam0 hlam1)

/-- `quditGADDiagChannel` shares the same action on `1` and shift $\tau$ as $\mathcal{E}_G$. -/
theorem quditGADDiagChannel_one_and_blochShiftVector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : OrthonormalHermitianBasis n ι) {p : n → ℝ} {lam : ℝ}
    (hpsum : ∑ l, p l = 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    quditGADDiagChannel p lam 1 = quditGADChannel p lam 1 ∧
      blochShiftVector B (quditGADDiagChannel p lam) =
        blochShiftVector B (quditGADChannel p lam) := by
  have hone : quditGADDiagChannel p lam 1 = quditGADChannel p lam 1 := by
    have hent := quditGADChannel_apply_entries hpsum hlam0 hlam1 1; ext i j; by_cases hij : i = j
    · subst hij; rw [quditGADDiagChannel_apply, Matrix.diagonal_apply_eq, hent.1 i, one_apply_eq]
    · rw [quditGADDiagChannel_apply, Matrix.diagonal_apply_ne _ hij, hent.2 i j hij,
        one_apply_ne hij, mul_zero]
  refine ⟨hone, ?_⟩; ext i; simp only [blochShiftVector_apply, OrthonormalHermitianBasis.g0_def,
    ← Complex.coe_smul, LinearMap.map_smul, hone]

/-- Exact composition law for `quditGADDiagChannel` when $\sum_l p_l = 1$ and $\lambda_1 < 1$. -/
theorem quditGADDiagChannel_comp {p : n → ℝ} {lam₁ lam₂ : ℝ}
    (hpsum : ∑ l, p l = 1) (hlam₁ : lam₁ < 1) : quditGADDiagChannel p lam₂ =
      (quditGADDiagChannel p ((lam₂ - lam₁) / (1 - lam₁))).comp (quditGADDiagChannel p lam₁) := by
  have hpsumC : ∑ l : n, (p l : ℂ) = 1 := by exact_mod_cast hpsum
  have hsubC : (1 - (lam₁ : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlam₁.ne')
  ext ρ i j; by_cases hij : i = j
  · subst hij; simp only [LinearMap.comp_apply, quditGADDiagChannel_apply, Matrix.diagonal_apply_eq,
      trace_diagonal]
    have htr : ∑ x : n, ((lam₁ : ℂ) * ρ.trace * (p x : ℂ) + (1 - lam₁ : ℂ) * ρ x x) = ρ.trace := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpsumC, mul_one, ← Finset.mul_sum]
      change (lam₁ : ℂ) * ρ.trace + (1 - lam₁ : ℂ) * ρ.trace = ρ.trace; ring
    rw [htr]; push_cast; field_simp [hsubC]; ring
  · simp [hij]

/-- On every $(0, \delta)$ with $\delta > 0$, any schedule $\lambda \ge 0$ continuous at $0$ with
$\lambda(0) = 0$ admits $0 < t_1 < t_2 < \delta$ with a CPTP intermediate channel. -/
theorem exists_cptp_intermediate_quditGADDiagChannel {p : n → ℝ} {lam : ℝ → ℝ}
    (hp : ∀ l, 0 ≤ p l) (hpsum : ∑ l, p l = 1) (hcont : ContinuousAt lam 0) (hlam0 : lam 0 = 0)
    (hlam : ∀ t ≥ 0, 0 ≤ lam t) {δ : ℝ} (hδ : 0 < δ) : ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < δ ∧
      ∃ Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ, IsQuantumChannel Φ ∧
        quditGADDiagChannel p (lam t₂) = Φ.comp (quditGADDiagChannel p (lam t₁)) := by
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  let δ₀ : ℝ := min δ η₀; have hδ₀_pos : 0 < δ₀ := lt_min hδ hη₀_pos
  have hlt1 : ∀ t ∈ Set.Ioo 0 δ₀, lam t < 1 := fun t ⟨ht0, htδ₀⟩ ↦ by
    have hd : dist t 0 < η₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact lt_of_lt_of_le htδ₀ (min_le_right _ _)
    have hlt := hη₀ hd
    rw [hlam0, Real.dist_eq, sub_zero, abs_of_nonneg (hlam t ht0.le)] at hlt; linarith
  have hpair : ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < δ₀ ∧ lam t₁ ≤ lam t₂ := by
    by_cases hex : ∃ t ∈ Set.Ioo 0 δ₀, 0 < lam t
    · obtain ⟨t₂, ⟨ht₂_pos, ht₂_lt⟩, hlam_t₂_pos⟩ := hex
      obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont (lam t₂) hlam_t₂_pos
      let t₁ := min (t₂ / 2) (η / 2); have ht₁_pos : 0 < t₁ := lt_min (by linarith) (by linarith)
      have hd := hη (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
      rw [hlam0, Real.dist_eq, sub_zero, abs_of_nonneg (hlam t₁ ht₁_pos.le)] at hd
      exact ⟨t₁, t₂, ht₁_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith), ht₂_lt, hd.le⟩
    · push Not at hex; exact ⟨δ₀ / 3, 2 * δ₀ / 3, by linarith, by linarith, by linarith,
        (hex _ ⟨by linarith, by linarith⟩).trans (hlam _ (by linarith))⟩
  obtain ⟨t₁, t₂, ht₁, ht₁₂, ht₂, hle⟩ := hpair
  have ht₁_lt1 : lam t₁ < 1 := hlt1 t₁ ⟨ht₁, lt_trans ht₁₂ ht₂⟩
  have h1_pos : 0 < 1 - lam t₁ := sub_pos.mpr ht₁_lt1
  exact ⟨t₁, t₂, ht₁, ht₁₂, lt_of_lt_of_le ht₂ (min_le_left _ _),
    quditGADDiagChannel p ((lam t₂ - lam t₁) / (1 - lam t₁)),
    isQuantumChannel_quditGADDiagChannel hp hpsum (div_nonneg (by linarith) h1_pos.le)
      ((div_le_one h1_pos).mpr (by linarith [hlt1 t₂ ⟨lt_trans ht₁ ht₁₂, ht₂⟩])),
    quditGADDiagChannel_comp hpsum ht₁_lt1⟩

/-- Impossibility of eternal CP-indivisibility in the non-unital part of the qudit GAD channel in
any finite dimension (, `arXiv_version.tex` L239--242). -/
theorem not_isEternallyCPIndivisible_quditGADDiagChannel {p : n → ℝ} {lam : ℝ → ℝ}
    (hp : ∀ l, 0 ≤ p l) (hpsum : ∑ l, p l = 1)
    (hcont : ContinuousAt lam 0) (hlam0 : lam 0 = 0) (hlam : ∀ t ≥ 0, 0 ≤ lam t) :
    ¬ IsEternallyCPIndivisible (fun t ↦ quditGADDiagChannel p (lam t)) := by
  intro heternal; obtain ⟨t₁, t₂, ht₁, ht₁₂, _, Φ, hΦ, hcomp⟩ :=
    exists_cptp_intermediate_quditGADDiagChannel hp hpsum hcont hlam0 hlam zero_lt_one
  exact isEternallyCPIndivisible_iff.mp heternal ht₁ ht₁₂ ⟨Φ, hΦ.isCompletelyPositiveMap, hcomp⟩
end AllDimPositive

end Papers.arxiv_2203_10625
