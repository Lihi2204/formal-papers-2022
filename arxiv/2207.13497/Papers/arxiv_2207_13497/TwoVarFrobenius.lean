module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Göloğlu, Lukas Kölsch, "Counting the
   number of non-isotopic Taniguchi semifields", arXiv:2207.13497,
   https://arxiv.org/abs/2207.13497. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13497.SylowEquivalence

/-!
# Two-Variable Frobenius Polynomials (`Section 4` preliminaries)

Auxiliary two-variable Frobenius polynomial evaluation and coefficient uniqueness over finite fields
of cardinality `p ^ m`, supporting `Proposition prop:firststep` (`MonomialReduction.lean`) and
`Proposition prop:2` (`Isotopy.lean`) in Faruk Göloğlu and Lukas Kölsch, *Counting the number of
non-isotopic Taniguchi semifields* (`arXiv:2207.13497`).

## Main declarations

- `conjByToProd`: transports a `ZMod p`-linear map between `TaniguchiMul` carriers to
  `(F × F) →ₗ[ZMod p] (F × F)`.
- `frobMod`, `pow_prime_pow_frobMod`, `mod_add_eq'`: modular reduction of Frobenius exponents
  into `Fin m`.
- `evalFrob2`, `frob2Mono`, `evalFrob2_frob2Mono`, `frob2_eq_of_eval_eq`: two-variable Frobenius
  polynomial evaluation and coefficient uniqueness.

## Source correspondence

- `taniguchi_sf_final_faruk.tex`:
  - Section 4: coefficient comparison of linearized polynomials on
    $\mathbb{F}_{p^m} \times \mathbb{F}_{p^m}$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_13497

section TwoVarFrobenius

/-- Transport a `ZMod p`-linear map between `TaniguchiMul` carriers to
`(F × F) →ₗ[ZMod p] (F × F)`. -/
def conjByToProd {p k₁ k₂ : ℕ} [Fact (Nat.Prime p)] {F : Type*} [Field F] [CharP F p]
    [Algebra (ZMod p) F] {α a b α' a' b' : F}
    (f : TaniguchiMul F p k₁ α a b →ₗ[ZMod p] TaniguchiMul F p k₂ α' a' b') :
    (F × F) →ₗ[ZMod p] (F × F) :=
  (TaniguchiMul.toProdLinearEquiv (ZMod p)).toLinearMap.comp
    (f.comp (TaniguchiMul.toProdLinearEquiv (ZMod p)).symm.toLinearMap)

@[simp, grind =] theorem conjByToProd_apply {p k₁ k₂ : ℕ} [Fact (Nat.Prime p)] {F : Type*}
    [Field F] [CharP F p] [Algebra (ZMod p) F] {α a b α' a' b' : F}
    (f : TaniguchiMul F p k₁ α a b →ₗ[ZMod p] TaniguchiMul F p k₂ α' a' b') (x y : F) :
    conjByToProd f (x, y) = (f ⟨(x, y)⟩).toProd := rfl

/-- Reduction of a Frobenius exponent `j : ℕ` modulo `m` into `Fin m`. -/
def frobMod (m j : ℕ) (hm : 0 < m) : Fin m :=
  ⟨j % m, Nat.mod_lt j hm⟩

@[simp, grind =] theorem frobMod_val (m j : ℕ) (hm : 0 < m) :
    (frobMod m j hm).val = j % m := rfl

theorem frobMod_eq_iff (m a b : ℕ) (hm : 0 < m) :
    frobMod m a hm = frobMod m b hm ↔ a % m = b % m :=
  ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩

/-- `x ^ (p ^ (j % m)) = x ^ (p ^ j)` in a field of cardinality `p ^ m`. -/
theorem pow_prime_pow_frobMod {p m : ℕ} {F : Type*} [Field F]
    [Fintype F] (hcard : Fintype.card F = p ^ m) (hm : 0 < m) (j : ℕ) (x : F) :
    x ^ (p ^ (frobMod m j hm).val) = x ^ (p ^ j) := by
  have hpow_m : ∀ z : F, z ^ (p ^ m) = z := fun z ↦ by
    rw [← hcard]; exact FiniteField.pow_card z
  have hmul_m : ∀ (y : F) (c : ℕ), y ^ (p ^ (m * c)) = y := fun y c ↦ by
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hpow_m]
  conv_rhs => rw [← Nat.div_add_mod j m]
  rw [pow_add, mul_comm (p ^ (m * (j / m))), pow_mul, hmul_m]
  rfl

/-- Evaluation of a two-variable Frobenius polynomial with coefficient matrix
`c : Fin m → Fin m → F`. -/
def evalFrob2 (p m : ℕ) {F : Type*} [Semiring F] (c : Fin m → Fin m → F) (x y : F) : F :=
  ∑ i : Fin m, ∑ j : Fin m, c i j * (x ^ (p ^ i.val) * y ^ (p ^ j.val))

theorem evalFrob2_zero (p m : ℕ) {F : Type*} [Semiring F] (x y : F) :
    evalFrob2 p m (0 : Fin m → Fin m → F) x y = 0 := by
  simp [evalFrob2]

theorem evalFrob2_add (p m : ℕ) {F : Type*} [Semiring F] (c d : Fin m → Fin m → F) (x y : F) :
    evalFrob2 p m (c + d) x y = evalFrob2 p m c x y + evalFrob2 p m d x y := by
  simp only [evalFrob2, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem evalFrob2_sub (p m : ℕ) {F : Type*} [Ring F] (c d : Fin m → Fin m → F) (x y : F) :
    evalFrob2 p m (c - d) x y = evalFrob2 p m c x y - evalFrob2 p m d x y := by
  simp only [evalFrob2, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem evalFrob2_sum {ι : Type*} (S : Finset ι) (p m : ℕ) {F : Type*} [Semiring F]
    (f : ι → Fin m → Fin m → F) (x y : F) :
    evalFrob2 p m (∑ s ∈ S, f s) x y = ∑ s ∈ S, evalFrob2 p m (f s) x y := by
  simp only [evalFrob2, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm (s := S)]
  simp_rw [Finset.sum_comm (s := S)]

/-- Indicator coefficient matrix for a single two-variable Frobenius monomial
`c * x ^ (p ^ a) * y ^ (p ^ b)`. -/
def frob2Mono (m a b : ℕ) (hm : 0 < m) {F : Type*} [Zero F] [DecidableEq (Fin m)] (c : F) :
    Fin m → Fin m → F :=
  fun i j ↦ if i = frobMod m a hm ∧ j = frobMod m b hm then c else 0

@[simp] theorem frob2Mono_apply (m a b : ℕ) (hm : 0 < m) {F : Type*} [Zero F]
    [DecidableEq (Fin m)] (c : F) (i j : Fin m) :
    frob2Mono m a b hm c i j = if i = frobMod m a hm ∧ j = frobMod m b hm then c else 0 := rfl

theorem evalFrob2_frob2Mono {p m : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq (Fin m)] (hcard : Fintype.card F = p ^ m) (hm : 0 < m)
    (a b : ℕ) (c x y : F) :
    evalFrob2 p m (frob2Mono m a b hm c) x y = c * x ^ (p ^ a) * y ^ (p ^ b) := by
  dsimp only [evalFrob2, frob2Mono]
  rw [Finset.sum_eq_single (frobMod m a hm)]
  · rw [Finset.sum_eq_single (frobMod m b hm)]
    · simp only [↓reduceIte, and_self, pow_prime_pow_frobMod hcard hm, mul_assoc]
    · intro j _ hne
      simp [hne]
    · exact absurd (Finset.mem_univ _)
  · intro i _ hne
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hne]
  · exact absurd (Finset.mem_univ _)

/-- Uniqueness of two-variable Frobenius polynomial coefficients over a field of size `p ^ m`. -/
theorem frob2_eq_of_eval_eq {p m : ℕ} [Fact (Nat.Prime p)] {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = p ^ m) (c d : Fin m → Fin m → F)
    (h : ∀ x y : F, evalFrob2 p m c x y = evalFrob2 p m d x y) :
    c = d := by
  have hdiff : ∀ x y : F, evalFrob2 p m (c - d) x y = 0 := fun x y ↦ by
    rw [evalFrob2_sub, h x y, sub_self]
  have hi : ∀ (y : F) (i : Fin m), ∑ j : Fin m, (c - d) i j * y ^ (p ^ j.val) = 0 := by
    intro y
    have h1 : ∀ x : F, ∑ i : Fin m,
        (∑ j : Fin m, (c - d) i j * y ^ (p ^ j.val)) * x ^ (p ^ i.val) = 0 := fun x ↦ by
      have hxy := hdiff x y
      simp only [evalFrob2] at hxy
      rw [← hxy]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    exact funext_iff.mp (frob_coeff_eq_zero_of_forall_eval_eq_zero F hcard _ h1)
  have h0 : c - d = 0 := by
    funext i j
    exact funext_iff.mp (frob_coeff_eq_zero_of_forall_eval_eq_zero F hcard _ fun y ↦ hi y i) j
  exact sub_eq_zero.mp h0

@[simp] theorem frobMod_val_self (m : ℕ) (hm : 0 < m) (j : Fin m) :
    frobMod m j.val hm = j :=
  Fin.ext (Nat.mod_eq_of_lt j.isLt)

lemma mod_eq_of_two_mul_lt {m a b : ℕ} (ha : a < m) (hb : b < m)
    (hmod : a % m = b % m) : a = b := by
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod

lemma three_k_eq_zero_mod_implies_eq {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k < m)
    (h3 : (3 * k) % m = 0) : m = 3 * k := by
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h3
  rcases q with _ | _ | q
  · omega
  · omega
  · have : m * (q + 2) ≥ m * 2 := Nat.mul_le_mul_left m (by omega)
    rw [← hq] at this
    omega

lemma dvd_sub_of_mod_eq {m a b : ℕ} (hle : b ≤ a) (h : a % m = b % m) : m ∣ a - b :=
  (Nat.modEq_iff_dvd' hle).mp h.symm

lemma dvd_sub_of_mod_eq_val {m a b : ℕ} (hle : b ≤ a) (hb : b < m) (h : a % m = b) :
    m ∣ a - b :=
  dvd_sub_of_mod_eq hle (h.trans (Nat.mod_eq_of_lt hb).symm)

lemma mod_add_eq' {m a b c d : ℕ} (h1 : a % m = c) (h2 : b % m = d) :
    (a + b) % m = (c + d) % m := by
  rw [Nat.add_mod a b, h1, h2]

lemma frobMod_eq_fin_iff {m : ℕ} (hm : 0 < m) (a : ℕ) (i : Fin m) :
    frobMod m a hm = i ↔ a % m = i.val :=
  ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩

lemma fin_eq_frobMod_iff {m : ℕ} (hm : 0 < m) (i : Fin m) (a : ℕ) :
    i = frobMod m a hm ↔ i.val = a % m :=
  ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩

lemma frobMod_add_ne_self {m k : ℕ} (hm : 0 < m) (hk1 : 1 ≤ k) (hkm : k < m) (j : Fin m) :
    frobMod m (k + j.val) hm ≠ j := by
  intro hA
  rw [frobMod_eq_fin_iff] at hA
  have hdvd : m ∣ (k + j.val) - j.val :=
    dvd_sub_of_mod_eq_val (Nat.le_add_left _ _) j.isLt hA
  have hsub : k + j.val - j.val = k := by omega
  rw [hsub] at hdvd
  have := Nat.le_of_dvd hk1 hdvd
  omega

lemma frobMod_pair_ne_swap {m a : ℕ} (hm : 0 < m) (ha1 : 1 ≤ a) (ham : a < m) (j : Fin m) :
    (frobMod m (a + j.val) hm, j) ≠ (j, frobMod m (a + j.val) hm) :=
  fun h ↦ frobMod_add_ne_self hm ha1 ham j (congrArg Prod.fst h)

lemma frobMod_add_pair_ne_cross {m a b : ℕ} (hm : 0 < m) (hab1 : 1 ≤ a + b) (habm : a + b < m)
    (i j : Fin m) :
    ¬ (frobMod m (a + j.val) hm = i ∧ j = frobMod m (b + i.val) hm) := by
  rintro ⟨hA, hB⟩
  rw [frobMod_eq_fin_iff] at hA
  rw [fin_eq_frobMod_iff] at hB
  have hsum : (a + j.val + (b + i.val)) % m = (i.val + j.val) % m := mod_add_eq' hA hB.symm
  have hdvd : m ∣ (a + j.val + (b + i.val)) - (i.val + j.val) :=
    dvd_sub_of_mod_eq (by omega) hsum
  have hs : a + j.val + (b + i.val) - (i.val + j.val) = a + b := by omega
  rw [hs] at hdvd
  have := Nat.le_of_dvd hab1 hdvd
  omega

lemma frobMod_add_eq_add_iff {m a b : ℕ} (hm : 0 < m) (ha : a < m) (hb : b < m) (j : Fin m) :
    frobMod m (a + j.val) hm = frobMod m (b + j.val) hm ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [frobMod_eq_iff] at h
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have hdvd := dvd_sub_of_mod_eq (by omega : a + j.val ≤ b + j.val) h.symm
    have hs : b + j.val - (a + j.val) = b - a := by omega
    rw [hs] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  · exact heq
  · have hdvd := dvd_sub_of_mod_eq (by omega : b + j.val ≤ a + j.val) h
    have hs : a + j.val - (b + j.val) = a - b := by omega
    rw [hs] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega

lemma eval_sum_frob2Mono_left {m a : ℕ} (hm : 0 < m) (ha1 : 1 ≤ a) (ha2 : 2 * a < m)
    {F : Type*} [AddCommMonoid F] (f g : Fin m → F) (j₀ : Fin m) :
    (∑ j : Fin m,
      (frob2Mono m (a + j.val) j.val hm (f j) + frob2Mono m j.val (a + j.val) hm (g j)))
      (frobMod m (a + j₀.val) hm) j₀ = f j₀ := by
  simp only [Finset.sum_apply, Pi.add_apply, frob2Mono_apply, frobMod_val_self]
  rw [Finset.sum_eq_single j₀]
  · have hneq := frobMod_add_ne_self hm ha1 (by omega) j₀
    simp only [and_self, ↓reduceIte]
    rw [ite_eq_right (fun h ↦ hneq h.1), add_zero]
  · intro j _ hne
    have h1 : ¬ (frobMod m (a + j₀.val) hm = frobMod m (a + j.val) hm ∧ j₀ = j) :=
      fun h ↦ hne h.2.symm
    have h2 : ¬ (frobMod m (a + j₀.val) hm = j ∧ j₀ = frobMod m (a + j.val) hm) :=
      frobMod_add_pair_ne_cross hm (by omega) (by omega) j j₀
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]
  · exact absurd (Finset.mem_univ j₀)

lemma eval_sum_frob2Mono_right {m a : ℕ} (hm : 0 < m) (ha1 : 1 ≤ a) (ha2 : 2 * a < m)
    {F : Type*} [AddCommMonoid F] (f g : Fin m → F) (j₀ : Fin m) :
    (∑ j : Fin m,
      (frob2Mono m (a + j.val) j.val hm (f j) + frob2Mono m j.val (a + j.val) hm (g j)))
      j₀ (frobMod m (a + j₀.val) hm) = g j₀ := by
  simp only [Finset.sum_apply, Pi.add_apply, frob2Mono_apply, frobMod_val_self]
  rw [Finset.sum_eq_single j₀]
  · have hneq := frobMod_add_ne_self hm ha1 (by omega) j₀
    simp only [and_self, ↓reduceIte]
    rw [ite_eq_right (fun h ↦ hneq h.2), zero_add]
  · intro j _ hne
    have h1 : ¬ (j₀ = frobMod m (a + j.val) hm ∧ frobMod m (a + j₀.val) hm = j) :=
      fun ⟨hA, hB⟩ ↦ frobMod_add_pair_ne_cross hm (by omega) (by omega) j j₀ ⟨hB, hA⟩
    have h2 : ¬ (j₀ = j ∧ frobMod m (a + j₀.val) hm = frobMod m (a + j.val) hm) :=
      fun h ↦ hne h.1.symm
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]
  · exact absurd (Finset.mem_univ j₀)

lemma eval_sum_frob2Mono_single_left {m a : ℕ} (hm : 0 < m)
    {F : Type*} [AddCommMonoid F] (f : Fin m → F) (r₀ : Fin m) :
    (∑ r : Fin m, frob2Mono m (a + r.val) r.val hm (f r))
      (frobMod m (a + r₀.val) hm) r₀ = f r₀ := by
  simp only [Finset.sum_apply, frob2Mono_apply, frobMod_val_self]
  rw [Finset.sum_eq_single r₀]
  · simp
  · intro r _ hne
    simp [Ne.symm hne]
  · exact absurd (Finset.mem_univ r₀)

lemma eval_sum_frob2Mono_single_right {m a : ℕ} (hm : 0 < m)
    {F : Type*} [AddCommMonoid F] (f : Fin m → F) (r₀ : Fin m) :
    (∑ r : Fin m, frob2Mono m r.val (a + r.val) hm (f r))
      r₀ (frobMod m (a + r₀.val) hm) = f r₀ := by
  simp only [Finset.sum_apply, frob2Mono_apply, frobMod_val_self]
  rw [Finset.sum_eq_single r₀]
  · simp
  · intro r _ hne
    simp [Ne.symm hne]
  · exact absurd (Finset.mem_univ r₀)

end TwoVarFrobenius

end Papers.arxiv_2207_13497
