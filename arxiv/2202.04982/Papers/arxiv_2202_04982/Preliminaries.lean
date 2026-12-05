module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srikanth Srinivasan, "A Robust Version of
   Hegedűs's Lemma, with Applications", arXiv:2202.04982, https://arxiv.org/abs/2202.04982, DOI:
   https://doi.org/10.46298/theoretics.23.5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Circuit.BooleanDegreeClosure
public import PaperLib.Computability.Circuit.HegedusLemma
public import PaperLib.Computability.Circuit.ProbabilisticDegree
public import PaperLib.Computability.Circuit.SmolenskyLowerBound
public import PaperLib.Probability.Concentration.BernoulliBernstein

import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries and Classical Foundations (`arXiv:2202.04982`, Sections 1–2 and Appendices A–B)

Formalizes the definitions, observations, facts, lemmas, corollaries, and theorems from Section 1,
Section 2 (`sec:prelims`), Appendix A (`appsec:lem2vslem1`), and Appendix B
(`appsec:string-lemma`) of Srikanth Srinivasan, *"A Robust Version of Hegedűs's Lemma, with
Applications"* (`arXiv:2202.04982`, TheoretiCS 2 (2023)), solely under standard Lean axioms:

* Hegedűs's lemma (`lem:Hegedus`, `main.tex:160–163`) and its linear-algebraic non-vanishing
  amplification (`clm:remark1`, `main.tex:1343–1346`).
* Bernstein's inequality for independent Bernoulli sums (`lemma_bernstein`, `lem:bernstein`,
  `main.tex:239–244`) and cube Hamming-weight bound (`weight_le_dim`).
* Symmetric Boolean functions `sB_n`, their spectrum `Spec f`, period `per(f)`, `k`-boundedness and
  boundedness parameter `B(f)`, Lu's standard decomposition `(g, h)`, `Observation 2.2`
  (`obs:decomp`, `main.tex:258–261`) with sharp bound `B(h) ≤ ⌈n / 3⌉ + 1` and compiling
  counterexample `not_observation_decomp_literal` for `B(h) ≤ ⌈n / 3⌉`, and the named families
  `Maj_n`, `Thr_n^t`, `EThr_n^t`, `MOD_n^{b, i}`, and `MOD_n^b`.
* Probabilistic polynomials, `ε`-error probabilistic degree `pdeg_ε^F(f)`, and `Fact 2.4`
  (`fac:pdeg`, `main.tex:285–294`: Majority error reduction, composition, and mutually exclusive
  sums).
* The commuting-words periodicity lemma (`lem:string`, `main.tex:332–336` and `1373–1379`) and its
  distinct-windows corollary (`cor:string`, `main.tex:339–346`).
* Lucas's theorem (`thm:lucas`, `main.tex:350–357`) and Lucas's tight layer-separation corollary
  (`cor:lucas`, `main.tex:361–378`).
-/

public section

namespace Papers.arxiv_2202_04982

open Finset Real MvPolynomial Cslib Cslib.BitString PaperLib PaperLib.BooleanCube
  PaperLib.Probability
open scoped BigOperators ENNReal

/-! ### Section 1 and Appendix A: Hegedűs's lemma and density amplification -/

/-- **Lemma (`lem:Hegedus`, `main.tex:160–163`, Hegedűs's lemma)**: over a field `F` of prime
characteristic `p > 0`, for positive integers `n, k, q` with `k ∈ [q, n - q]` and `q = p^ℓ` a
power of `p`, any polynomial `P ∈ F[x₁, …, xₙ]` vanishing at all `a ∈ {0, 1}^n_k` and not vanishing
at some `b ∈ {0, 1}^n_{k + q}` satisfies `q ≤ P.totalDegree`. -/
theorem lemma_hegedus {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n k q ℓ : ℕ} (hq_pow : q = p ^ ℓ) (hqk : q ≤ k)
    {P : MvPolynomial (Fin n) F}
    (hvan : ∀ a ∈ weightLayer n k, evalBitString P a = 0)
    {b : BitString n} (hb : b ∈ weightLayer n (k + q)) (hPb : evalBitString P b ≠ 0) :
    q ≤ P.totalDegree :=
  PaperLib.BooleanCube.hegedus_lemma hp hq_pow hqk hvan hb hPb

/-- **Claim (`clm:remark1`, `main.tex:1343–1346`, Appendix A)**: over a field `F` of prime
characteristic `p > 0`, for any `n, k, M : ℕ` (in particular `M = k + q` with `k ∈ [q, n - q]` and
`q = p^ℓ`), if some `P ∈ F[x₁, …, xₙ]` vanishes on all of `{0, 1}^n_k` and is nonzero at some
`b ∈ {0, 1}^n_M`, then there exists `Q ∈ F[x₁, …, xₙ]` of degree at most `P.totalDegree` vanishing
on all of `{0, 1}^n_k` and nonzero at at least a `(1 - 1 / p)`-fraction of `{0, 1}^n_M`. -/
theorem claim_remark1 {F : Type*} [Field F] [DecidableEq F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n k M : ℕ} {P : MvPolynomial (Fin n) F}
    (hvan : ∀ a ∈ weightLayer n k, evalBitString P a = 0)
    {b : BitString n} (hb : b ∈ weightLayer n M) (hPb : evalBitString P b ≠ 0) :
    ∃ Q : MvPolynomial (Fin n) F,
      Q.totalDegree ≤ P.totalDegree ∧
      (∀ a ∈ weightLayer n k, evalBitString Q a = 0) ∧
      1 - 1 / (p : ℝ) ≤
        (#((weightLayer n M).filter (fun c ↦ evalBitString Q c ≠ 0)) : ℝ) /
          (n.choose M : ℝ) := by
  obtain ⟨Q, hQd, hQvan, hQnz⟩ :=
    PaperLib.BooleanCube.exists_vanish_layer_dense_nonzero hp hvan hb hPb
  have hM_le : M ≤ n := by
    have hwb : weight b = M := mem_weightLayer.mp hb
    have hle : weight b ≤ n := by
      simpa [weight] using (card_filter_le (univ : Finset (Fin n)) (fun i ↦ b i = true))
    omega
  have hch_pos : (0 : ℝ) < (n.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM_le)
  exact ⟨Q, hQd, hQvan, (le_div_iff₀ hch_pos).mpr hQnz⟩

/-! ### Section 2: Bernstein's inequality -/

/-- **Lemma (`lem:bernstein`, `main.tex:239–244`, Bernstein's inequality)**: for mutually
independent Bernoulli random variables `X₁, …, Xₘ` with mean `q ∈ [0, 1]` and sum `X = ∑ᵢ Xᵢ`,
for every `θ > 0`, `Pr[|X - m q| > θ] ≤ 2 exp (-θ² / (2 m q (1 - q) + 2 θ / 3))`. -/
theorem lemma_bernstein {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {m : ℕ} {X : Fin m → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h1 : ∀ i, P {ω | X i ω = 1} = ENNReal.ofReal q)
    (h0 : ∀ i, P {ω | X i ω = 0} = ENNReal.ofReal (1 - q)) (hθ : 0 < θ) :
    (P {ω | θ < |(∑ i : Fin m, X i ω) - m * q|}).toReal ≤
      2 * Real.exp (-θ ^ 2 / (2 * m * q * (1 - q) + 2 * θ / 3)) :=
  PaperLib.Probability.iIndepFun_bernoulli_abs_sum_sub_gt_le hindep hmeas hq0 hq1 h1 h0 hθ

/-! ### Section 2.1: Symmetric Boolean functions and standard decomposition -/

/-- For each `w ∈ {0, …, n}`, canonical representative `BitString n` of Hamming weight `w`
(`1^w 0^{n - w}`). -/
def canonicalWeightVec (n w : ℕ) : BitString n :=
  fun i ↦ decide ((i : ℕ) < w)

@[simp]
theorem weight_canonicalWeightVec {n w : ℕ} (hw : w ≤ n) :
    weight (canonicalWeightVec n w) = w := by
  simp only [weight, canonicalWeightVec, decide_eq_true_eq]
  refine (card_nbij (fun i : Fin n ↦ (i : ℕ))
    (fun i hi ↦ mem_coe.mpr (mem_range.mpr (mem_filter.mp (mem_coe.mp hi)).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, (mem_range.mp (mem_coe.mp hj)).trans_le hw⟩,
      mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, mem_range.mp (mem_coe.mp hj)⟩), rfl⟩)).trans
    (card_range w)

/-- The **spectrum** `Spec f : Fin (n + 1) → Bool` of a symmetric Boolean function
`f : BooleanFunction n` (`main.tex:247–250`), satisfying `f a = spec f ⟨weight a, _⟩`. -/
@[expose]
def spec {n : ℕ} (f : BooleanFunction n) (w : ℕ) : Bool :=
  if w ≤ n then f (canonicalWeightVec n w) else false

theorem spec_of_le {n w : ℕ} (f : BooleanFunction n) (hw : w ≤ n) :
    spec f w = f (canonicalWeightVec n w) := by
  simp [spec, hw]

@[simp]
theorem spec_false {n : ℕ} (w : ℕ) : spec (fun _ : BitString n ↦ false) w = false := by
  simp [spec]

theorem weight_le_dim {n : ℕ} (x : BitString n) : weight x ≤ n := by
  simpa [weight] using (card_filter_le (univ : Finset (Fin n)) (fun i ↦ x i = true))

theorem spec_weight_eq {n : ℕ} {f : BooleanFunction n} (hf : f.IsSymmetric) (x : BitString n) :
    spec f (weight x) = f x := by
  rcases hf.exists_eq_comp_weight with ⟨a, ha⟩
  have hwx := weight_le_dim x
  simp only [spec, hwx, ↓reduceIte]
  rw [← ha (canonicalWeightVec n (weight x)), weight_canonicalWeightVec hwx, ha x]

/-- Construct a symmetric Boolean function `f ∈ sB_n` from its spectrum `s : ℕ → Bool`. -/
def ofSpec (n : ℕ) (s : ℕ → Bool) : BooleanFunction n :=
  fun x ↦ s (weight x)

theorem isSymmetric_ofSpec (n : ℕ) (s : ℕ → Bool) : (ofSpec n s).IsSymmetric := by
  intro x y hxy
  simp [ofSpec, hxy]

@[simp]
theorem spec_ofSpec {n w : ℕ} (s : ℕ → Bool) (hw : w ≤ n) :
    spec (ofSpec n s) w = s w := by
  simp [spec, hw, ofSpec, weight_canonicalWeightVec hw]

/-- `HasSymPeriod n f b` holds when `b ≥ 1` and `spec f i = spec f (i + b)` for all
`i ∈ [0, n - b]` (`main.tex:252`). -/
@[expose]
def HasSymPeriod (n : ℕ) (f : BooleanFunction n) (b : ℕ) : Prop :=
  1 ≤ b ∧ ∀ i : ℕ, i + b ≤ n → spec f i = spec f (i + b)

/-- The **period** `per(f)` of a symmetric Boolean function `f ∈ sB_n`: the smallest positive
integer `b` such that `spec f i = spec f (i + b)` for all `i ∈ [0, n - b]` (`main.tex:252`). -/
noncomputable def symPeriod {n : ℕ} (f : BooleanFunction n) : ℕ :=
  sInf {b : ℕ | HasSymPeriod n f b}

theorem hasSymPeriod_symPeriod {n : ℕ} (f : BooleanFunction n) :
    HasSymPeriod n f (symPeriod f) :=
  Nat.sInf_mem (s := {b : ℕ | HasSymPeriod n f b}) ⟨n + 1, by omega, fun i hi ↦ by omega⟩

theorem symPeriod_pos {n : ℕ} (f : BooleanFunction n) : 1 ≤ symPeriod f :=
  (hasSymPeriod_symPeriod f).1

theorem symPeriod_le {n b : ℕ} {f : BooleanFunction n} (hb : HasSymPeriod n f b) :
    symPeriod f ≤ b :=
  Nat.sInf_le hb

theorem spec_eq_spec_add_symPeriod {n i : ℕ} (f : BooleanFunction n)
    (hi : i + symPeriod f ≤ n) :
    spec f i = spec f (i + symPeriod f) :=
  (hasSymPeriod_symPeriod f).2 i hi

theorem spec_eq_spec_mod_symPeriod {n w : ℕ} (f : BooleanFunction n) (hw : w ≤ n) :
    spec f w = spec f (w % symPeriod f) := by
  set b := symPeriod f
  have hiter : ∀ k : ℕ, w % b + k * b ≤ n → spec f (w % b + k * b) = spec f (w % b) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        intro hle
        have heq : w % b + (k + 1) * b = (w % b + k * b) + b := by ring
        rw [heq, ← spec_eq_spec_add_symPeriod f (heq ▸ hle)]
        exact ih (by omega)
  have hwd : w % b + w / b * b = w := by rw [add_comm, mul_comm, Nat.div_add_mod]
  simpa [hwd] using hiter (w / b) (hwd.symm ▸ hw)

/-- A symmetric Boolean function `f ∈ sB_n` is **`k`-bounded** if `spec f` is constant on the
integer interval `[k, n - k]` (`main.tex:252`). -/
@[expose]
def IsKBounded (n : ℕ) (f : BooleanFunction n) (k : ℕ) : Prop :=
  ∀ i j : ℕ, k ≤ i → i ≤ n - k → k ≤ j → j ≤ n - k → spec f i = spec f j

/-- The **boundedness parameter** `B(f)` of a symmetric Boolean function `f ∈ sB_n`: the smallest
`k : ℕ` such that `f` is `k`-bounded (`main.tex:252`). -/
noncomputable def boundedness {n : ℕ} (f : BooleanFunction n) : ℕ :=
  sInf {k : ℕ | IsKBounded n f k}

theorem isKBounded_boundedness {n : ℕ} (f : BooleanFunction n) :
    IsKBounded n f (boundedness f) :=
  Nat.sInf_mem (s := {k : ℕ | IsKBounded n f k}) ⟨n + 1, fun i _ h1 h2 _ _ ↦ by omega⟩

theorem boundedness_le {n k : ℕ} {f : BooleanFunction n} (hk : IsKBounded n f k) :
    boundedness f ≤ k :=
  Nat.sInf_le hk

theorem boundedness_le_dim {n : ℕ} (f : BooleanFunction n) : boundedness f ≤ n :=
  boundedness_le fun i j h1 h2 h3 h4 ↦ by
    have hi : i = j := by omega
    rw [hi]

/-- Integer ceiling `⌈n / 3⌉ = (n + 2) / 3`. -/
@[expose]
def ceilDiv3 (n : ℕ) : ℕ := (n + 2) / 3

@[simp]
theorem ceilDiv3_eq (n : ℕ) : ceilDiv3 n = (n + 2) / 3 := by rfl

/-- The middle third interval `[⌈n / 3⌉ + 1, ⌊2 n / 3⌋]` used in Lu's standard decomposition
(`main.tex:254`). -/
@[expose]
def middleInterval (n : ℕ) : Finset ℕ :=
  Icc (ceilDiv3 n + 1) (2 * n / 3)

@[simp]
theorem mem_middleInterval_iff {n i : ℕ} :
    i ∈ middleInterval n ↔ (n + 2) / 3 + 1 ≤ i ∧ i ≤ 2 * n / 3 := by
  simp [middleInterval]

/-- Boolean XOR of two Boolean functions `(f ⊕ g)(x) = xor (f x) (g x)`. -/
def boolXor {n : ℕ} (f g : BooleanFunction n) : BooleanFunction n :=
  fun x ↦ xor (f x) (g x)

@[simp]
theorem boolXor_apply {n : ℕ} (f g : BooleanFunction n) (x : BitString n) :
    boolXor f g x = xor (f x) (g x) := by rfl

theorem isSymmetric_boolXor {n : ℕ} {f g : BooleanFunction n}
    (hf : f.IsSymmetric) (hg : g.IsSymmetric) : (boolXor f g).IsSymmetric :=
  fun x y hxy ↦ by simp [hf x y hxy, hg x y hxy]

@[simp]
theorem spec_boolXor {n w : ℕ} (f g : BooleanFunction n) (hw : w ≤ n) :
    spec (boolXor f g) w = xor (spec f w) (spec g w) := by
  simp [spec, hw, boolXor]

/-- **Standard decomposition `(g, h)` of a symmetric Boolean function `f ∈ sB_n`**
(`main.tex:254–256`, following Lu 2001): `g ∈ sB_n` agrees with `f` on
`[⌈n / 3⌉ + 1, ⌊2 n / 3⌋]` and minimizes `per(g)` among all such symmetric Boolean functions, and
`h = f ⊕ g` (so `h ∈ sB_n` and `f = g ⊕ h`). -/
structure IsStandardDecomp {n : ℕ} (f g h : BooleanFunction n) : Prop where
  /-- `g` is symmetric. -/
  g_symm : g.IsSymmetric
  /-- `h` is symmetric. -/
  h_symm : h.IsSymmetric
  /-- `g` agrees with `f` on `[⌈n / 3⌉ + 1, ⌊2 n / 3⌋]`. -/
  agree_middle : ∀ i ∈ middleInterval n, spec g i = spec f i
  /-- `g` has minimal period among all symmetric functions agreeing with `f` on the middle third. -/
  min_period : ∀ f' : BooleanFunction n, f'.IsSymmetric →
    (∀ i ∈ middleInterval n, spec f' i = spec f i) → symPeriod g ≤ symPeriod f'
  /-- `h = f ⊕ g`. -/
  h_eq : h = boolXor f g

theorem IsStandardDecomp.f_eq_xor {n : ℕ} {f g h : BooleanFunction n}
    (hd : IsStandardDecomp f g h) : f = boolXor g h := by
  ext x
  rw [hd.h_eq]
  simp only [boolXor]
  cases f x <;> cases g x <;> rfl

theorem IsStandardDecomp.spec_h_middle_eq_false {n : ℕ} {f g h : BooleanFunction n}
    (hd : IsStandardDecomp f g h) {i : ℕ} (hi : i ∈ middleInterval n) :
    spec h i = false := by
  have hin : i ≤ n := by
    have := (mem_Icc.mp hi).2; omega
  rw [hd.h_eq, spec_boolXor f g hin, hd.agree_middle i hi]
  simp

/-- Every symmetric Boolean function `f ∈ sB_n` admits a standard decomposition `(g, h)`. -/
theorem exists_standardDecomp {n : ℕ} {f : BooleanFunction n} (hf : f.IsSymmetric) :
    ∃ g h : BooleanFunction n, IsStandardDecomp f g h := by
  let S : Set ℕ := {b : ℕ | ∃ f' : BooleanFunction n, f'.IsSymmetric ∧
    (∀ i ∈ middleInterval n, spec f' i = spec f i) ∧ symPeriod f' = b}
  have hSne : S.Nonempty := ⟨symPeriod f, f, hf, fun _ _ ↦ rfl, rfl⟩
  rcases Nat.sInf_mem hSne with ⟨g, hgs, hgm, hgp⟩
  refine ⟨g, boolXor f g, hgs, isSymmetric_boolXor hf hgs, hgm, ?_, rfl⟩
  intro f' hf's hf'm
  rw [hgp]
  exact Nat.sInf_le ⟨f', hf's, hf'm, rfl⟩

/-- **Observation (`obs:decomp`, `main.tex:258–261`, clarified sharp bound)**: for any `f ∈ sB_n`
and standard decomposition `(g, h)` of `f`, we have `per(g) ≤ ⌊n / 3⌋` (for `n ≥ 3`) and
`B(h) ≤ ⌈n / 3⌉ + 1` (for all `n : ℕ`). See `not_observation_decomp_literal` and
`README.md` (`## Formalization Notes`) for the off-by-one boundary point `i = ⌈n / 3⌉`. -/
theorem observation_decomp {n : ℕ} {f g h : BooleanFunction n}
    (hd : IsStandardDecomp f g h) :
    (3 ≤ n → symPeriod g ≤ n / 3) ∧ boundedness h ≤ ceilDiv3 n + 1 := by
  constructor
  · intro hn3
    set a := ceilDiv3 n + 1
    set b := 2 * n / 3
    set p := max 1 (n / 3)
    have hp_eq : p = n / 3 := max_eq_right (by omega)
    have hp_pos : 1 ≤ p := by omega
    -- Periodically extend `spec f` from `[a, a + p - 1]` with period `p = ⌊n / 3⌋`.
    let f' : BooleanFunction n := ofSpec n (fun w ↦ spec f (a + (w + p * n - a) % p))
    have hf'_per : HasSymPeriod n f' p := by
      refine ⟨hp_pos, fun i hi ↦ ?_⟩
      rw [spec_ofSpec _ (by omega), spec_ofSpec _ hi]
      have ha_le : a ≤ i + p * n := by
        have hpn : n ≤ p * n := Nat.le_mul_of_pos_left n hp_pos
        have han : a ≤ n := by simp only [a, ceilDiv3]; omega
        omega
      have hadd : i + p + p * n - a = (i + p * n - a) + p := by omega
      rw [hadd, Nat.add_mod_right]
    have hf'_mid : ∀ i ∈ middleInterval n, spec f' i = spec f i := by
      intro i hi
      rcases mem_Icc.mp hi with ⟨hlo, hhi⟩
      have hin : i ≤ n := by omega
      rw [spec_ofSpec _ hin]
      have hlen : i - a < p := by simp only [a, ceilDiv3, p] at *; omega
      have hsub : i + p * n - a = (i - a) + p * n := by
        have hpn : a ≤ i := hlo; omega
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlen, Nat.add_sub_of_le hlo]
    calc symPeriod g ≤ symPeriod f' := hd.min_period f' (isSymmetric_ofSpec n _) hf'_mid
      _ ≤ p := symPeriod_le hf'_per
      _ = n / 3 := hp_eq
  · refine boundedness_le fun i j hi1 hi2 hj1 hj2 ↦ ?_
    have hi_mid : i ∈ middleInterval n := by
      simp only [middleInterval, mem_Icc, ceilDiv3] at *; omega
    have hj_mid : j ∈ middleInterval n := by
      simp only [middleInterval, mem_Icc, ceilDiv3] at *; omega
    rw [hd.spec_h_middle_eq_false hi_mid, hd.spec_h_middle_eq_false hj_mid]

/-- The **Exact Threshold** symmetric Boolean function `EThr_n^t` (`main.tex:264`), accepting
precisely the inputs of Hamming weight `t`. -/
@[expose]
def ethr (n t : ℕ) : BooleanFunction n :=
  fun x ↦ decide (weight x = t)

theorem isSymmetric_ethr (n t : ℕ) : (ethr n t).IsSymmetric :=
  fun _ _ h ↦ by simp [ethr, h]

@[simp]
theorem spec_ethr {n t w : ℕ} (hw : w ≤ n) : spec (ethr n t) w = decide (w = t) := by
  simp [spec, hw, ethr, weight_canonicalWeightVec hw]

theorem ethr_canonicalWeightVec {n t w : ℕ} (hw : w ≤ n) :
    ethr n t (canonicalWeightVec n w) = decide (w = t) := by
  rw [← spec_of_le (ethr n t) hw, spec_ethr hw]

/-- **Counterexample to the literal `B(h) ≤ ⌈n / 3⌉` bound in `obs:decomp` (`main.tex:258–261`)**:
for every `n ≥ 5` (and for `n = 3`), the exact threshold function `f = EThr_n^{⌈n / 3⌉} ∈ sB_n`
vanishes on all of `[⌈n / 3⌉ + 1, ⌊2 n / 3⌋]`, so every standard decomposition `(g, h)` of `f`
satisfies `g = 0`, `h = f`, and `B(h) = ⌈n / 3⌉ + 1 > ⌈n / 3⌉`. -/
theorem not_observation_decomp_literal {n : ℕ} (hn : 5 ≤ n) :
    ∃ f : BooleanFunction n, f.IsSymmetric ∧
      (∃ g h : BooleanFunction n, IsStandardDecomp f g h) ∧
      ∀ g h : BooleanFunction n, IsStandardDecomp f g h →
        boundedness h = ceilDiv3 n + 1 ∧ ¬(boundedness h ≤ ceilDiv3 n) := by
  let t := ceilDiv3 n
  let f := ethr n t
  refine ⟨f, isSymmetric_ethr n t, exists_standardDecomp (isSymmetric_ethr n t), ?_⟩
  intro g h hd
  -- `0` agrees with `f` on `middleInterval n` and has period `1`, forcing `symPeriod g = 1` and `g
  -- = 0`.
  have hzero_mid : ∀ i ∈ middleInterval n, spec (fun _ : BitString n ↦ false) i = spec f i := by
    intro i hi
    rcases mem_middleInterval_iff.mp hi with ⟨hlo, hhi⟩
    have hin : i ≤ n := by omega
    have hsf : spec f i = false := by
      rw [show f = ethr n t from rfl, spec_ethr hin, decide_eq_false_iff_not]
      change i ≠ (n + 2) / 3; omega
    rw [hsf]; simp [spec, hin]
  have hper1 : symPeriod g = 1 := by
    apply le_antisymm _ (symPeriod_pos g)
    calc symPeriod g ≤ symPeriod (fun _ : BitString n ↦ false) :=
          hd.min_period _ (fun _ _ _ ↦ rfl) hzero_mid
      _ ≤ 1 := symPeriod_le ⟨le_rfl, fun i hi ↦ by
          have hi0 : i ≤ n := by omega
          simp [spec, hi0, hi]⟩
  have hmid_mem : t + 1 ∈ middleInterval n := by
    simp only [middleInterval, mem_Icc, t, ceilDiv3]; omega
  have hg_const : ∀ w ≤ n, spec g w = false := by
    intro w hw
    have h1 := spec_eq_spec_mod_symPeriod g hw
    have h2 := spec_eq_spec_mod_symPeriod g (w := t + 1) (by simp only [t, ceilDiv3]; omega)
    rw [hper1] at h1 h2
    simp only [Nat.mod_one] at h1 h2
    rw [h1, ← h2, hd.agree_middle (t + 1) hmid_mem, ← hzero_mid (t + 1) hmid_mem]
    have ht1 : t + 1 ≤ n := by simp only [t, ceilDiv3]; omega
    simp [spec, ht1]
  have hnot_t : ¬IsKBounded n h t := by
    intro hkb
    have ht_le : t ≤ n - t := by simp only [t, ceilDiv3]; omega
    have ht1_le : t + 1 ≤ n - t := by simp only [t, ceilDiv3]; omega
    have heq := hkb t (t + 1) le_rfl ht_le (by omega) ht1_le
    have hht : spec h t = true := by
      have htn : t ≤ n := by omega
      rw [hd.h_eq, spec_boolXor f g htn, hg_const t htn]
      simp [f, spec_ethr htn]
    have hht1 : spec h (t + 1) = false := hd.spec_h_middle_eq_false hmid_mem
    exact Bool.false_ne_true (hht1.symm.trans heq.symm |>.trans hht)
  have hnot_le : ¬(boundedness h ≤ t) := by
    intro hle
    apply hnot_t
    intro i j hi1 hi2 hj1 hj2
    exact isKBounded_boundedness h i j (hle.trans hi1) (hi2.trans (by omega))
      (hle.trans hj1) (hj2.trans (by omega))
  have hub := (observation_decomp hd).2
  exact ⟨by simp only [t] at *; omega, hnot_le⟩

/-- **Majority** `Maj_n` (`main.tex:264`), accepting inputs of Hamming weight strictly greater than
`n / 2` (direct recall of `Cslib.strictMajority n`). -/
abbrev maj (n : ℕ) : BooleanFunction n := Cslib.strictMajority n

/-- **Threshold** `Thr_n^t` (`main.tex:264`), accepting inputs of Hamming weight at least `t`
(direct recall of `Cslib.threshold n t`). -/
abbrev thr (n t : ℕ) : BooleanFunction n := Cslib.threshold n t

/-- **Modular function** `MOD_n^{b, i}` (`main.tex:264`), accepting inputs `a` with
`weight a ≡ i (mod b)` (direct recall of `PaperLib.BooleanCube.modResFun n b i`). -/
abbrev modFun (n b i : ℕ) : BooleanFunction n := PaperLib.BooleanCube.modResFun n b i

/-- **Zero-residue modular function** `MOD_n^b = MOD_n^{b, 0}` (`main.tex:264`). -/
abbrev modZero (n b : ℕ) : BooleanFunction n := modFun n b 0

theorem isSymmetric_modFun (n b i : ℕ) : (modFun n b i).IsSymmetric := fun x y h ↦ by
  apply Bool.eq_iff_iff.mpr
  simp [modFun, h]

theorem bitVal_thr (R : Type*) [CommRing R] {n t : ℕ} (x : BitString n) :
    bitVal R (thr n t x) = if t ≤ weight x then 1 else 0 := by
  change bitVal R (decide (t ≤ weight x)) = _
  split_ifs with h <;> simp [h, bitVal]

theorem modZero_eq_true_iff {n b : ℕ} (x : BitString n) :
    modZero n b x = true ↔ weight x % b = 0 :=
  modResFun_eq_true_iff

theorem spec_modZero {n b w : ℕ} (hw : w ≤ n) :
    spec (modZero n b) w = decide (w % b = 0) := by
  rw [spec_of_le _ hw, Bool.eq_iff_iff, modZero_eq_true_iff, weight_canonicalWeightVec hw,
    decide_eq_true_iff]

/-! ### Section 2.2: Probabilistic polynomials and `Fact 2.4` (`fac:pdeg`) -/

/-- **Probabilistic degree** `pdeg_ε^F(f)` (`main.tex:273–283`, direct recall of
`PaperLib.BooleanCube.probDegree F ε f`). -/
noncomputable abbrev pdeg (F : Type*) [CommRing F] {n : ℕ} (ε : ℝ) (f : BooleanFunction n) : ℕ :=
  PaperLib.BooleanCube.probDegree F ε f

/-- **Fact (`fac:pdeg` item 1, `main.tex:289`, error reduction)**: for any field `F`, any
`0 < δ < ε ≤ 1 / 3`, and any Boolean function `f`, composing `ℓ = 2 k + 1 ≤ 63 log(1/δ)/log(1/ε)`
independent copies of an `ε`-error probabilistic polynomial `P` for `f` with the exact multilinear
polynomial for `Maj_ℓ` produces a `δ`-error probabilistic polynomial for `f`; in particular,
`pdeg_δ^F(f) ≤ 63 · (log(1/δ) / log(1/ε)) · pdeg_ε^F(f)`. -/
theorem fact_pdeg_error_reduction (F : Type*) [Field F] {n : ℕ} {δ ε : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε ≤ 1 / 3) (f : BooleanFunction n) :
    (∀ P : ProbPoly F n, P.Approximates ε f →
      ∃ k : ℕ, ((2 * k + 1 : ℕ) : ℝ) ≤ 63 * (Real.log (1 / δ) / Real.log (1 / ε)) ∧
        (P.majorityAmplify k).degree ≤ (2 * k + 1) * P.degree ∧
        (P.majorityAmplify k).Approximates δ f) ∧
    (pdeg F δ f : ℝ) ≤ 63 * (Real.log (1 / δ) / Real.log (1 / ε)) * (pdeg F ε f : ℝ) :=
  ⟨fun _ hP ↦ exists_majority_error_reduction hδ hδε hε hP,
   probDegree_error_reduction F hδ hδε hε f⟩

/-- **Fact (`fac:pdeg` item 2, `main.tex:290`, composition)**: for any field `F`, Boolean functions
`f : BooleanFunction k` and `g₁, …, g_k : BooleanFunction m`, and any `ε, δ > 0`,
`pdeg_{ε + k δ}^F(f(g₁, …, g_k)) ≤ pdeg_ε^F(f) · max_i pdeg_δ^F(g_i)`. -/
theorem fact_pdeg_comp (F : Type*) [Field F] {k m : ℕ}
    (f : BooleanFunction k) (g : Fin k → BooleanFunction m)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    pdeg F (ε + k * δ) (fun x ↦ f (fun i ↦ g i x)) ≤
      pdeg F ε f * univ.sup (fun i : Fin k ↦ pdeg F δ (g i)) :=
  probDegree_comp_le F f g hε.le hδ.le

/-- **Fact (`fac:pdeg` item 3, `main.tex:291`, mutually exclusive sum)**: for any field `F`,
mutually exclusive Boolean functions `g₁, …, g_k : BooleanFunction m` whose sum is `f`, and any
`δ > 0`, `pdeg_{k δ}^F(f) ≤ max_i pdeg_δ^F(g_i)`. -/
theorem fact_pdeg_sum (F : Type*) [Field F] {k m : ℕ}
    (f : BooleanFunction m) (g : Fin k → BooleanFunction m)
    (hdisj : ∀ x : BitString m, ∀ i j : Fin k, i ≠ j → ¬(g i x = true ∧ g j x = true))
    (hsum : ∀ x : BitString m, f x = true ↔ ∃ i : Fin k, g i x = true)
    {δ : ℝ} (hδ : 0 < δ) :
    pdeg F (k * δ) f ≤ univ.sup (fun i : Fin k ↦ pdeg F δ (g i)) :=
  probDegree_sum_disjoint_le F f g hdisj hsum hδ.le

/-! ### Section 2.3 and Appendix B: The commuting-words string lemma and distinct windows -/

/-- The `k`-fold concatenation `z^k` of a word `z : List α`. -/
def wordPow {α : Type*} (z : List α) : ℕ → List α
  | 0 => []
  | k + 1 => z ++ wordPow z k

@[simp]
theorem wordPow_zero {α : Type*} (z : List α) : wordPow z 0 = [] := by
  simp [wordPow]

@[simp]
theorem wordPow_one {α : Type*} (z : List α) : wordPow z 1 = z := by
  simp [wordPow]

theorem wordPow_add {α : Type*} (z : List α) (a b : ℕ) :
    wordPow z (a + b) = wordPow z a ++ wordPow z b := by
  induction a with
  | zero => simp [wordPow]
  | succ a ih => simp [wordPow, Nat.succ_add, ih, List.append_assoc]

@[simp]
theorem length_wordPow {α : Type*} (z : List α) (k : ℕ) :
    (wordPow z k).length = k * z.length := by
  induction k with
  | zero => simp [wordPow]
  | succ k ih => simp [wordPow, ih, Nat.succ_mul, Nat.add_comm]

theorem getElem_wordPow {α : Type*} (z : List α) (hz : 0 < z.length) (k idx : ℕ)
    (hidx : idx < (wordPow z k).length) :
    (wordPow z k)[idx] = z[idx % z.length]'(Nat.mod_lt idx hz) := by
  induction k generalizing idx with
  | zero => simp at hidx
  | succ k ih =>
      simp only [wordPow] at hidx ⊢
      by_cases hlt : idx < z.length
      · rw [List.getElem_append_left hlt]
        simp [Nat.mod_eq_of_lt hlt]
      · push Not at hlt
        rw [List.getElem_append_right hlt]
        have hidx' : idx - z.length < (wordPow z k).length := by
          simp only [List.length_append] at hidx; omega
        rw [ih (idx - z.length) hidx']
        have hmod : (idx - z.length) % z.length = idx % z.length := by
          conv_rhs => rw [show idx = (idx - z.length) + z.length by omega, Nat.add_mod_right]
        simp [hmod]

-- Strong induction from Appendix B (`main.tex:1373–1379`): commuting nonempty words share a common
-- nonempty root.
private lemma common_root_of_commute {α : Type*} :
    ∀ n : ℕ, ∀ u v : List α, u ≠ [] → v ≠ [] → u.length + v.length = n → u ++ v = v ++ u →
      ∃ z : List α, z ≠ [] ∧ (∃ a ≥ 1, u = wordPow z a) ∧ (∃ b ≥ 1, v = wordPow z b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v hu hv hlen hcomm
    have hlu : 0 < u.length := List.length_pos_iff.mpr hu
    have hlv : 0 < v.length := List.length_pos_iff.mpr hv
    rcases lt_trichotomy u.length v.length with hlt | heq | hgt
    · -- `|u| < |v|`: write `v = u ++ v'` with `v' ≠ []` and deduce `u ++ v' = v' ++ u`.
      have htake : v.take u.length = u := by
        have h1 := congrArg (List.take u.length) hcomm
        rw [List.take_append_of_le_length le_rfl, List.take_length,
          List.take_append_of_le_length hlt.le] at h1
        exact h1.symm
      let v' : List α := v.drop u.length
      have hv_eq : v = u ++ v' := by
        conv_lhs => rw [← List.take_append_drop u.length v, htake]
      have hv'_len : v'.length = v.length - u.length := by simp [v']
      have hv'_ne : v' ≠ [] := List.length_pos_iff.mp (by omega)
      have hcomm' : u ++ v' = v' ++ u := by
        rw [hv_eq, List.append_assoc] at hcomm
        exact List.append_cancel_left hcomm
      obtain ⟨z, hz, ⟨a, ha1, hua⟩, ⟨b, hb1, hv'b⟩⟩ :=
        ih (u.length + v'.length) (by omega) u v' hu hv'_ne rfl hcomm'
      exact ⟨z, hz, ⟨a, ha1, hua⟩, ⟨a + b, by omega, by rw [hv_eq, hua, hv'b, ← wordPow_add]⟩⟩
    · -- `|u| = |v|`: `u = v`, so `z = u`, `a = b = 1`.
      have huv : u = v := by
        have h1 := congrArg (List.take u.length) hcomm
        rwa [List.take_append_of_le_length le_rfl, List.take_length,
          List.take_append_of_le_length heq.le, List.take_of_length_le heq.ge] at h1
      subst huv
      exact ⟨u, hu, ⟨1, le_rfl, (wordPow_one u).symm⟩, ⟨1, le_rfl, (wordPow_one u).symm⟩⟩
    · -- `|v| < |u|`: write `u = v ++ u'` with `u' ≠ []` and deduce `v ++ u' = u' ++ v`.
      have htake : u.take v.length = v := by
        have h1 := congrArg (List.take v.length) hcomm.symm
        rw [List.take_append_of_le_length le_rfl, List.take_length,
          List.take_append_of_le_length hgt.le] at h1
        exact h1.symm
      let u' : List α := u.drop v.length
      have hu_eq : u = v ++ u' := by
        conv_lhs => rw [← List.take_append_drop v.length u, htake]
      have hu'_len : u'.length = u.length - v.length := by simp [u']
      have hu'_ne : u' ≠ [] := List.length_pos_iff.mp (by omega)
      have hcomm' : v ++ u' = u' ++ v := by
        have hs := hcomm.symm
        rw [hu_eq, List.append_assoc] at hs
        exact List.append_cancel_left hs
      obtain ⟨z, hz, ⟨b, hb1, hvb⟩, ⟨a, ha1, hu'a⟩⟩ :=
        ih (v.length + u'.length) (by omega) v u' hv hu'_ne rfl hcomm'
      exact ⟨z, hz, ⟨b + a, by omega, by rw [hu_eq, hvb, hu'a, ← wordPow_add]⟩, ⟨b, hb1, hvb⟩⟩

/-- **Lemma (`lem:string`, `main.tex:332–336` and Appendix B `main.tex:1373–1379`)**: for any
nonempty words `w, u, v ∈ α⁺` (in particular `α = Bool`, i.e. `{0, 1}⁺`) such that `w = u ++ v` and
`w = v ++ u`, there exist a nonempty word `z ∈ α⁺` and `k ≥ 2` with `w = z^k`. -/
theorem lemma_string {α : Type*} {w u v : List α} (hu : u ≠ []) (hv : v ≠ [])
    (hwu : w = u ++ v) (hwv : w = v ++ u) :
    ∃ z : List α, z ≠ [] ∧ ∃ k ≥ 2, w = wordPow z k := by
  obtain ⟨z, hz, ⟨a, ha1, hua⟩, ⟨b, hb1, hvb⟩⟩ :=
    common_root_of_commute (u.length + v.length) u v hu hv rfl (hwu.symm.trans hwv)
  exact ⟨z, hz, a + b, by omega, by rw [hwu, hua, hvb, ← wordPow_add]⟩

/-- The contiguous substring `(spec g i, spec g (i + 1), …, spec g (i + len - 1))` of length `len`
starting at index `i` (`main.tex:326`). -/
def specWindow {n : ℕ} (g : BooleanFunction n) (i len : ℕ) : List Bool :=
  (List.range len).map (fun t ↦ spec g (i + t))

@[simp]
theorem length_specWindow {n : ℕ} (g : BooleanFunction n) (i len : ℕ) :
    (specWindow g i len).length = len := by
  simp [specWindow]

@[simp]
theorem getElem_specWindow {n : ℕ} (g : BooleanFunction n) (i len j : ℕ)
    (hj : j < (specWindow g i len).length) :
    (specWindow g i len)[j] = spec g (i + j) := by
  simp [specWindow]

theorem specWindow_add {n : ℕ} (g : BooleanFunction n) (i a b : ℕ) :
    specWindow g i (a + b) = specWindow g i a ++ specWindow g (i + a) b := by
  simp only [specWindow, List.range_add, List.map_append, List.map_map]
  congr 2; ext t; simp [Nat.add_assoc]

/-- **Corollary (`cor:string`, `main.tex:339–346`)**: for any `g ∈ sB_n` with `per(g) = b > 1`, and
all `i, j ∈ [0, n - b + 1]` with `i ≢ j (mod b)`, the length-`b` spectrum substrings
`Spec g|_{[i, i + b - 1]}` and `Spec g|_{[j, j + b - 1]}` are distinct. -/
theorem corollary_string {n b : ℕ} {g : BooleanFunction n}
    (hper : symPeriod g = b) (hb : 1 < b)
    {i j : ℕ} (hi : i + b ≤ n + 1) (hj : j + b ≤ n + 1) (hmod : i % b ≠ j % b) :
    specWindow g i b ≠ specWindow g j b := by
  intro heq
  -- Shift `i, j` down to their residues `i' = i % b, j' = j % b ∈ [0, b - 1]`.
  have hshift : ∀ r : ℕ, r + b ≤ n + 1 → specWindow g r b = specWindow g (r % b) b := by
    intro r hr
    refine List.ext_getElem (by simp) fun t ht1 _ ↦ ?_
    simp only [length_specWindow] at ht1
    simp only [specWindow, List.getElem_map, List.getElem_range]
    have h1 := spec_eq_spec_mod_symPeriod g (w := r + t) (by omega)
    have h2 := spec_eq_spec_mod_symPeriod g (w := r % b + t)
      (by have := Nat.mod_le r b; omega)
    rw [hper] at h1 h2
    rw [h1, h2, Nat.mod_add_mod]
  have heq' : specWindow g (i % b) b = specWindow g (j % b) b := by
    rw [← hshift i hi, ← hshift j hj, heq]
  have hib : i % b < b := Nat.mod_lt i (by omega)
  have hjb : j % b < b := Nat.mod_lt j (by omega)
  have hin' : i % b + b ≤ n + 1 := by have := Nat.mod_le i b; omega
  have hjn' : j % b + b ≤ n + 1 := by have := Nat.mod_le j b; omega
  -- Assume without loss of generality that `a < c < a + b` with `c + b ≤ n + 1`.
  obtain ⟨a, c, hac, hcb, hcn, hwin⟩ :
      ∃ a c : ℕ, a < c ∧ c < b ∧ c + b ≤ n + 1 ∧ specWindow g a b = specWindow g c b := by
    rcases lt_or_gt_of_ne hmod with hlt | hgt
    · exact ⟨i % b, j % b, hlt, hjb, hjn', heq'⟩
    · exact ⟨j % b, i % b, hgt, hib, hin', heq'.symm⟩
  let u := specWindow g a (c - a)
  let v := specWindow g c (a + b - c)
  let w' := specWindow g (a + b) (c - a)
  have hu_ne : u ≠ [] := List.length_pos_iff.mp (by simp [u]; omega)
  have hv_ne : v ≠ [] := List.length_pos_iff.mp (by simp [v]; omega)
  have huw' : u = w' := by
    refine List.ext_getElem (by simp [u, w']) fun t ht1 _ ↦ ?_
    simp only [u, length_specWindow] at ht1
    simp only [u, w', specWindow, List.getElem_map, List.getElem_range]
    have hle : (a + t) + symPeriod g ≤ n := by rw [hper]; omega
    simpa [hper, Nat.add_right_comm, Nat.add_assoc] using spec_eq_spec_add_symPeriod g hle
  have h1 : specWindow g a b = u ++ v := by
    have hb_eq : b = (c - a) + (a + b - c) := by omega
    conv_lhs => rw [hb_eq, specWindow_add, show a + (c - a) = c by omega]
  have h2 : specWindow g c b = v ++ w' := by
    have hb_eq : b = (a + b - c) + (c - a) := by omega
    conv_lhs => rw [hb_eq, specWindow_add, show c + (a + b - c) = a + b by omega]
  have hcomm : u ++ v = v ++ u := by
    rw [← h1, hwin, h2, huw']
  obtain ⟨z, hz, k, hk2, hzk⟩ := lemma_string hu_ne hv_ne rfl hcomm
  set d : ℕ := z.length
  have hd_pos : 1 ≤ d := List.length_pos_iff.mpr hz
  have hkd : b = k * d := by
    have := congrArg List.length (h1.trans hzk)
    simpa [length_specWindow, length_wordPow] using this
  have hd_lt : d < b := by nlinarith
  -- Show `d` is a period of `g`, contradicting `symPeriod g = b`.
  have hwin_get : ∀ t < b, spec g (a + t) = z[t % d]'(Nat.mod_lt t hd_pos) := by
    intro t htb
    have hlen_zk : t < (wordPow z k).length := by rw [length_wordPow, ← hkd]; exact htb
    have hge := congrArg (fun L : List Bool ↦ L[t]?) (h1.trans hzk)
    rw [List.getElem?_eq_getElem (by simpa using htb),
      List.getElem?_eq_getElem hlen_zk, Option.some.injEq, getElem_wordPow z hd_pos k t hlen_zk]
      at hge
    simpa [specWindow] using hge
  have hspec_z : ∀ x ≤ n, spec g x = z[((x + b - a) % b) % d]'(Nat.mod_lt _ hd_pos) := by
    intro x hxn
    set t : ℕ := (x + b - a) % b
    have htb : t < b := Nat.mod_lt _ (by omega)
    have hat_le : a + t ≤ n := by omega
    have hmod_eq : x % b = (a + t) % b := by
      have : a + (x + b - a) = x + b := by omega
      have h1 : (a + t) % b = (a + (x + b - a)) % b := by
        rw [Nat.add_mod a t, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, this, Nat.add_mod_right]
    have hx1 := spec_eq_spec_mod_symPeriod g hxn
    have hx2 := spec_eq_spec_mod_symPeriod g hat_le
    rw [hper] at hx1 hx2
    rw [hx1, hmod_eq, ← hx2, hwin_get t htb]
  have hd_per : HasSymPeriod n g d := by
    refine ⟨hd_pos, fun x hxd ↦ ?_⟩
    rw [hspec_z x (by omega), hspec_z (x + d) hxd]
    have hd_dvd : d ∣ b := ⟨k, by rw [hkd, mul_comm]⟩
    have hmod_d : ((x + d + b - a) % b) % d = ((x + b - a) % b) % d := by
      rw [Nat.mod_mod_of_dvd _ hd_dvd, Nat.mod_mod_of_dvd _ hd_dvd,
        show x + d + b - a = (x + b - a) + d by omega, Nat.add_mod_right]
    simp [hmod_d]
  have := symPeriod_le hd_per
  omega

/-! ### Section 2.4: Lucas's theorem and its layer-separation corollary -/

/-- **Theorem (`thm:lucas`, `main.tex:350–357`, Lucas's theorem)**: for any non-negative integers
`A, B`, prime `p`, and digit bound `m` with `A < p^m` and `B < p^m`,
`A.choose B ≡ ∏_{i = 0}^{m - 1} (A / p^i % p).choose (B / p^i % p) (mod p)`. -/
theorem theorem_lucas (A B : ℕ) {p : ℕ} (hp : p.Prime) {m : ℕ}
    (hA : A < p ^ m) (hB : B < p ^ m) :
    A.choose B ≡ ∏ i ∈ range m, (A / p ^ i % p).choose (B / p ^ i % p) [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have hz := Choose.choose_modEq_prod_range_choose (p := p) hA hB
  rw [← Nat.cast_prod, Int.natCast_modEq_iff] at hz
  exact hz

/-- **Corollary (`cor:lucas`, `main.tex:361–378`)**: for any prime `p`, positive integer `n`,
non-negative integer `i`, and positive integer `q` with `i + q ≤ n`, writing `p^ℓ`
(`ℓ = padicValNat p q`) for the largest power of `p` dividing `q`, there exists a symmetric
multilinear polynomial `Q ∈ F_p[x₁, …, xₙ]` of exact degree `p^ℓ` vanishing on all points of
`{0, 1}^n_i` and at no point of `{0, 1}^n_{i + q}`. -/
theorem corollary_lucas {p : ℕ} (hp : p.Prime) {n i q : ℕ}
    (hq : 0 < q) (hiq : i + q ≤ n) :
    ∃ Q : MvPolynomial (Fin n) (ZMod p),
      Q ∈ restrictDegree (Fin n) (ZMod p) 1 ∧
      (∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ Q = Q) ∧
      Q.totalDegree = p ^ padicValNat p q ∧
      (∀ a ∈ weightLayer n i, evalBitString Q a = 0) ∧
      (∀ b ∈ weightLayer n (i + q), evalBitString Q b ≠ 0) :=
  PaperLib.BooleanCube.exists_lucas_layer_separator hp hq hiq

end Papers.arxiv_2202_04982
