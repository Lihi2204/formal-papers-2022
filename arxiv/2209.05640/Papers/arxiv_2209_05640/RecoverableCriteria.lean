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

/-!
# Recoverability Criteria for GEBR Codes

Formalizes the $(n, k)$ recoverability criteria and canonical `TauCeti.LinearArrayCode` bridge of
Section III (`\label{sec:mds}`, lines 407–420) of Hanxu Hou and Mario Blaum, *"On MDS Condition
and Erased Lines Recovery of Generalized Expanded-Blaum-Roth Codes and Generalized Blaum-Roth
Codes"* (`arXiv:2209.05640v1`).

All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2209_05640`.

## Main Definitions and Results

- `HasUniqueMdsEquationSolution`, `IsNKRecoverableGEBR`: The MDS polynomial equation condition
  in Eq. (3), the $(n, k)$ column recoverability property for
  $\textsf{GEBR}(p, \tau, k, r, q, g(x))$ codes, and their equivalence
  `isNKRecoverableGEBR_iff_hasUniqueMdsEquationSolution` (lines 409–419).
- `isNKRecoverableGEBR_iff_gebrArrayCode_erase`, `gebrArrayCode_bijective_of_isNKRecoverableGEBR`:
  Bridges between `IsNKRecoverableGEBR` and the canonical `TauCeti.LinearArrayCode`
  `gebrArrayCode F p τ k r g`, establishing exact dimension $k((p - 1)\tau - \deg(g))$ and
  bijectivity of restriction to every $k$-subset of columns.
-/

public section

namespace Papers.arxiv_2209_05640

open Polynomial BigOperators Matrix

variable {F : Type*}

/-! ## Characteristic-2 Polynomial Divisibility and Cyclic Reduction Helpers -/

/-- In characteristic $2$, every odd natural number casts to $1$. -/
theorem odd_natCast_eq_one [NonAssocRing F] [CharP F 2] {p : ℕ} (hp : Odd p) :
    (p : F) = 1 := by
  rcases hp with ⟨k, rfl⟩
  rw [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero F 2, zero_mul, zero_add, Nat.cast_one]

/-- For $m > 0$, $1 + x^m$ is monic. -/
theorem monic_one_add_X_pow [CommRing F] {m : ℕ} (hm : 0 < m) :
    (1 + (X : F[X]) ^ m).Monic := by
  rw [add_comm]
  simpa using monic_X_pow_add_C (1 : F) (ne_of_gt hm)

/-- Over a nontrivial commutative ring, $\mathrm{natDegree}(1 + x^m) = m$. -/
private theorem natDegree_one_add_X_pow [CommRing F] [Nontrivial F] (m : ℕ) :
    (1 + (X : F[X]) ^ m).natDegree = m := by
  rw [add_comm]
  simp

/-- Over a nontrivial commutative ring, $\deg(1 + x^m) = m$ for $m > 0$. -/
private theorem degree_one_add_X_pow [CommRing F] [Nontrivial F] {m : ℕ} (hm : 0 < m) :
    (1 + (X : F[X]) ^ m).degree = (m : WithBot ℕ) := by
  rw [degree_eq_natDegree (monic_one_add_X_pow hm).ne_zero, natDegree_one_add_X_pow m]

/-- For $m > 0$ and $d > 0$, $\Phi_{m, d}(x) = \sum_{\ell=0}^{m-1} x^{\ell d}$ is monic. -/
theorem monic_geomSumPoly [CommRing F] {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
    (geomSumPoly F m d).Monic := by
  rcases subsingleton_or_nontrivial F with _ | _
  · exact Subsingleton.elim _ _
  · rw [geomSumPoly_def]
    have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm
    rw [← hm_sub, Finset.sum_range_succ, add_comm]
    refine Monic.add_of_left (monic_X_pow ((m - 1) * d)) ?_
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe ((m - 1) * d))).mpr ?_
    intro a ha
    rw [Finset.mem_range] at ha
    rw [degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.mul_lt_mul_of_pos_right ha hd)

/-- Over a nontrivial commutative ring, $\deg(\Phi_{m, d}) = (m - 1) d$ for $m > 0$, $d > 0$. -/
theorem degree_geomSumPoly [CommRing F] [Nontrivial F] {m d : ℕ}
    (hm : 0 < m) (hd : 0 < d) :
    (geomSumPoly F m d).degree = (((m - 1) * d : ℕ) : WithBot ℕ) := by
  rw [geomSumPoly_def]
  have hne : m - 1 + 1 = m := Nat.sub_add_cancel hm
  conv_lhs => rw [← hne, Finset.sum_range_succ, add_comm]
  rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe ((m - 1) * d))).mpr ?_
  intro a ha
  rw [Finset.mem_range] at ha
  rw [degree_X_pow]
  exact WithBot.coe_lt_coe.mpr (Nat.mul_lt_mul_of_pos_right ha hd)

/-- Over a nontrivial commutative ring, $\mathrm{natDegree}(\Phi_{m, d}) = (m - 1) d$ for
$m > 0$, $d > 0$. -/
theorem natDegree_geomSumPoly [CommRing F] [Nontrivial F] {m d : ℕ}
    (hm : 0 < m) (hd : 0 < d) :
    (geomSumPoly F m d).natDegree = (m - 1) * d := by
  have hdeg := degree_geomSumPoly (F := F) hm hd
  rw [degree_eq_natDegree (monic_geomSumPoly hm hd).ne_zero] at hdeg
  exact WithBot.coe_inj.mp hdeg

/-- Right cancellation for multiplication by a monic polynomial. -/
theorem eq_of_monic_mul_eq_right [CommRing F] {f a b : F[X]}
    (hf : f.Monic) (h : a * f = b * f) : a = b := by
  have hsub : (a - b) * f = 0 := by rw [sub_mul, h, sub_self]
  have hcoeff : ((a - b) * f).coeff ((a - b).natDegree + f.natDegree) = 0 := by
    rw [hsub, coeff_zero]
  rw [coeff_mul_degree_add_degree, hf.leadingCoeff, mul_one, leadingCoeff_eq_zero] at hcoeff
  exact sub_eq_zero.mp hcoeff

/-- Left cancellation for multiplication by a monic polynomial. -/
theorem eq_of_monic_mul_eq_left [CommRing F] {f a b : F[X]}
    (hf : f.Monic) (h : f * a = f * b) : a = b :=
  eq_of_monic_mul_eq_right hf (by rw [mul_comm a f, h, mul_comm b f])

theorem MemColumnPolyCode.degree_lt [CommRing F] {p τ : ℕ} {g s : F[X]}
    (hs : MemColumnPolyCode p τ g s) :
    s.degree < ((p * τ : ℕ) : WithBot ℕ) :=
  (memColumnPolyCode_iff.mp hs).1

theorem MemColumnPolyCode.dvd [CommRing F] {p τ : ℕ} {g s : F[X]}
    (hs : MemColumnPolyCode p τ g s) :
    (1 + X ^ τ) * g ∣ s :=
  (memColumnPolyCode_iff.mp hs).2

theorem IsGEBRCodeword.mem_col [CommRing F] {p τ k r : ℕ} {g : F[X]}
    {c : Fin (k + r) → F[X]} (hc : IsGEBRCodeword p τ k r g c) (j : Fin (k + r)) :
    MemColumnPolyCode p τ g (c j) :=
  (isGEBRCodeword_iff.mp hc).1 j

theorem IsGEBRCodeword.synd_dvd [CommRing F] {p τ k r : ℕ} {g : F[X]}
    {c : Fin (k + r) → F[X]} (hc : IsGEBRCodeword p τ k r g c) (u : Fin r) :
    1 + X ^ (p * τ) ∣ ∑ j : Fin (k + r), (X : F[X]) ^ ((u : ℕ) * (j : ℕ)) * c j :=
  (isGEBRCodeword_iff.mp hc).2 u

/-- The canonical cyclic representative of $f(x) \in F[x]$ modulo $1 + x^m$ of degree strictly
less than $m$. -/
noncomputable def cyclicRepr [Semiring F] (m : ℕ) [NeZero m] (f : F[X]) : F[X] :=
  ∑ ℓ : ZMod m, C (cyclicCoeff m f ℓ) * X ^ ℓ.val

theorem cyclicRepr_def [Semiring F] (m : ℕ) [NeZero m] (f : F[X]) :
    cyclicRepr m f = ∑ ℓ : ZMod m, C (cyclicCoeff m f ℓ) * X ^ ℓ.val := by
  rfl

/-- In characteristic $2$, $1 + x^m \mid f(x) + \mathrm{cyclicRepr}_m(f)$. -/
theorem one_add_X_pow_dvd_add_cyclicRepr' [CommRing F] [CharP F 2]
    (m : ℕ) [NeZero m] (f : F[X]) :
    1 + X ^ m ∣ f + cyclicRepr m f :=
  one_add_X_pow_dvd_add_cyclicRepr m f

/-- The canonical cyclic representative $\mathrm{cyclicRepr}_m(f)$ has degree $< m$. -/
theorem degree_cyclicRepr_lt [Semiring F] (m : ℕ) [NeZero m] (f : F[X]) :
    (cyclicRepr m f).degree < ((m : ℕ) : WithBot ℕ) := by
  rw [cyclicRepr_def]
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr ?_
  intro ℓ _
  refine lt_of_le_of_lt (degree_C_mul_X_pow_le ℓ.val (cyclicCoeff m f ℓ)) ?_
  exact WithBot.coe_lt_coe.mpr ℓ.val_lt

/-- In characteristic $2$, any polynomial of degree $< m$ divisible by $1 + x^m$ is zero. -/
theorem eq_zero_of_degree_lt_of_one_add_X_pow_dvd [CommRing F] [CharP F 2]
    {m : ℕ} [NeZero m] {s : F[X]}
    (hdeg : s.degree < ((m : ℕ) : WithBot ℕ)) (hdvd : 1 + X ^ m ∣ s) :
    s = 0 := by
  ext d
  rw [coeff_zero]
  by_cases hd : d < m
  · have hcyc := cyclicCoeff_eq_zero_of_one_add_X_pow_dvd hdvd (d : ZMod m)
    rw [cyclicCoeff_of_degree_lt hdeg, ZMod.val_natCast_of_lt hd] at hcyc
    exact hcyc
  · exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr (not_lt.mp hd)))

/-- In characteristic $2$, if $g(x) \mid \Phi_{p,\tau}(x)$, then
$(1 + x^\tau) g(x) \mid 1 + x^{p\tau}$. -/
theorem one_add_X_pow_mul_dvd_one_add_X_pow [CommRing F] [CharP F 2]
    {p τ : ℕ} {g : F[X]} (hg : g ∣ geomSumPoly F p τ) :
    (1 + X ^ τ) * g ∣ 1 + X ^ (p * τ) := by
  rcases hg with ⟨h, hgh⟩
  refine ⟨h, ?_⟩
  rw [← one_add_X_pow_mul_geomSumPoly p τ, hgh, mul_assoc]

/-- If $g(x) \mid \Phi_{p,\tau}(x)$ and $(1 + x^\tau) g(x) \mid f(x)$, then
$\mathrm{cyclicRepr}_{p\tau}(f)$ lies in $\mathcal{C}_{p\tau}(g(x), \tau, q, d)$. -/
theorem memColumnPolyCode_cyclicRepr [CommRing F] [CharP F 2]
    {p τ : ℕ} [NeZero (p * τ)] {g f : F[X]}
    (hg : g ∣ geomSumPoly F p τ) (hf : (1 + X ^ τ) * g ∣ f) :
    MemColumnPolyCode p τ g (cyclicRepr (p * τ) f) := by
  rw [memColumnPolyCode_iff]
  refine ⟨degree_cyclicRepr_lt (p * τ) f, ?_⟩
  have hsum : 1 + X ^ (p * τ) ∣ f + cyclicRepr (p * τ) f :=
    one_add_X_pow_dvd_add_cyclicRepr' (p * τ) f
  have hdvd_sum : (1 + X ^ τ) * g ∣ f + cyclicRepr (p * τ) f :=
    dvd_trans (one_add_X_pow_mul_dvd_one_add_X_pow hg) hsum
  have heq : cyclicRepr (p * τ) f = (f + cyclicRepr (p * τ) f) - f := by ring
  rw [heq]
  exact dvd_sub hdvd_sum hf

/-- Euclidean algorithm in characteristic $2$: for any ring element $y$ and any
$a, b \in \mathbb{N}$, $1 + y^{\gcd(a, b)}$ is an $R$-linear combination of $1 + y^a$ and
$1 + y^b$ (Section III, lines 489–490 and 633). -/
theorem exists_mul_add_mul_eq_one_add_pow_gcd {R : Type*} [CommRing R] [CharP R 2]
    (y : R) (a b : ℕ) :
    ∃ u v : R, u * (1 + y ^ a) + v * (1 + y ^ b) = 1 + y ^ Nat.gcd a b := by
  induction a, b using Nat.gcd.induction with
  | H0 b =>
    refine ⟨0, 1, ?_⟩
    simp
  | H1 a b ha ih =>
    rcases ih with ⟨u', v', huv'⟩
    have hdiv : (1 + y ^ a) ∣ (1 + y ^ (a * (b / a))) := by
      have h1 : 1 + y ^ a = y ^ a - 1 := by rw [CharTwo.sub_eq_add, add_comm]
      have h2 : 1 + y ^ (a * (b / a)) = (y ^ a) ^ (b / a) - 1 := by
        rw [← pow_mul, CharTwo.sub_eq_add, add_comm]
      rw [h1, h2]
      exact sub_one_dvd_pow_sub_one (y ^ a) (b / a)
    rcases hdiv with ⟨q, hq⟩
    have hmod : 1 + y ^ (b % a) = (y ^ (b % a) * q) * (1 + y ^ a) + (1 + y ^ b) := by
      have hba : a * (b / a) + b % a = b := Nat.div_add_mod b a
      calc 1 + y ^ (b % a)
          = 1 + y ^ (b % a) + (y ^ b + y ^ b) := by
            rw [CharTwo.add_self_eq_zero, add_zero]
        _ = y ^ (b % a) * (1 + y ^ (a * (b / a))) + (1 + y ^ b) := by
            rw [mul_add, mul_one, ← pow_add, add_comm (b % a), hba]
            ring
        _ = (y ^ (b % a) * q) * (1 + y ^ a) + (1 + y ^ b) := by
            rw [hq, mul_comm (1 + y ^ a) q, mul_assoc]
    refine ⟨u' * (y ^ (b % a) * q) + v', u', ?_⟩
    rw [Nat.gcd_rec a b, ← huv', hmod]
    ring

/-- Divisibility step from Theorem 1(ii) and Theorem 2: if $\gcd(\gamma, p) = 1$, then
$1 + x^{\gamma p^\nu} \mid (1 + x^{p^\nu}) \Phi_{\gamma, p^{\nu+1}}(x)$. -/
theorem one_add_X_pow_tau_dvd_one_add_X_pow_mul_geomSumPoly [CommRing F] [CharP F 2]
    {p γ ν : ℕ} (hcop : Nat.Coprime γ p) :
    1 + (X : F[X]) ^ (γ * p ^ ν) ∣ (1 + X ^ (p ^ ν)) * geomSumPoly F γ (p ^ (ν + 1)) := by
  rcases exists_mul_add_mul_eq_one_add_pow_gcd ((X : F[X]) ^ (p ^ ν)) p γ with ⟨u, v, huv⟩
  rw [Nat.coprime_comm.mp hcop, pow_one, ← pow_mul, ← pow_mul, mul_comm (p ^ ν) p,
    ← pow_succ', mul_comm (p ^ ν) γ] at huv
  have hmul := congrArg (· * geomSumPoly F γ (p ^ (ν + 1))) huv
  rw [← hmul, add_mul, mul_assoc u, one_add_X_pow_mul_geomSumPoly,
    show γ * p ^ (ν + 1) = p * (γ * p ^ ν) by ring,
    ← one_add_X_pow_mul_geomSumPoly p (γ * p ^ ν)]
  refine dvd_add ?_ ?_
  · refine ⟨u * geomSumPoly F p (γ * p ^ ν), ?_⟩
    ring
  · refine ⟨v * geomSumPoly F γ (p ^ (ν + 1)), ?_⟩
    ring

/-! ## Section III: GEBR Recoverability and Canonical `TauCeti.LinearArrayCode` Bridge -/

/-- The MDS polynomial equation condition in Equation (3) (`\label{eq:mds-cond}`, Section III,
lines 413–419): for every $1 \le i \le k + r - 1$, the equation
$(1 + x^i) s(x) \equiv 0 \pmod{1 + x^{p\tau}}$ has the unique solution $s(x) = 0$ in
$\mathcal{C}_{p\tau}(g(x), \tau, q, d)$. -/
def HasUniqueMdsEquationSolution [CommRing F] (p τ k r : ℕ) (g : F[X]) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ k + r - 1 →
    ∀ s : F[X], MemColumnPolyCode p τ g s → 1 + X ^ (p * τ) ∣ (1 + X ^ i) * s → s = 0

theorem hasUniqueMdsEquationSolution_def [CommRing F] (p τ k r : ℕ) (g : F[X]) :
    HasUniqueMdsEquationSolution p τ k r g =
      (∀ i : ℕ, 1 ≤ i → i ≤ k + r - 1 →
        ∀ s : F[X], MemColumnPolyCode p τ g s → 1 + X ^ (p * τ) ∣ (1 + X ^ i) * s → s = 0) := by
  rfl

@[simp]
theorem hasUniqueMdsEquationSolution_iff [CommRing F] {p τ k r : ℕ} {g : F[X]} :
    HasUniqueMdsEquationSolution p τ k r g ↔
      ∀ i : ℕ, 1 ≤ i → i ≤ k + r - 1 →
        ∀ s : F[X], MemColumnPolyCode p τ g s → 1 + X ^ (p * τ) ∣ (1 + X ^ i) * s → s = 0 := by
  rfl

/-- A $\textsf{GEBR}(p, \tau, k, r, q, g(x))$ code is $(n, k)$ recoverable (can recover up to any
$r$ erased columns out of $n = k + r$ columns, Section III, lines 409–410) if any codeword
vanishing on $k$ columns is identically zero. -/
def IsNKRecoverableGEBR [CommRing F] (p τ k r : ℕ) (g : F[X]) : Prop :=
  ∀ c : Fin (k + r) → F[X], IsGEBRCodeword p τ k r g c →
    ∀ S : Finset (Fin (k + r)), S.card = k → (∀ j ∈ S, c j = 0) → c = 0

theorem isNKRecoverableGEBR_def [CommRing F] (p τ k r : ℕ) (g : F[X]) :
    IsNKRecoverableGEBR p τ k r g =
      (∀ c : Fin (k + r) → F[X], IsGEBRCodeword p τ k r g c →
        ∀ S : Finset (Fin (k + r)), S.card = k → (∀ j ∈ S, c j = 0) → c = 0) := by
  rfl

@[simp]
theorem isNKRecoverableGEBR_iff [CommRing F] {p τ k r : ℕ} {g : F[X]} :
    IsNKRecoverableGEBR p τ k r g ↔
      ∀ c : Fin (k + r) → F[X], IsGEBRCodeword p τ k r g c →
        ∀ S : Finset (Fin (k + r)), S.card = k → (∀ j ∈ S, c j = 0) → c = 0 := by
  rfl

/-- Under `IsNKRecoverableGEBR`, any two GEBR codewords agreeing on $k$ surviving columns are
equal (unique recovery of up to $r$ erased columns). -/
theorem IsNKRecoverableGEBR.eq_of_eq_on_finset [CommRing F] {p τ k r : ℕ} {g : F[X]}
    (hrec : IsNKRecoverableGEBR p τ k r g)
    {c₁ c₂ : Fin (k + r) → F[X]}
    (hc₁ : IsGEBRCodeword p τ k r g c₁) (hc₂ : IsGEBRCodeword p τ k r g c₂)
    (S : Finset (Fin (k + r))) (hS : S.card = k) (heq : ∀ j ∈ S, c₁ j = c₂ j) :
    c₁ = c₂ := by
  have hsub := hrec (c₁ - c₂) (hc₁.sub hc₂) S hS fun j hj ↦ sub_eq_zero.mpr (heq j hj)
  exact sub_eq_zero.mp hsub

/-- Characterization of `IsNKRecoverableGEBR` in terms of erasure of $r$ columns on the
canonical `TauCeti.LinearArrayCode` realization `gebrArrayCode F p τ k r g`. -/
theorem isNKRecoverableGEBR_iff_gebrArrayCode_erase [CommRing F] {p τ k r : ℕ} {g : F[X]} :
    IsNKRecoverableGEBR p τ k r g ↔
      ∀ c ∈ gebrArrayCode F p τ k r g,
        ∀ S : Finset (Fin (k + r)), S.card = k → (∀ j ∈ S, c j = 0) → c = 0 := by
  constructor
  · intro hrec c hc S hS hcS
    have hpoly : IsGEBRCodeword p τ k r g (fun j ↦ TauCeti.codewordToPoly (c j)) :=
      mem_gebrArrayCode_iff.mp hc
    have hc_zero : (fun j ↦ TauCeti.codewordToPoly (c j)) = 0 :=
      hrec _ hpoly S hS fun j hj ↦ by simp [hcS j hj]
    funext j
    exact TauCeti.codewordToPoly_injective (by simpa using congrFun hc_zero j)
  · intro herase c hc S hS hcS
    let v : Fin (k + r) → Fin (p * τ) → F := fun j ↦ TauCeti.polyToCodeword (p * τ) (c j)
    have hcv : (fun j ↦ TauCeti.codewordToPoly (v j)) = c :=
      funext fun j ↦ TauCeti.codewordToPoly_polyToCodeword_of_degree_lt (hc.mem_col j).degree_lt
    have hv_mem : v ∈ gebrArrayCode F p τ k r g := by
      rw [mem_gebrArrayCode_iff, hcv]
      exact hc
    have hv_zero : v = 0 := herase v hv_mem S hS fun j hj ↦ by
      dsimp [v]
      simp [hcS j hj]
    rw [← hcv, hv_zero]
    funext j
    simp

/-- When $\textsf{GEBR}(p, \tau, k, r, q, g(x))$ is $(n, k)$ recoverable over a characteristic-$2$
field $F$ ($p > 0, \tau > 0, g(x) \mid \Phi_{p,\tau}(x)$), the canonical array code
`gebrArrayCode F p τ k r g` has $F$-dimension $k \alpha = k ((p - 1)\tau - \deg(g))$ and the
restriction map to any $k$ columns is a bijection onto $S \to \mathcal{C}_{p\tau}(g(x), \tau, q, d)$
(`main.tex:89-90, 146, 409-410`). -/
theorem gebrArrayCode_bijective_of_isNKRecoverableGEBR [Field F] [CharP F 2]
    {p τ k r : ℕ} (hp : 0 < p) (hτ : 0 < τ) {g : F[X]} (hg : g ∣ geomSumPoly F p τ)
    (hrec : IsNKRecoverableGEBR p τ k r g) :
    Module.finrank F (gebrArrayCode F p τ k r g) = k * ((p - 1) * τ - g.natDegree) ∧
      ∀ S : Finset (Fin (k + r)), S.card = k →
        Function.Bijective (fun c : gebrArrayCode F p τ k r g ↦
          fun j : S ↦ (⟨c.1 j.1, gebrArrayCode_mem_col_cyclicCode c.2 j.1⟩ :
            gebrColumnCyclicCode F p τ g)) := by
  classical
  have hm_pos : 0 < p * τ := Nat.mul_pos hp hτ
  have : NeZero (p * τ) := ⟨hm_pos.ne'⟩
  let α : ℕ := (p - 1) * τ - g.natDegree
  have hα : Module.finrank F (gebrColumnCyclicCode F p τ g) = α :=
    finrank_gebrColumnCyclicCode hp hτ hg
  let ψ : gebrColumnCyclicCode F p τ g →ₗ[F] PolyQuot F (1 + X ^ (p * τ)) :=
    { toFun := fun w ↦ toPolyQuot (1 + X ^ (p * τ)) (TauCeti.codewordToPoly w.1)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun a w ↦ by simp [toPolyQuot_smul] }
  let synd :
      (Fin (k + r) → gebrColumnCyclicCode F p τ g) →ₗ[F]
        (Fin r → PolyQuot F (1 + X ^ (p * τ))) :=
    { toFun := fun c u ↦
        ∑ j : Fin (k + r),
          toPolyQuot (1 + X ^ (p * τ))
            (X ^ ((u : ℕ) * (j : ℕ)) * TauCeti.codewordToPoly (c j).1)
      map_add' := fun c₁ c₂ ↦ by
        ext u
        simp only [Pi.add_apply, Submodule.coe_add, map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        ext u
        simp only [Pi.smul_apply, SetLike.val_smul, map_smul, smul_eq_C_mul, RingHom.id_apply,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_left_comm, ← smul_eq_C_mul, toPolyQuot_smul] }
  let Ψ :
      (Fin r → gebrColumnCyclicCode F p τ g) →ₗ[F]
        (Fin r → PolyQuot F (1 + X ^ (p * τ))) :=
    { toFun := fun v u ↦ ψ (v u)
      map_add' := fun _ _ ↦ by ext u; simp
      map_smul' := fun _ _ ↦ by ext u; simp }
  have hrange_le : LinearMap.range synd ≤ LinearMap.range Ψ := by
    rintro y ⟨c, rfl⟩
    have hmem : ∀ u : Fin r, ∃ w : gebrColumnCyclicCode F p τ g, ψ w = synd c u := by
      intro u
      let P : F[X] := ∑ j : Fin (k + r),
        (X : F[X]) ^ ((u : ℕ) * (j : ℕ)) * TauCeti.codewordToPoly (c j).1
      have hP_dvd : (1 + X ^ τ) * g ∣ P := by
        refine Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right ?_ _
        exact ((mem_gebrColumnCyclicCode_iff_memColumnPolyCode (c j).1).mp (c j).2).dvd
      let rP : F[X] := cyclicRepr (p * τ) P
      have hrP_mem : MemColumnPolyCode p τ g rP := memColumnPolyCode_cyclicRepr hg hP_dvd
      let w : gebrColumnCyclicCode F p τ g :=
        ⟨TauCeti.polyToCodeword (p * τ) rP,
          (mem_gebrColumnCyclicCode_iff_memColumnPolyCode _).mpr (by
            rwa [TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hrP_mem.degree_lt])⟩
      refine ⟨w, ?_⟩
      change toPolyQuot (1 + X ^ (p * τ)) (TauCeti.codewordToPoly w.1) =
        ∑ j : Fin (k + r), toPolyQuot (1 + X ^ (p * τ)) _
      rw [← map_sum]
      change toPolyQuot (1 + X ^ (p * τ))
        (TauCeti.codewordToPoly (TauCeti.polyToCodeword (p * τ) rP)) =
        toPolyQuot (1 + X ^ (p * τ)) P
      rw [TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hrP_mem.degree_lt]
      exact (toPolyQuot_eq_iff_add.mpr (one_add_X_pow_dvd_add_cyclicRepr' (p * τ) P)).symm
    choose v hv using hmem
    exact ⟨v, funext hv⟩
  have hker_equiv : gebrArrayCode F p τ k r g ≃ₗ[F] LinearMap.ker synd :=
    { toFun := fun c ↦
        ⟨fun j ↦ ⟨c.1 j, gebrArrayCode_mem_col_cyclicCode c.2 j⟩, by
          rw [LinearMap.mem_ker, funext_iff]
          intro u
          dsimp [synd]
          rw [← map_sum, toPolyQuot_eq_zero_iff]
          exact (mem_gebrArrayCode_iff.mp c.2).synd_dvd u⟩
      invFun := fun v ↦
        ⟨fun j ↦ (v.1 j).1, by
          rw [mem_gebrArrayCode_iff, isGEBRCodeword_iff]
          refine ⟨fun j ↦ (mem_gebrColumnCyclicCode_iff_memColumnPolyCode (v.1 j).1).mp (v.1 j).2,
            fun u ↦ ?_⟩
          have hu := congrFun (LinearMap.mem_ker.mp v.2) u
          dsimp [synd] at hu
          rwa [← map_sum, toPolyQuot_eq_zero_iff] at hu⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfin_dom :
      Module.finrank F (Fin (k + r) → gebrColumnCyclicCode F p τ g) = (k + r) * α := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul, hα]
  have hfin_cod : Module.finrank F (Fin r → gebrColumnCyclicCode F p τ g) = r * α := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul, hα]
  have hrange_le_dim : Module.finrank F (LinearMap.range synd) ≤ r * α :=
    (Submodule.finrank_mono hrange_le).trans ((LinearMap.finrank_range_le Ψ).trans hfin_cod.le)
  have hrn := LinearMap.finrank_range_add_finrank_ker synd
  rw [hfin_dom, ← hker_equiv.finrank_eq] at hrn
  have hkα_le : k * α ≤ Module.finrank F (gebrArrayCode F p τ k r g) := by
    have : (k + r) * α = k * α + r * α := by ring
    omega
  let res :
      ∀ S : Finset (Fin (k + r)),
        gebrArrayCode F p τ k r g →ₗ[F] (S → gebrColumnCyclicCode F p τ g) := fun S ↦
    { toFun := fun c j ↦ ⟨c.1 j.1, gebrArrayCode_mem_col_cyclicCode c.2 j.1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hres_inj : ∀ S : Finset (Fin (k + r)), S.card = k → Function.Injective (res S) := by
    intro S hS
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hcS : ∀ j ∈ S, c.1 j = 0 := fun j hj ↦ congrArg Subtype.val (congrFun hc ⟨j, hj⟩)
    exact Subtype.ext ((isNKRecoverableGEBR_iff_gebrArrayCode_erase.mp hrec) c.1 c.2 S hS hcS)
  have hfin_S :
      ∀ S : Finset (Fin (k + r)),
        S.card = k → Module.finrank F (S → gebrColumnCyclicCode F p τ g) = k * α := by
    intro S hS
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hS,
      smul_eq_mul, hα]
  have hle_univ : k ≤ (Finset.univ : Finset (Fin (k + r))).card := by simp
  rcases Finset.exists_subset_card_eq hle_univ with ⟨S₀, -, hS₀⟩
  have hle_kα : Module.finrank F (gebrArrayCode F p τ k r g) ≤ k * α := by
    simpa only [hfin_S S₀ hS₀] using LinearMap.finrank_le_finrank_of_injective (hres_inj S₀ hS₀)
  have hfin_eq : Module.finrank F (gebrArrayCode F p τ k r g) = k * α :=
    le_antisymm hle_kα hkα_le
  refine ⟨hfin_eq, fun S hS ↦ ?_⟩
  have hinj := hres_inj S hS
  have hdim_eq :
      Module.finrank F (gebrArrayCode F p τ k r g) =
        Module.finrank F (S → gebrColumnCyclicCode F p τ g) :=
    hfin_eq.trans (hfin_S S hS).symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩

/-- If `IsNKRecoverableGEBR p τ k r g` holds with $r \ge 2$, then Eq. (3)
(`HasUniqueMdsEquationSolution p τ k r g`) holds (Section III, lines 411–419). -/
theorem hasUniqueMdsEquationSolution_of_isNKRecoverableGEBR [CommRing F] [CharP F 2]
    {p τ k r : ℕ} {g : F[X]} (hr : 2 ≤ r) (hrec : IsNKRecoverableGEBR p τ k r g) :
    HasUniqueMdsEquationSolution p τ k r g := by
  classical
  intro i hi1 hikr s hs hdvd
  have hkr_pos : 0 < k + r := by omega
  have hi_lt : i < k + r := by omega
  let j0 : Fin (k + r) := ⟨0, hkr_pos⟩
  let ji : Fin (k + r) := ⟨i, hi_lt⟩
  have hne : ji ≠ j0 := by
    intro h
    have : i = 0 := congrArg Fin.val h
    omega
  let c : Fin (k + r) → F[X] := fun j ↦ if j = j0 ∨ j = ji then s else 0
  have hc : IsGEBRCodeword p τ k r g c := by
    rw [isGEBRCodeword_iff]
    refine ⟨fun j ↦ ?_, fun u ↦ ?_⟩
    · dsimp [c]
      split_ifs
      · exact hs
      · exact memColumnPolyCode_zero p τ g
    · have hsum :
          (∑ j : Fin (k + r), (X : F[X]) ^ ((u : ℕ) * (j : ℕ)) * c j) =
            (1 + X ^ ((u : ℕ) * i)) * s := by
        rw [← Finset.sum_subset (s₁ := {j0, ji}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne.symm]
          dsimp [c, j0, ji]
          simp only [or_true, ↓reduceIte, pow_zero]
          ring
        · intro j _ hj
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          dsimp [c]
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h.elim hj.1 hj.2), mul_zero]
      rw [hsum]
      have hfactor :
          (1 + (X : F[X]) ^ ((u : ℕ) * i)) * s =
            geomSumPoly F (u : ℕ) i * ((1 + X ^ i) * s) := by
        calc (1 + (X : F[X]) ^ ((u : ℕ) * i)) * s
            = ((1 + X ^ i) * geomSumPoly F (u : ℕ) i) * s := by
              rw [one_add_X_pow_mul_geomSumPoly]
          _ = geomSumPoly F (u : ℕ) i * ((1 + X ^ i) * s) := by ring
      rw [hfactor]
      exact dvd_mul_of_dvd_right hdvd _
  have hcard_compl : (Finset.univ \ ({j0, ji} : Finset (Fin (k + r)))).card = k + r - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hne.symm]
  have hk_le : k ≤ (Finset.univ \ ({j0, ji} : Finset (Fin (k + r)))).card := by omega
  rcases Finset.exists_subset_card_eq hk_le with ⟨S, hS_sub, hS_card⟩
  have hc0 : c = 0 := by
    refine hrec c hc S hS_card fun j hj ↦ ?_
    have hj_compl := hS_sub hj
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj_compl
    dsimp [c]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (h.elim hj_compl.2.1 hj_compl.2.2)
  have hs0 : c j0 = 0 := congrFun hc0 j0
  dsimp [c] at hs0
  simpa using hs0

private theorem one_add_X_pow_dvd_of_X_pow_mul_dvd [CommRing F] [CharP F 2]
    {m : ℕ} [NeZero m] {a : ℕ} {f : F[X]} (h : 1 + X ^ m ∣ X ^ a * f) :
    1 + X ^ m ∣ f := by
  rw [one_add_X_pow_dvd_iff_forall_cyclicCoeff_eq_zero] at h ⊢
  intro ℓ
  have h1 := h (ℓ + (a : ZMod m))
  rwa [cyclicCoeff_X_pow_mul, add_sub_cancel_right] at h1

private theorem one_add_X_pow_dvd_of_one_add_X_pow_mul_dvd [CommRing F] [CharP F 2]
    {p τ k r i : ℕ} [NeZero (p * τ)] {g f : F[X]}
    (hmds : HasUniqueMdsEquationSolution p τ k r g) (hg : g ∣ geomSumPoly F p τ)
    (hi1 : 1 ≤ i) (hikr : i ≤ k + r - 1) (hf : (1 + X ^ τ) * g ∣ f)
    (hdvd : 1 + X ^ (p * τ) ∣ (1 + X ^ i) * f) :
    1 + X ^ (p * τ) ∣ f := by
  let rf := cyclicRepr (p * τ) f
  have hrf_mem : MemColumnPolyCode p τ g rf := memColumnPolyCode_cyclicRepr hg hf
  have hsum : 1 + X ^ (p * τ) ∣ f + rf := one_add_X_pow_dvd_add_cyclicRepr' (p * τ) f
  have hdvd_rf : 1 + X ^ (p * τ) ∣ (1 + X ^ i) * rf := by
    have h1 : 1 + X ^ (p * τ) ∣ (1 + X ^ i) * (f + rf) := dvd_mul_of_dvd_right hsum _
    have heq : (1 + X ^ i) * rf = (1 + X ^ i) * (f + rf) - (1 + X ^ i) * f := by ring
    rw [heq]
    exact dvd_sub h1 hdvd
  have hrf0 : rf = 0 := hmds i hi1 hikr rf hrf_mem hdvd_rf
  rwa [hrf0, add_zero] at hsum

private theorem one_add_X_pow_dvd_of_prod_vandermonde_factors_dvd [CommRing F] [CharP F 2]
    {ι : Type*} {p τ k r : ℕ} [NeZero (p * τ)] {g : F[X]}
    (hmds : HasUniqueMdsEquationSolution p τ k r g) (hg : g ∣ geomSumPoly F p τ)
    (T : Finset ι) (a b : ι → ℕ)
    (hab : ∀ x ∈ T, a x < b x ∧ b x < k + r) :
    ∀ {f : F[X]}, (1 + X ^ τ) * g ∣ f →
      1 + X ^ (p * τ) ∣ (∏ x ∈ T, (X ^ (b x) - X ^ (a x))) * f →
      1 + X ^ (p * τ) ∣ f := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro f _ hdvd
    simpa using hdvd
  | @insert x T hx ih =>
    intro f hf hdvd
    have hdvd' :
        1 + X ^ (p * τ) ∣
          (∏ y ∈ T, (X ^ (b y) - X ^ (a y))) * ((X ^ (b x) - X ^ (a x)) * f) := by
      rwa [Finset.prod_insert hx, mul_comm (X ^ (b x) - X ^ (a x)), mul_assoc] at hdvd
    have hx_ab := hab x (Finset.mem_insert_self x T)
    have hfactor :
        (X : F[X]) ^ (b x) - X ^ (a x) = X ^ (a x) * (1 + X ^ (b x - a x)) := by
      rw [CharTwo.sub_eq_add, mul_add, mul_one, ← pow_add,
        Nat.add_sub_of_le (le_of_lt hx_ab.1), add_comm]
    have hdvd_inner : 1 + X ^ (p * τ) ∣ (X ^ (b x) - X ^ (a x)) * f :=
      ih (fun y hy ↦ hab y (Finset.mem_insert_of_mem hy)) (dvd_mul_of_dvd_right hf _) hdvd'
    rw [hfactor, mul_assoc] at hdvd_inner
    have hdvd_step := one_add_X_pow_dvd_of_X_pow_mul_dvd hdvd_inner
    exact one_add_X_pow_dvd_of_one_add_X_pow_mul_dvd hmds hg
      (by omega) (by omega) hf hdvd_step

/-- If Eq. (3) (`HasUniqueMdsEquationSolution p τ k r g`) holds, then
$\textsf{GEBR}(p, \tau, k, r, q, g(x))$ is $(n, k)$ recoverable (Section III, lines 411–419,
citing [2, Lemma 7]). -/
theorem isNKRecoverableGEBR_of_hasUniqueMdsEquationSolution [CommRing F] [CharP F 2]
    {p τ k r : ℕ} [NeZero (p * τ)] {g : F[X]}
    (hg : g ∣ geomSumPoly F p τ) (hmds : HasUniqueMdsEquationSolution p τ k r g) :
    IsNKRecoverableGEBR p τ k r g := by
  classical
  intro c hc S hS hcS
  have hSc_card : Sᶜ.card = r := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
    omega
  let e : Fin r ↪o Fin (k + r) := Sᶜ.orderEmbOfFin hSc_card
  let M : Matrix (Fin r) (Fin r) F[X] :=
    (Matrix.vandermonde fun a : Fin r ↦ (X : F[X]) ^ (e a : ℕ))ᵀ
  have hM_mulVec :
      ∀ u : Fin r, 1 + X ^ (p * τ) ∣ M.mulVec (fun a ↦ c (e a)) u := by
    intro u
    have hsum_eq :
        M.mulVec (fun a ↦ c (e a)) u =
          ∑ j : Fin (k + r), X ^ ((u : ℕ) * (j : ℕ)) * c j := by
      have hsub :
          (∑ j : Fin (k + r), (X : F[X]) ^ ((u : ℕ) * (j : ℕ)) * c j) =
            ∑ j ∈ Sᶜ, X ^ ((u : ℕ) * (j : ℕ)) * c j := by
        refine (Finset.sum_subset (Finset.subset_univ Sᶜ) ?_).symm
        intro j _ hj
        rw [Finset.mem_compl, not_not] at hj
        rw [hcS j hj, mul_zero]
      rw [hsub]
      have hmap : Sᶜ = Finset.univ.map e.toEmbedding := by
        ext j
        simp [e]
      rw [hmap, Finset.sum_map]
      simp only [Matrix.mulVec, dotProduct, M, Matrix.transpose_apply, Matrix.vandermonde_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← pow_mul, mul_comm (e a : ℕ)]
      rfl
    rw [hsum_eq]
    exact hc.synd_dvd u
  have hdet_dvd : ∀ b : Fin r, 1 + X ^ (p * τ) ∣ M.det * c (e b) := by
    intro b
    have hadj :
        M.det * c (e b) = (M.adjugate.mulVec (M.mulVec (fun a ↦ c (e a)))) b := by
      have h1 := congrFun (Matrix.mulVec_mulVec (fun a ↦ c (e a)) M.adjugate M) b
      rw [h1, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        smul_eq_mul]
    rw [hadj]
    unfold Matrix.mulVec dotProduct
    refine Finset.dvd_sum fun u _ ↦ dvd_mul_of_dvd_right (hM_mulVec u) _
  have hdet_eq :
      M.det =
        ∏ q ∈ Finset.univ.sigma (fun a : Fin r ↦ Finset.Ioi a),
          ((X : F[X]) ^ (e q.2 : ℕ) - X ^ (e q.1 : ℕ)) := by
    dsimp [M]
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    exact (Finset.prod_sigma Finset.univ (fun a : Fin r ↦ Finset.Ioi a)
      (fun q ↦ (X : F[X]) ^ (e q.2 : ℕ) - X ^ (e q.1 : ℕ))).symm
  have hce_zero : ∀ b : Fin r, c (e b) = 0 := by
    intro b
    have hdvd_b := hdet_dvd b
    rw [hdet_eq] at hdvd_b
    have hdvd_cb : 1 + X ^ (p * τ) ∣ c (e b) := by
      refine one_add_X_pow_dvd_of_prod_vandermonde_factors_dvd hmds hg
        (Finset.univ.sigma (fun a : Fin r ↦ Finset.Ioi a))
        (fun q ↦ (e q.1 : ℕ)) (fun q ↦ (e q.2 : ℕ))
        (fun q hq ↦ ⟨e.strictMono (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hq).2), (e q.2).isLt⟩)
        (hc.mem_col (e b)).dvd hdvd_b
    exact eq_zero_of_degree_lt_of_one_add_X_pow_dvd (hc.mem_col (e b)).degree_lt hdvd_cb
  funext j
  rw [Pi.zero_apply]
  by_cases hj : j ∈ S
  · exact hcS j hj
  · have hj_compl : j ∈ Sᶜ := Finset.mem_compl.mpr hj
    have hj_range : j ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hj_compl
    rcases hj_range with ⟨b, rfl⟩
    exact hce_zero b

/-- Equivalence of $(n, k)$ recoverability of $\textsf{GEBR}(p, \tau, k, r, q, g(x))$ and the
unique solution property for Equation (3) (`\label{eq:mds-cond}`, Section III, lines 411–419,
citing [2, Lemma 7]) under $r \ge 2$ (`hr : 2 ≤ r`) and $g(x) \mid \Phi_{p,\tau}(x)$
(`hg : g ∣ geomSumPoly F p τ`). -/
theorem isNKRecoverableGEBR_iff_hasUniqueMdsEquationSolution [CommRing F] [CharP F 2]
    {p τ k r : ℕ} [NeZero (p * τ)] {g : F[X]}
    (hr : 2 ≤ r) (hg : g ∣ geomSumPoly F p τ) :
    IsNKRecoverableGEBR p τ k r g ↔ HasUniqueMdsEquationSolution p τ k r g :=
  ⟨hasUniqueMdsEquationSolution_of_isNKRecoverableGEBR hr,
    isNKRecoverableGEBR_of_hasUniqueMdsEquationSolution hg⟩

end Papers.arxiv_2209_05640

end
