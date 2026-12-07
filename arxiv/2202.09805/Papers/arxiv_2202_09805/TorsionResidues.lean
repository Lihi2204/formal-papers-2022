module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Arreche, Yi Zhang, "Mahler
   discrete residues and summability for rational functions", arXiv:2202.09805 (v5),
   https://arxiv.org/abs/2202.09805, DOI: https://doi.org/10.1145/3476446.3536186. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09805.Basic
public import Papers.arxiv_2202_09805.Decomposition
public import Papers.arxiv_2202_09805.TrajectoriesAndTrees
public import Papers.arxiv_2202_09805.MahlerCoefficients
public import Papers.arxiv_2202_09805.SupportAndDispersion
public import Papers.arxiv_2202_09805.CyclicOperators

/-!
# Torsion Mahler Discrete Residues and Summability

Formalization of the torsion branch (`τ ⊂ Kˣ_t`) of Mahler discrete residues and summability
for rational functions over an algebraically closed field `K` of characteristic zero (`2 ≤ p`),
proven under standard Lean axioms.

## Main declarations

* `IsPrimitiveLevelIndex`: predicate `(n = 0 ∧ i.val = 0) ∨ (1 ≤ n ∧ ¬ (p ∣ i.val))` indexing
  primitive level-`n` roots of unity in `ZMod (p ^ n)`.
* `torsionPole`: parametrization `ζ_{p^n}^i γ^{p^{ℓ - n}}` of elements in a torsion Mahler tree
  `τ` relative to a cycle representative `γ ∈ 𝒞(τ)`.
* `exists_unique_torsionPole`: unique root representation of `α ∈ τ` (`lem:root-representation`).
* `torsionHeight`: torsion height `h(f, τ)` (`defn:height`, torsion case).
* `torsionCoeff` and `treeProj_eq_sum_torsionPole`: torsion partial fraction expansion of `f_τ`
  (`lem:torsion-expansion`, `eq:torsion-expansion`, `eq:coefficients-torsion-expansion`).
* `mahlerOp_sum_torsion_zero_layer` and `mahlerOp_sum_torsion_succ_layer`: action of `σ` on
  torsion partial fraction layers (`rem:sigma-torsion`, `eq:sigma-torsion0`, `eq:sigma-torsion+`).
* `torsionCyclicInvCoeff`, `torsionHatCoeff`, and `torsionResidue`: torsion Mahler discrete
  residues `dres(f, τ, k)` and independence of the base cycle element `γ ∈ 𝒞(τ)`
  (`defn:torsion-residues`, `rem:torsion-residue-independent`).

## Source correspondence

* Section 4.2 (`arXiv:2202.09805v5`, `sec:tree-residues`): `lem:root-representation`,
  `defn:height`.
* Section 4.2.2 (`arXiv:2202.09805v5`, `sec:torsion-residues`): `lem:torsion-expansion`,
  `eq:torsion-expansion`, `eq:coefficients-torsion-expansion`, `rem:sigma-torsion`,
  `eq:sigma-torsion0`, `eq:sigma-torsion+`, `defn:torsion-residues`,
  `eq:torsion-residue-coefficient0`, `eq:torsion-residue-coefficient-L`,
  `eq:torsion-residue-coefficients`, `rem:torsion-residue-independent`.
-/

public section

namespace Papers.arxiv_2202_09805

open Polynomial RatFunc LaurentPolynomial

section TorsionRootRepresentation

/-- Primitive level-`n` index condition in `ZMod (p ^ n)` (`lem:root-representation` and
`eq:torsion-expansion`): either `n = 0` and `i = 0`, or `1 ≤ n` and `¬ (p ∣ i.val)`. -/
@[expose] def IsPrimitiveLevelIndex (p n : ℕ) (i : ZMod (p ^ n)) : Prop :=
  (n = 0 ∧ i.val = 0) ∨ (1 ≤ n ∧ ¬ (p ∣ i.val))

/-- Decidability predicate for `IsPrimitiveLevelIndex`. -/
scoped instance instDecidablePredIsPrimitiveLevelIndex (p n : ℕ) :
    DecidablePred (IsPrimitiveLevelIndex p n) := fun i ↦
  inferInstanceAs (Decidable ((n = 0 ∧ i.val = 0) ∨ (1 ≤ n ∧ ¬ (p ∣ i.val))))

@[simp]
lemma isPrimitiveLevelIndex_zero (p : ℕ) (i : ZMod (p ^ 0)) :
    IsPrimitiveLevelIndex p 0 i := by
  left
  refine ⟨rfl, ?_⟩
  have hlt : i.val < 1 := by simpa using ZMod.val_lt i
  omega

@[simp]
lemma isPrimitiveLevelIndex_succ (p n : ℕ) (i : ZMod (p ^ (n + 1))) :
    IsPrimitiveLevelIndex p (n + 1) i ↔ ¬ (p ∣ i.val) := by
  simp [IsPrimitiveLevelIndex]

private lemma val_castHom_pow_succ {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (i : ZMod (p ^ (n + 1))) :
    (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) i).val = i.val % p ^ n := by
  have hne : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
  have hne1 : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (by omega)⟩
  let π := ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
  have hcast : ((π i).val : ZMod (p ^ n)) = ((i.val : ℕ) : ZMod (p ^ n)) := by
    rw [ZMod.natCast_zmod_val, ← map_natCast π, ZMod.natCast_zmod_val]
  have hval := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt (ZMod.val_lt (π i)), ZMod.val_natCast] at hval

/-- The torsion-tree element `ζ_{p^n}^i γ^{p^{ℓ - n}} ∈ Kˣ` associated with a compatible system
`sys : CompatibleRootsOfUnity K p`, cycle element `γ ∈ 𝒞(τ)`, level `n : ℕ`, `i : ZMod (p ^ n)`,
and cycle shift `l : ZMod (cycleLength τ)`. -/
@[expose] noncomputable def torsionPole {K : Type*} [Field K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} (γ : Kˣ) (n : ℕ) (i : ZMod (p ^ n))
    (l : ZMod (cycleLength τ)) : Kˣ :=
  (sys.rootUnit (by omega) n) ^ i.val * cyclePow (τ := τ) γ (l - (n : ZMod (cycleLength τ)))

lemma torsionPole_def {K : Type*} [Field K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} (γ : Kˣ) (n : ℕ) (i : ZMod (p ^ n))
    (l : ZMod (cycleLength τ)) :
    torsionPole sys hp γ n i l =
      (sys.rootUnit (by omega) n) ^ i.val * cyclePow (τ := τ) γ (l - (n : ZMod (cycleLength τ))) :=
  rfl

@[simp]
lemma torsionPole_zero_level {K : Type*} [Field K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} (γ : Kˣ) (i : ZMod (p ^ 0))
    (l : ZMod (cycleLength τ)) :
    torsionPole sys hp γ 0 i l = cyclePow (τ := τ) γ l := by
  have hi : i.val = 0 := by
    have hlt : i.val < 1 := by simpa using ZMod.val_lt i
    omega
  rw [torsionPole, hi]
  simp

/-- Raising `torsionPole sys hp γ (n + 1) i l` to the `p`-th power drops the level from `n + 1`
to `n` along the canonical projection `ZMod (p ^ (n + 1)) →+* ZMod (p ^ n)`. -/
lemma torsionPole_succ_pow_prime {K : Type*} [Field K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (n : ℕ) (i : ZMod (p ^ (n + 1))) (l : ZMod (cycleLength τ)) :
    (torsionPole sys hp γ (n + 1) i l) ^ p =
      torsionPole sys hp γ n
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) i) l := by
  have hp1 : 1 ≤ p := by omega
  have hne_e : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  set π := ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
  rw [torsionPole, torsionPole, mul_pow]
  congr 1
  · have hsucc_u : (sys.rootUnit hp1 (n + 1)) ^ p = sys.rootUnit hp1 n :=
      Units.ext (by simp)
    have hpn_u : (sys.rootUnit hp1 n) ^ (p ^ n) = 1 :=
      Units.ext (by simp)
    calc ((sys.rootUnit hp1 (n + 1)) ^ i.val) ^ p
        = ((sys.rootUnit hp1 (n + 1)) ^ p) ^ i.val := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (sys.rootUnit hp1 n) ^ i.val := by rw [hsucc_u]
      _ = (sys.rootUnit hp1 n) ^ (p ^ n * (i.val / p ^ n) + i.val % p ^ n) := by
            rw [Nat.div_add_mod]
      _ = ((sys.rootUnit hp1 n) ^ (p ^ n)) ^ (i.val / p ^ n) *
            (sys.rootUnit hp1 n) ^ (i.val % p ^ n) := by rw [pow_add, pow_mul]
      _ = (sys.rootUnit hp1 n) ^ (π i).val := by
            rw [hpn_u, one_pow, one_mul, val_castHom_pow_succ hp n i]
  · have hmem := cyclePow_mem_mahlerCycle hγ (l - ((n + 1 : ℕ) : ZMod (cycleLength τ)))
    have hcast1 : ((1 : ℕ) : ZMod (cycleLength τ)) = 1 := Nat.cast_one
    have hpow1 :
        (cyclePow (τ := τ) γ (l - ((n + 1 : ℕ) : ZMod (cycleLength τ)))) ^ p =
          cyclePow (τ := τ) (cyclePow (τ := τ) γ (l - ((n + 1 : ℕ) : ZMod (cycleLength τ)))) 1 := by
      rw [← hcast1, cyclePow_natCast hmem 1, pow_one]
    rw [hpow1, cyclePow_add hγ]
    congr 1
    push_cast
    ring

/-- Raising `torsionPole sys hp γ n i l` to `p ^ n` recovers `cyclePow γ l ∈ mahlerCycle τ`. -/
lemma torsionPole_pow_prime_pow {K : Type*} [Field K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (n : ℕ) (i : ZMod (p ^ n)) (l : ZMod (cycleLength τ)) :
    (torsionPole sys hp γ n i l) ^ (p ^ n) = cyclePow (τ := τ) γ l := by
  have hp1 : 1 ≤ p := by omega
  have hne_e : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  rw [torsionPole, mul_pow]
  have hroot1 : ((sys.rootUnit hp1 n) ^ i.val) ^ (p ^ n) = 1 := by
    have hpn_u : (sys.rootUnit hp1 n) ^ (p ^ n) = 1 :=
      Units.ext (by simp)
    rw [← pow_mul, mul_comm, pow_mul, hpn_u, one_pow]
  have hmem := cyclePow_mem_mahlerCycle hγ (l - (n : ZMod (cycleLength τ)))
  have hcyc :
      (cyclePow (τ := τ) γ (l - (n : ZMod (cycleLength τ)))) ^ (p ^ n) =
        cyclePow (τ := τ) γ l := by
    rw [← cyclePow_natCast hmem n, cyclePow_add hγ, sub_add_cancel]
  rw [hroot1, one_mul, hcyc]

/-- Every `torsionPole sys hp γ n i l` belongs to the Mahler tree `τ` when `γ ∈ mahlerCycle τ`. -/
lemma mahlerTreeOf_torsionPole {K : Type*} [Field K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (n : ℕ) (i : ZMod (p ^ n)) (l : ZMod (cycleLength τ)) :
    mahlerTreeOf p (by omega) (torsionPole sys hp γ n i l) = τ := by
  have hp1 : 1 ≤ p := by omega
  have hcyc_mem := cyclePow_mem_mahlerCycle hγ l
  calc mahlerTreeOf p hp1 (torsionPole sys hp γ n i l)
      = mahlerTreeOf p hp1 ((torsionPole sys hp γ n i l) ^ (p ^ n)) :=
        (mahlerTreeOf_pow_prime_pow p hp1 _ n).symm
    _ = mahlerTreeOf p hp1 (cyclePow (τ := τ) γ l) := by
        rw [torsionPole_pow_prime_pow sys hp hγ n i l]
    _ = τ := (mem_mahlerCycle_iff_orderOf.mp hcyc_mem).1

/-- Shifting the base cycle element `γ ↦ cyclePow γ j` shifts `l ↦ l + j` in `torsionPole`. -/
lemma torsionPole_cyclePow {K : Type*} [Field K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (j : ZMod (cycleLength τ)) (n : ℕ) (i : ZMod (p ^ n))
    (l : ZMod (cycleLength τ)) :
    torsionPole sys hp (cyclePow (τ := τ) γ j) n i l =
      torsionPole sys hp γ n i (l + j) := by
  rw [torsionPole, torsionPole, cyclePow_add hγ]
  congr 2
  ring

private lemma torsionPole_pow_prime_pow_sub_one {K : Type*} [Field K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (m : ℕ) (i : ZMod (p ^ (m + 1))) (l : ZMod (cycleLength τ)) :
    ∃ i₁ : ZMod (p ^ 1),
      i₁.val = i.val % p ∧
      (torsionPole sys hp γ (m + 1) i l) ^ (p ^ m) = torsionPole sys hp γ 1 i₁ l := by
  induction m with
  | zero =>
    have : NeZero (p ^ (0 + 1)) := ⟨pow_ne_zero (0 + 1) (by omega)⟩
    refine ⟨i, ?_, by simp⟩
    have hlt : i.val < p := by simpa using ZMod.val_lt i
    exact (Nat.mod_eq_of_lt hlt).symm
  | succ m ih =>
    let π := ZMod.castHom (pow_dvd_pow p (Nat.le_succ (m + 1))) (ZMod (p ^ (m + 1)))
    obtain ⟨i₁, hi₁_val, hi₁_eq⟩ := ih (π i)
    refine ⟨i₁, ?_, ?_⟩
    · calc i₁.val = (π i).val % p := hi₁_val
        _ = (i.val % p ^ (m + 1)) % p := by rw [val_castHom_pow_succ hp (m + 1) i]
        _ = (i.val % (p ^ m * p)) % p := by rw [pow_succ p m]
        _ = i.val % p := Nat.mod_mul_left_mod i.val (p ^ m) p
    · rw [pow_succ', pow_mul, torsionPole_succ_pow_prime sys hp hγ (m + 1) i l, hi₁_eq]

/-- When `IsPrimitiveLevelIndex p n i` holds, `n` is the minimal exponent `r : ℕ` for which
`(torsionPole sys hp γ n i l) ^ (p ^ r) ∈ mahlerCycle τ`. -/
lemma min_pow_mem_mahlerCycle_torsionPole {K : Type*} [Field K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    {n : ℕ} {i : ZMod (p ^ n)} (hi : IsPrimitiveLevelIndex p n i)
    (l : ZMod (cycleLength τ)) {r : ℕ}
    (hr : (torsionPole sys hp γ n i l) ^ (p ^ r) ∈ mahlerCycle τ) :
    n ≤ r := by
  by_contra hlt
  have hn_pos : 1 ≤ n := by omega
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hndvd : ¬ (p ∣ i.val) := (isPrimitiveLevelIndex_succ p m i).mp hi
  obtain ⟨i₁, hi₁_val, hi₁_eq⟩ := torsionPole_pow_prime_pow_sub_one sys hp hγ m i l
  have hm_mem : (torsionPole sys hp γ (m + 1) i l) ^ (p ^ m) ∈ mahlerCycle τ := by
    have hpow_m :
        (torsionPole sys hp γ (m + 1) i l) ^ (p ^ m) =
          ((torsionPole sys hp γ (m + 1) i l) ^ (p ^ r)) ^ (p ^ (m - r)) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow_m]
    exact (pow_prime_pow_mem_mahlerCycle hr (m - r)).1
  rw [hi₁_eq, torsionPole] at hm_mem
  have hcyc_mem := cyclePow_mem_mahlerCycle hγ (l - ((1 : ℕ) : ZMod (cycleLength τ)))
  obtain ⟨_, hfin₁, hcop₁⟩ := mem_mahlerCycle_iff_orderOf.mp hm_mem
  obtain ⟨_, hfin₂, hcop₂⟩ := mem_mahlerCycle_iff_orderOf.mp hcyc_mem
  set s := orderOf ((sys.rootUnit (by omega) 1) ^ i₁.val *
    cyclePow (τ := τ) γ (l - ((1 : ℕ) : ZMod (cycleLength τ))))
  set t := orderOf (cyclePow (τ := τ) γ (l - ((1 : ℕ) : ZMod (cycleLength τ))))
  have hpow_st : ((sys.rootUnit (by omega) 1) ^ i₁.val) ^ (s * t) = 1 := by
    have hs : ((sys.rootUnit (by omega) 1) ^ i₁.val *
        cyclePow (τ := τ) γ (l - ((1 : ℕ) : ZMod (cycleLength τ)))) ^ s = 1 :=
      pow_orderOf_eq_one _
    have ht : (cyclePow (τ := τ) γ (l - ((1 : ℕ) : ZMod (cycleLength τ)))) ^ t = 1 :=
      pow_orderOf_eq_one _
    have h1 : ((sys.rootUnit (by omega) 1) ^ i₁.val) ^ (s * t) =
        (((sys.rootUnit (by omega) 1) ^ i₁.val) ^ s) ^ t := pow_mul _ s t
    have h2 : (cyclePow (τ := τ) γ (l - ((1 : ℕ) : ZMod (cycleLength τ)))) ^ (s * t) = 1 := by
      rw [mul_comm s t, pow_mul, ht, one_pow]
    calc ((sys.rootUnit (by omega) 1) ^ i₁.val) ^ (s * t)
        = ((sys.rootUnit (by omega) 1) ^ i₁.val) ^ (s * t) *
            (cyclePow (τ := τ) γ (l - ((1 : ℕ) : ZMod (cycleLength τ)))) ^ (s * t) := by
            rw [h2, mul_one]
      _ = ((sys.rootUnit (by omega) 1) ^ i₁.val *
            cyclePow (τ := τ) γ (l - ((1 : ℕ) : ZMod (cycleLength τ)))) ^ (s * t) :=
            (mul_pow _ _ _).symm
      _ = (((sys.rootUnit (by omega) 1) ^ i₁.val *
            cyclePow (τ := τ) γ (l - ((1 : ℕ) : ZMod (cycleLength τ)))) ^ s) ^ t :=
            pow_mul _ s t
      _ = 1 := by rw [hs, one_pow]
  have hprim : IsPrimitiveRoot (sys.root 1) p := by simpa using sys.isPrimitiveRoot 1
  have hpow_K : (sys.root 1) ^ (i₁.val * (s * t)) = 1 := by
    have hval := congrArg Units.val hpow_st
    simpa [Units.val_pow_eq_pow_val, pow_mul] using hval
  have hp_dvd : p ∣ i₁.val * (s * t) := hprim.dvd_of_pow_eq_one _ hpow_K
  have hcop_st : Nat.Coprime (s * t) p := hcop₁.mul_left hcop₂
  have hp_dvd_i₁ : p ∣ i₁.val := hcop_st.symm.dvd_of_dvd_mul_right hp_dvd
  rw [hi₁_val] at hp_dvd_i₁
  have hmod0 : i.val % p = 0 := by
    rw [← Nat.mod_mod i.val p]
    exact Nat.dvd_iff_mod_eq_zero.mp hp_dvd_i₁
  exact hndvd (Nat.dvd_iff_mod_eq_zero.mpr hmod0)

/-- **Lemma `lem:root-representation`**: for a torsion Mahler tree `τ`, any `γ ∈ 𝒞(τ)`, and any
`α ∈ τ`, there exist unique `n : ℕ`, `i : ZMod (p ^ n)`, and `l : ZMod (cycleLength τ)` such that
`IsPrimitiveLevelIndex p n i` and `torsionPole sys hp γ n i l = α`. -/
theorem exists_unique_torsionPole {K : Type*} [Field K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    {α : Kˣ} (hα : mahlerTreeOf p (by omega) α = τ) :
    ∃ (n : ℕ) (i : ZMod (p ^ n)) (l : ZMod (cycleLength τ)),
      IsPrimitiveLevelIndex p n i ∧ torsionPole sys hp γ n i l = α ∧
        ∀ (n' : ℕ) (i' : ZMod (p ^ n')) (l' : ZMod (cycleLength τ)),
          IsPrimitiveLevelIndex p n' i' → torsionPole sys hp γ n' i' l' = α →
            ∃ hnn : n' = n, hnn ▸ i' = i ∧ l' = l := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hne_e : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  have hex_pow : ∃ r : ℕ, α ^ (p ^ r) ∈ mahlerCycle τ := by
    have hγ_tree : mahlerTreeOf p hp1 γ = τ := (mem_mahlerCycle_iff_orderOf.mp hγ).1
    obtain ⟨r, s, hrs⟩ : mahlerRel p α γ :=
      (mahlerTreeOf_eq_iff p hp1 α γ).mp (hα.trans hγ_tree.symm)
    refine ⟨r, ?_⟩
    rw [hrs, ← cyclePow_natCast hγ s]
    exact cyclePow_mem_mahlerCycle hγ (s : ZMod (cycleLength τ))
  let n : ℕ := Nat.find hex_pow
  have hne_pn : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
  have hn_mem : α ^ (p ^ n) ∈ mahlerCycle τ := Nat.find_spec hex_pow
  obtain ⟨l, hl_eq⟩ := (cyclePow_bijective hγ).2 ⟨α ^ (p ^ n), hn_mem⟩
  have hl_val : cyclePow (τ := τ) γ l = α ^ (p ^ n) := Subtype.ext_iff.mp hl_eq
  let β : Kˣ := α * (cyclePow (τ := τ) γ (l - (n : ZMod (cycleLength τ))))⁻¹
  have hβ_pow : (β : K) ^ (p ^ n) = 1 := by
    have hmem_shift := cyclePow_mem_mahlerCycle hγ (l - (n : ZMod (cycleLength τ)))
    have hshift_pow :
        (cyclePow (τ := τ) γ (l - (n : ZMod (cycleLength τ)))) ^ (p ^ n) = α ^ (p ^ n) := by
      rw [← cyclePow_natCast hmem_shift n, cyclePow_add hγ, sub_add_cancel, hl_val]
    have hβu : β ^ (p ^ n) = 1 := by
      dsimp only [β]
      rw [mul_pow, inv_pow, hshift_pow, _root_.mul_inv_cancel]
    have hval := congrArg Units.val hβu
    simpa [Units.val_pow_eq_pow_val] using hval
  obtain ⟨i_nat, hi_lt, hi_root⟩ := (sys.isPrimitiveRoot n).eq_pow_of_pow_eq_one hβ_pow
  let i : ZMod (p ^ n) := (i_nat : ZMod (p ^ n))
  have hi_val : i.val = i_nat := ZMod.val_natCast_of_lt hi_lt
  have hpole_eq : torsionPole sys hp γ n i l = α := by
    have hroot_u : (sys.rootUnit hp1 n) ^ i.val = β :=
      Units.ext (by simpa [hi_val] using hi_root)
    rw [torsionPole, hroot_u]
    dsimp only [β]
    exact inv_mul_cancel_right _ _
  have hi_prim : IsPrimitiveLevelIndex p n i := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · left
      refine ⟨hn0, ?_⟩
      have hlt : i.val < p ^ n := ZMod.val_lt i
      have hp0 : p ^ n = 1 := by rw [hn0, pow_zero]
      omega
    · right
      refine ⟨hn_pos, fun hdvd ↦ ?_⟩
      obtain ⟨q, hq⟩ := hdvd
      let m := n - 1
      have hn_eq : n = m + 1 := by omega
      apply Nat.find_min hex_pow (show m < n by omega)
      have hsub : α ^ (p ^ m) =
          cyclePow (τ := τ) γ (l - (n : ZMod (cycleLength τ)) + (m : ZMod (cycleLength τ))) := by
        rw [← hpole_eq, torsionPole, mul_pow]
        have hroot_m : ((sys.rootUnit hp1 n) ^ i.val) ^ (p ^ m) = 1 := by
          have hpn_u : (sys.rootUnit hp1 n) ^ (p ^ n) = 1 :=
            Units.ext (by simp)
          calc ((sys.rootUnit hp1 n) ^ i.val) ^ (p ^ m)
              = (sys.rootUnit hp1 n) ^ (p * q * p ^ m) := by rw [hq, ← pow_mul]
            _ = ((sys.rootUnit hp1 n) ^ (p ^ n)) ^ q := by
                  rw [← pow_mul]
                  congr 1
                  rw [hn_eq, pow_succ']
                  ring
            _ = 1 := by rw [hpn_u, one_pow]
        have hmem_s := cyclePow_mem_mahlerCycle hγ (l - (n : ZMod (cycleLength τ)))
        rw [hroot_m, one_mul, ← cyclePow_natCast hmem_s m, cyclePow_add hγ]
      rw [hsub]
      exact cyclePow_mem_mahlerCycle hγ _
  refine ⟨n, i, l, hi_prim, hpole_eq, fun n' i' l' hi' hpole' ↦ ?_⟩
  have hle1 : n ≤ n' :=
    min_pow_mem_mahlerCycle_torsionPole sys hp hγ hi_prim l (hpole_eq.trans hpole'.symm ▸
      (torsionPole_pow_prime_pow sys hp hγ n' i' l' ▸ cyclePow_mem_mahlerCycle hγ l'))
  have hle2 : n' ≤ n :=
    min_pow_mem_mahlerCycle_torsionPole sys hp hγ hi' l' (hpole'.trans hpole_eq.symm ▸
      (torsionPole_pow_prime_pow sys hp hγ n i l ▸ cyclePow_mem_mahlerCycle hγ l))
  have hnn : n' = n := le_antisymm hle2 hle1
  subst hnn
  refine ⟨rfl, ?_⟩
  have hcyc_eq : cyclePow (τ := τ) γ l' = cyclePow (τ := τ) γ l := by
    rw [← torsionPole_pow_prime_pow sys hp hγ n i' l',
      ← torsionPole_pow_prime_pow sys hp hγ n i l, hpole', hpole_eq]
  have hl_eq' : l' = l :=
    (cyclePow_bijective hγ).1 (Subtype.ext hcyc_eq)
  subst hl_eq'
  refine ⟨?_, rfl⟩
  have hroot_eq : (sys.rootUnit hp1 n) ^ i'.val = (sys.rootUnit hp1 n) ^ i.val := by
    have hmul := hpole'.trans hpole_eq.symm
    rw [torsionPole, torsionPole] at hmul
    exact mul_right_cancel hmul
  have hroot_val : (sys.root n) ^ i'.val = (sys.root n) ^ i.val := by
    have hval := congrArg Units.val hroot_eq
    simpa [Units.val_pow_eq_pow_val] using hval
  have hinj := (sys.isPrimitiveRoot n).injOn_pow
    (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt i')))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt i))) hroot_val
  exact ZMod.val_injective (p ^ n) hinj

/-- The finite set of level-`n` poles `{ζ_{p^n}^i γ^{p^{ℓ - n}} | IsPrimitiveLevelIndex p n i,
ℓ ∈ ZMod e}` in a torsion Mahler tree `τ`. -/
@[expose] noncomputable def torsionLevelFinset {K : Type*} [Field K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (n : ℕ) :
    Finset Kˣ := by
  classical
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
  have : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  exact ((Finset.univ.filter (IsPrimitiveLevelIndex p n)) ×ˢ
    (Finset.univ : Finset (ZMod (cycleLength τ)))).image
      (fun p₀ ↦ torsionPole sys hp γ n p₀.1 p₀.2)

lemma mem_torsionLevelFinset_iff {K : Type*} [Field K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (n : ℕ) (α : Kˣ) :
    α ∈ torsionLevelFinset sys hp hγ n ↔
      ∃ (i : ZMod (p ^ n)) (l : ZMod (cycleLength τ)),
        IsPrimitiveLevelIndex p n i ∧ torsionPole sys hp γ n i l = α := by
  classical
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
  have : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  simp [torsionLevelFinset]

lemma torsionPole_mem_torsionLevelFinset {K : Type*} [Field K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    {n : ℕ} {i : ZMod (p ^ n)} (hi : IsPrimitiveLevelIndex p n i)
    (l : ZMod (cycleLength τ)) :
    torsionPole sys hp γ n i l ∈ torsionLevelFinset sys hp hγ n :=
  (mem_torsionLevelFinset_iff sys hp hγ n _).mpr ⟨i, l, hi, rfl⟩

end TorsionRootRepresentation

section TorsionHeightAndExpansion

lemma exists_pow_prime_pow_mem_mahlerCycle_of_singSupp {K : Type*} [Field K]
    {p : ℕ} (hp : 2 ≤ p) {τ : MahlerTree K p (by omega)} (htor : IsTorsionTree τ)
    (f : RatFunc K) :
    ∃ h : ℕ, ∀ α ∈ singSupp (by omega) f τ, α ^ (p ^ h) ∈ mahlerCycle τ := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hex : ∀ α : singSupp hp1 f τ, ∃ k : ℕ, (α : Kˣ) ^ (p ^ k) ∈ mahlerCycle τ := by
    rintro ⟨α, hα⟩
    have htree : mahlerTreeOf p hp1 α = τ := ((mem_singSupp_iff hp1 f τ α).mp hα).2
    have hfin : IsOfFinOrder α := htor α htree
    obtain ⟨k, hcop⟩ := exists_pow_prime_pow_coprime_orderOf hp hfin
    refine ⟨k, mem_mahlerCycle_iff_orderOf.mpr ⟨?_, ?_, hcop⟩⟩
    · rw [mahlerTreeOf_pow_prime_pow, htree]
    · exact (isOfFinOrder_pow_prime_pow_iff hp1 α k).mpr hfin
  choose k_of hk_of using hex
  let H : ℕ := (singSupp hp1 f τ).attach.sup k_of
  refine ⟨H, fun α hα ↦ ?_⟩
  have hle : k_of ⟨α, hα⟩ ≤ H := Finset.le_sup (Finset.mem_attach _ ⟨α, hα⟩)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, pow_add, pow_mul]
  exact (pow_prime_pow_mem_mahlerCycle (hk_of ⟨α, hα⟩) d).1

/-- **Definition `defn:height` (torsion case)**: for a torsion Mahler tree `τ` in `supp(f)`,
the torsion height `h(f, τ)` is the smallest `h : ℕ` such that `α ^ (p ^ h) ∈ 𝒞(τ)` for every
`α ∈ sing(f, τ)` (and `0` otherwise). -/
noncomputable def torsionHeight {K : Type*} [Field K] {p : ℕ} (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) : ℕ := by
  classical
  exact if h : IsTorsionTree τ ∧ some τ ∈ mahlerSupp (Nat.le_of_succ_le hp) f then
    Nat.find (exists_pow_prime_pow_mem_mahlerCycle_of_singSupp hp h.1 f)
  else 0

lemma torsionHeight_of_not_cond {K : Type*} [Field K] {p : ℕ} (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega))
    (h : ¬ (IsTorsionTree τ ∧ some τ ∈ mahlerSupp (by omega) f)) :
    torsionHeight hp f τ = 0 := by
  classical
  dsimp only [torsionHeight]
  exact dite_eq_right h

/-- Specification of `torsionHeight`: for `IsTorsionTree τ` and `some τ ∈ mahlerSupp _ f`,
`torsionHeight hp f τ` is the minimal `h : ℕ` with `∀ α ∈ singSupp _ f τ, α ^ (p ^ h) ∈ 𝒞(τ)`. -/
theorem torsionHeight_spec {K : Type*} [Field K] {p : ℕ} (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)}
    (htor : IsTorsionTree τ) (hsupp : some τ ∈ mahlerSupp (by omega) f) :
    (∀ α ∈ singSupp (by omega) f τ, α ^ (p ^ torsionHeight hp f τ) ∈ mahlerCycle τ) ∧
      ∀ h' < torsionHeight hp f τ,
        ¬ ∀ α ∈ singSupp (by omega) f τ, α ^ (p ^ h') ∈ mahlerCycle τ := by
  classical
  have heq : torsionHeight hp f τ =
      Nat.find (exists_pow_prime_pow_mem_mahlerCycle_of_singSupp hp htor f) := by
    dsimp only [torsionHeight]
    exact dite_eq_left ⟨htor, hsupp⟩
  rw [heq]
  exact ⟨Nat.find_spec (exists_pow_prime_pow_mem_mahlerCycle_of_singSupp hp htor f),
    fun h' hh' ↦ Nat.find_min (exists_pow_prime_pow_mem_mahlerCycle_of_singSupp hp htor f) hh'⟩

/-- `torsionHeight hp f τ = 0` iff every pole of `f` in `τ` already lies in `𝒞(τ)`. -/
theorem torsionHeight_eq_zero_iff {K : Type*} [Field K] {p : ℕ} (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)}
    (htor : IsTorsionTree τ) (hsupp : some τ ∈ mahlerSupp (by omega) f) :
    torsionHeight hp f τ = 0 ↔ ∀ α ∈ singSupp (by omega) f τ, α ∈ mahlerCycle τ := by
  obtain ⟨hmem, hmin⟩ := torsionHeight_spec hp f htor hsupp
  constructor
  · intro h0 α hα
    have h1 := hmem α hα
    rwa [h0, pow_zero, pow_one] at h1
  · intro hall
    by_contra hne
    apply hmin 0 (by omega)
    intro α hα
    rw [pow_zero, pow_one]
    exact hall α hα

/-- If `α ∈ singSupp _ f τ` satisfies `α ^ (p ^ r) ∉ 𝒞(τ)`, then `r < torsionHeight hp f τ`. -/
lemma lt_torsionHeight_of_notMem_mahlerCycle {K : Type*} [Field K] {p : ℕ} (hp : 2 ≤ p)
    {f : RatFunc K} {τ : MahlerTree K p (by omega)} (htor : IsTorsionTree τ)
    {α : Kˣ} (hα : α ∈ singSupp (by omega) f τ) {r : ℕ}
    (hnot : α ^ (p ^ r) ∉ mahlerCycle τ) :
    r < torsionHeight hp f τ := by
  have hsupp : some τ ∈ mahlerSupp _ f :=
    (mem_mahlerSupp_some_iff _ f τ).mpr ⟨α, hα⟩
  obtain ⟨hmem, _⟩ := torsionHeight_spec hp f htor hsupp
  by_contra hle
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show torsionHeight hp f τ ≤ r by omega)
  apply hnot
  rw [hd, pow_add, pow_mul]
  exact (pow_prime_pow_mem_mahlerCycle (hmem α hα) d).1

/-- The maximal pole order `m = sup_{α ∈ sing(f, τ)} ord_α(f)` of `f` in a Mahler tree `τ`. -/
@[expose] noncomputable def torsionMaxOrder {K : Type*} [Field K] {p : ℕ} (_hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) : ℕ :=
  (singSupp (by omega) f τ).sup (poleOrder f)

lemma torsionMaxOrder_def {K : Type*} [Field K] {p : ℕ} (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    torsionMaxOrder hp f τ = (singSupp (by omega) f τ).sup (poleOrder f) := rfl

lemma poleOrder_le_torsionMaxOrder {K : Type*} [Field K] {p : ℕ} (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) {α : Kˣ}
    (hα : α ∈ singSupp (by omega) f τ) :
    poleOrder f α ≤ torsionMaxOrder hp f τ := Finset.le_sup hα

lemma one_le_torsionMaxOrder {K : Type*} [Field K] {p : ℕ} (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)}
    (hsupp : some τ ∈ mahlerSupp (by omega) f) :
    1 ≤ torsionMaxOrder hp f τ := by
  obtain ⟨α, hα⟩ := (mem_mahlerSupp_some_iff (by omega) f τ).mp hsupp
  exact le_trans ((poleOrder_pos_iff f α).mpr ((mem_singSupp_iff (by omega) f τ α).mp hα).1)
    (poleOrder_le_torsionMaxOrder hp f τ hα)

/-- The partial fraction coefficient `d_γ(k, n, i, ℓ)` of `(x - ζ_{p^n}^i γ^{p^{ℓ - n}})^{-k}`
in `f_τ` (`lem:torsion-expansion`). -/
@[expose] noncomputable def torsionCoeff {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p) (f : RatFunc K)
    (τ : MahlerTree K p (by omega)) (γ : Kˣ) (k n : ℕ) (i : ZMod (p ^ n))
    (l : ZMod (cycleLength τ)) : K :=
  pfCoeff f (torsionPole sys hp γ n i l) k

lemma torsionCoeff_def {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p) (f : RatFunc K)
    (τ : MahlerTree K p (by omega)) (γ : Kˣ) (k n : ℕ) (i : ZMod (p ^ n))
    (l : ZMod (cycleLength τ)) :
    torsionCoeff sys hp f τ γ k n i l = pfCoeff f (torsionPole sys hp γ n i l) k := rfl

@[simp]
lemma torsionCoeff_zero_order {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p) (f : RatFunc K)
    (τ : MahlerTree K p (by omega)) (γ : Kˣ) (n : ℕ) (i : ZMod (p ^ n))
    (l : ZMod (cycleLength τ)) :
    torsionCoeff sys hp f τ γ 0 n i l = 0 := pfCoeff_zero_order _

lemma torsionCoeff_eq_zero_of_torsionMaxOrder_lt {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p) (f : RatFunc K)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    {k : ℕ} (hk : torsionMaxOrder hp f τ < k) (n : ℕ) (i : ZMod (p ^ n))
    (l : ZMod (cycleLength τ)) :
    torsionCoeff sys hp f τ γ k n i l = 0 := by
  by_cases hpole : torsionPole sys hp γ n i l ∈ poleSet f
  · have hsing : torsionPole sys hp γ n i l ∈ singSupp (by omega) f τ :=
      (mem_singSupp_iff (by omega) f τ _).mpr ⟨hpole, mahlerTreeOf_torsionPole sys hp hγ n i l⟩
    have hord := poleOrder_le_torsionMaxOrder hp f τ hsing
    exact pfCoeff_eq_zero_of_poleOrder_lt (by omega)
  · exact pfCoeff_eq_zero_of_notMem_poleSet hpole k

lemma torsionCoeff_eq_zero_of_torsionHeight_lt {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p) (f : RatFunc K)
    {τ : MahlerTree K p (by omega)} (htor : IsTorsionTree τ)
    (hsupp : some τ ∈ mahlerSupp (by omega) f) {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (k : ℕ) {n : ℕ} (hn : torsionHeight hp f τ < n) {i : ZMod (p ^ n)}
    (hi : IsPrimitiveLevelIndex p n i) (l : ZMod (cycleLength τ)) :
    torsionCoeff sys hp f τ γ k n i l = 0 := by
  by_cases hpole : torsionPole sys hp γ n i l ∈ poleSet f
  · exfalso
    have hsing : torsionPole sys hp γ n i l ∈ singSupp (by omega) f τ :=
      (mem_singSupp_iff (by omega) f τ _).mpr ⟨hpole, mahlerTreeOf_torsionPole sys hp hγ n i l⟩
    obtain ⟨hmem, _⟩ := torsionHeight_spec hp f htor hsupp
    have hle := min_pow_mem_mahlerCycle_torsionPole sys hp hγ hi l (hmem _ hsing)
    omega
  · exact pfCoeff_eq_zero_of_notMem_poleSet hpole k

/-- **Equation `eq:coefficients-torsion-expansion`**: shifting the base cycle element
`γ ↦ cyclePow γ j` shifts the cycle index `l ↦ l + j` in `torsionCoeff`. -/
theorem torsionCoeff_cyclePow {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p) (f : RatFunc K)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (j : ZMod (cycleLength τ)) (k n : ℕ) (i : ZMod (p ^ n))
    (l : ZMod (cycleLength τ)) :
    torsionCoeff sys hp f τ (cyclePow (τ := τ) γ j) k n i l =
      torsionCoeff sys hp f τ γ k n i (l + j) := by
  rw [torsionCoeff, torsionCoeff, torsionPole_cyclePow sys hp hγ]

private lemma torsionPole_eq_iff_of_same_level {K : Type*} [Field K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    {n : ℕ} {i₁ i₂ : ZMod (p ^ n)} (l₁ l₂ : ZMod (cycleLength τ)) :
    torsionPole sys hp γ n i₁ l₁ = torsionPole sys hp γ n i₂ l₂ ↔ i₁ = i₂ ∧ l₁ = l₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨hi, hl⟩ ↦ by rw [hi, hl]⟩
  have hne_pn : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
  have hne_e : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  have hl : l₁ = l₂ :=
    (cyclePow_bijective hγ).1 (Subtype.ext (by
      dsimp only
      rw [← torsionPole_pow_prime_pow sys hp hγ n i₁ l₁,
        ← torsionPole_pow_prime_pow sys hp hγ n i₂ l₂, heq]))
  subst hl
  have hroot_eq : (sys.rootUnit (by omega) n) ^ i₁.val = (sys.rootUnit (by omega) n) ^ i₂.val := by
    rw [torsionPole, torsionPole] at heq
    exact mul_right_cancel heq
  have hroot_val : (sys.root n) ^ i₁.val = (sys.root n) ^ i₂.val := by
    have hval := congrArg Units.val hroot_eq
    simpa [Units.val_pow_eq_pow_val] using hval
  have hinj := (sys.isPrimitiveRoot n).injOn_pow
    (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt i₁)))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt i₂))) hroot_val
  exact ⟨ZMod.val_injective (p ^ n) hinj, rfl⟩

private lemma torsionPole_sigma_eq_of_isPrimitiveLevelIndex {K : Type*} [Field K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    {n₁ n₂ : ℕ} {i₁ : ZMod (p ^ n₁)} {i₂ : ZMod (p ^ n₂)}
    {l₁ l₂ : ZMod (cycleLength τ)}
    (hi₁ : IsPrimitiveLevelIndex p n₁ i₁) (hi₂ : IsPrimitiveLevelIndex p n₂ i₂)
    (heq : torsionPole sys hp γ n₁ i₁ l₁ = torsionPole sys hp γ n₂ i₂ l₂) :
    (⟨n₁, (i₁, l₁)⟩ : (n : ℕ) × (ZMod (p ^ n) × ZMod (cycleLength τ))) = ⟨n₂, (i₂, l₂)⟩ := by
  have hle1 : n₁ ≤ n₂ := min_pow_mem_mahlerCycle_torsionPole sys hp hγ hi₁ l₁
    (heq ▸ torsionPole_pow_prime_pow sys hp hγ n₂ i₂ l₂ ▸ cyclePow_mem_mahlerCycle hγ l₂)
  have hle2 : n₂ ≤ n₁ := min_pow_mem_mahlerCycle_torsionPole sys hp hγ hi₂ l₂
    (heq.symm ▸ torsionPole_pow_prime_pow sys hp hγ n₁ i₁ l₁ ▸ cyclePow_mem_mahlerCycle hγ l₁)
  have hnn : n₁ = n₂ := le_antisymm hle1 hle2
  subst hnn
  obtain ⟨hi, hl⟩ := (torsionPole_eq_iff_of_same_level sys hp hγ l₁ l₂).mp heq
  subst hi hl
  rfl

private noncomputable def torsionIdxFinset {K : Type*} [Field K] {p : ℕ}
    (hp : 2 ≤ p) {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (H : ℕ) : Finset ((n : ℕ) × (ZMod (p ^ n) × ZMod (cycleLength τ))) := by
  classical
  have : ∀ n : ℕ, NeZero (p ^ n) := fun n ↦ ⟨pow_ne_zero n (by omega)⟩
  have : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  exact (Finset.range (H + 1)).sigma fun n ↦
    (Finset.univ.filter (IsPrimitiveLevelIndex p n)) ×ˢ
      (Finset.univ : Finset (ZMod (cycleLength τ)))

private lemma torsionPole_injOn_torsionIdxFinset {K : Type*} [Field K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (H : ℕ) :
    Set.InjOn (fun t : (n : ℕ) × (ZMod (p ^ n) × ZMod (cycleLength τ)) ↦
      torsionPole sys hp γ t.1 t.2.1 t.2.2) (torsionIdxFinset hp hγ H : Set _) := by
  classical
  have : ∀ n : ℕ, NeZero (p ^ n) := fun n ↦ ⟨pow_ne_zero n (by omega)⟩
  have : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  rintro ⟨n₁, i₁, l₁⟩ ht₁ ⟨n₂, i₂, l₂⟩ ht₂ heq
  rw [Finset.mem_coe] at ht₁ ht₂
  dsimp only [torsionIdxFinset] at ht₁ ht₂
  rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at ht₁ ht₂
  exact torsionPole_sigma_eq_of_isPrimitiveLevelIndex sys hp hγ ht₁.2.1.2 ht₂.2.1.2 heq

/-- **Lemma `lem:torsion-expansion` (`eq:torsion-expansion`)**: partial fraction decomposition
of `f_τ` for a torsion Mahler tree `τ ∈ supp(f)` relative to any `γ ∈ 𝒞(τ)`. -/
theorem treeProj_eq_sum_torsionPole {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p) (f : RatFunc K)
    {τ : MahlerTree K p (by omega)} (htor : IsTorsionTree τ)
    (hsupp : some τ ∈ mahlerSupp (by omega) f) {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) :
    let _ : ∀ n : ℕ, NeZero (p ^ n) := fun n ↦ ⟨pow_ne_zero n (by omega)⟩
    let _ : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
    treeProj (by omega) τ f =
      ∑ k ∈ Finset.Icc 1 (torsionMaxOrder hp f τ),
        ∑ n ∈ Finset.range (torsionHeight hp f τ + 1),
          ∑ i : ZMod (p ^ n) with IsPrimitiveLevelIndex p n i,
            ∑ l : ZMod (cycleLength τ),
              RatFunc.C (torsionCoeff sys hp f τ γ k n i l) *
                (RatFunc.X - RatFunc.C (torsionPole sys hp γ n i l : K))⁻¹ ^ k := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hne_pn : ∀ n : ℕ, NeZero (p ^ n) := fun n ↦ ⟨pow_ne_zero n (by omega)⟩
  have hne_e : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  dsimp only
  set m := torsionMaxOrder hp f τ
  set h := torsionHeight hp f τ
  have htree : treeProj hp1 τ f =
      ∑ k ∈ Finset.Icc 1 m, ∑ α ∈ singSupp hp1 f τ,
        RatFunc.C (pfCoeff f α k) * (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k := by
    rw [treeProj_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (poleOrder_le_torsionMaxOrder hp f τ hα))
      fun k _ hk ↦ ?_
    rw [Finset.mem_Icc, not_and_or] at hk
    rcases hk with hk1 | hk2
    · have hk0 : k = 0 := by omega
      subst hk0; simp
    · rw [pfCoeff_eq_zero_of_poleOrder_lt (by omega), map_zero, zero_mul]
  rw [htree]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let T := torsionIdxFinset hp hγ h
  let φ : (n : ℕ) × (ZMod (p ^ n) × ZMod (cycleLength τ)) → Kˣ :=
    fun t ↦ torsionPole sys hp γ t.1 t.2.1 t.2.2
  have hφ_inj := torsionPole_injOn_torsionIdxFinset sys hp hγ h
  have hsing_sub : singSupp hp1 f τ ⊆ T.image φ := by
    intro α hα
    obtain ⟨n, i, l, hi, hpole_eq, _⟩ :=
      exists_unique_torsionPole sys hp hγ ((mem_singSupp_iff hp1 f τ α).mp hα).2
    have hn_le : n ≤ h := min_pow_mem_mahlerCycle_torsionPole sys hp hγ hi l
      (hpole_eq.symm ▸ (torsionHeight_spec hp f htor hsupp).1 α hα)
    refine Finset.mem_image.mpr ⟨⟨n, i, l⟩, ?_, hpole_eq⟩
    dsimp only [T, torsionIdxFinset]
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter]
    exact ⟨Nat.lt_succ_of_le hn_le, ⟨Finset.mem_univ _, hi⟩, Finset.mem_univ _⟩
  have hsum_img :
      (∑ α ∈ singSupp hp1 f τ,
          RatFunc.C (pfCoeff f α k) * (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k) =
        ∑ α ∈ T.image φ,
          RatFunc.C (pfCoeff f α k) * (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k := by
    refine Finset.sum_subset hsing_sub fun α hα_img hα_not ↦ ?_
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hα_img
    have hnot_pole : φ t ∉ poleSet f := fun hpole ↦
      hα_not ((mem_singSupp_iff hp1 f τ (φ t)).mpr
        ⟨hpole, mahlerTreeOf_torsionPole sys hp hγ t.1 t.2.1 t.2.2⟩)
    rw [pfCoeff_eq_zero_of_notMem_poleSet hnot_pole k, map_zero, zero_mul]
  rw [hsum_img, Finset.sum_image hφ_inj]
  dsimp only [T, φ, torsionIdxFinset, torsionCoeff]
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_product _ _ _

/-- Uniqueness of coefficients in a torsion partial fraction expansion (`lem:torsion-expansion`). -/
theorem torsionCoeff_unique {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p) (f : RatFunc K)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    {M H : ℕ} {d : ℕ → (n : ℕ) → ZMod (p ^ n) → ZMod (cycleLength τ) → K}
    (hf :
      let _ : ∀ n : ℕ, NeZero (p ^ n) := fun n ↦ ⟨pow_ne_zero n (by omega)⟩
      let _ : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
      treeProj (by omega) τ f =
        ∑ k ∈ Finset.Icc 1 M,
          ∑ n ∈ Finset.range (H + 1),
            ∑ i : ZMod (p ^ n) with IsPrimitiveLevelIndex p n i,
              ∑ l : ZMod (cycleLength τ),
                RatFunc.C (d k n i l) *
                  (RatFunc.X - RatFunc.C (torsionPole sys hp γ n i l : K))⁻¹ ^ k)
    {k n : ℕ} (hk : k ∈ Finset.Icc 1 M) (hn : n ≤ H) {i : ZMod (p ^ n)}
    (hi : IsPrimitiveLevelIndex p n i) (l : ZMod (cycleLength τ)) :
    torsionCoeff sys hp f τ γ k n i l = d k n i l := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hne_pn : ∀ n' : ℕ, NeZero (p ^ n') := fun n' ↦ ⟨pow_ne_zero n' (by omega)⟩
  have hne_e : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  dsimp only at hf
  let T := torsionIdxFinset hp hγ H
  let φ : (n : ℕ) × (ZMod (p ^ n) × ZMod (cycleLength τ)) → Kˣ :=
    fun t ↦ torsionPole sys hp γ t.1 t.2.1 t.2.2
  have hφ_inj := torsionPole_injOn_torsionIdxFinset sys hp hγ H
  let c : Kˣ → ℕ → K := fun α k' ↦
    if ht : ∃ t ∈ T, φ t = α then d k' (Classical.choose ht).1 (Classical.choose ht).2.1
      (Classical.choose ht).2.2
    else 0
  have hc_φ : ∀ t ∈ T, ∀ k' : ℕ, c (φ t) k' = d k' t.1 t.2.1 t.2.2 := by
    intro t ht k'
    have hex : ∃ t' ∈ T, φ t' = φ t := ⟨t, ht, rfl⟩
    have h1 : c (φ t) k' = d k' (Classical.choose hex).1 (Classical.choose hex).2.1
        (Classical.choose hex).2.2 := dite_eq_left hex
    have heq_t : Classical.choose hex = t :=
      hφ_inj (Classical.choose_spec hex).1 ht (Classical.choose_spec hex).2
    rw [h1, heq_t]
  have htree_eq : treePart (treeProj hp1 τ f) =
      ∑ α ∈ T.image φ, ∑ k' ∈ Finset.Icc 1 M,
        RatFunc.C (c α k') * (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k' := by
    rw [treePart_of_isTreeRatFunc (isTreeRatFunc_treeProj hp1 τ f), hf]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.sum_image hφ_inj]
    dsimp only [T, φ, torsionIdxFinset]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n' hn' ↦ ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i' hi' ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
    have ht_mem : (⟨n', i', l'⟩ : (n : ℕ) × (ZMod (p ^ n) × ZMod (cycleLength τ))) ∈ T := by
      dsimp only [T, torsionIdxFinset]
      rw [Finset.mem_sigma, Finset.mem_product]
      exact ⟨hn', hi', Finset.mem_univ _⟩
    rw [hc_φ ⟨n', i', l'⟩ ht_mem k']
  have ht0 : (⟨n, i, l⟩ : (n : ℕ) × (ZMod (p ^ n) × ZMod (cycleLength τ))) ∈ T := by
    dsimp only [T, torsionIdxFinset]
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter]
    exact ⟨Nat.lt_succ_of_le hn, ⟨Finset.mem_univ _, hi⟩, Finset.mem_univ _⟩
  have huniq := pfCoeff_unique htree_eq (torsionPole sys hp γ n i l) k
  rw [pfCoeff_treeProj, ite_eq_left_iff.mpr
    (fun hnot ↦ absurd (mahlerTreeOf_torsionPole sys hp hγ n i l) hnot)] at huniq
  split_ifs at huniq with hcond
  · exact huniq.trans (hc_φ ⟨n, i, l⟩ ht0 k)
  · exact absurd ⟨Finset.mem_image_of_mem φ ht0, hk⟩ hcond

end TorsionHeightAndExpansion

section TorsionSigmaAction

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {p : ℕ}

omit [CharZero K] [IsAlgClosed K] in
private lemma sum_Icc_Icc_swap (m : ℕ) (F : ℕ → ℕ → RatFunc K) :
    (∑ s ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 s, F s k) =
      ∑ k ∈ Finset.Icc 1 m, ∑ s ∈ Finset.Icc k m, F s k := by
  have h1 :
      (∑ s ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 s, F s k) =
        ∑ s ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 m, if k ≤ s then F s k else 0 := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsm : s ≤ m := (Finset.mem_Icc.mp hs).2
    rw [← Finset.sum_filter]
    congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  have h2 :
      (∑ k ∈ Finset.Icc 1 m, ∑ s ∈ Finset.Icc k m, F s k) =
        ∑ k ∈ Finset.Icc 1 m, ∑ s ∈ Finset.Icc 1 m, if k ≤ s then F s k else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [← Finset.sum_filter]
    congr 1; ext s; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  rw [h1, h2, Finset.sum_comm]

omit [CharZero K] [IsAlgClosed K] in
private lemma torsionPole_zero_sub_one_pow_prime (sys : CompatibleRootsOfUnity K p)
    (hp : 2 ≤ p) {τ : MahlerTree K p _} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (l : ZMod (cycleLength τ)) :
    (torsionPole sys hp γ 0 0 (l - 1)) ^ p = torsionPole sys hp γ 0 0 l := by
  have hne_e : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  rw [torsionPole_zero_level sys hp γ, torsionPole_zero_level sys hp γ]
  calc (cyclePow (τ := τ) γ (l - 1)) ^ p
      = cyclePow (τ := τ) (cyclePow (τ := τ) γ (l - 1)) (1 : ℕ) := by
          rw [cyclePow_natCast (cyclePow_mem_mahlerCycle hγ (l - 1)) (1 : ℕ), pow_one]
    _ = cyclePow (τ := τ) γ ((l - 1) + ((1 : ℕ) : ZMod (cycleLength τ))) :=
          cyclePow_add hγ (l - 1) ((1 : ℕ) : ZMod (cycleLength τ))
    _ = cyclePow (τ := τ) γ l := by rw [Nat.cast_one, sub_add_cancel]

omit [CharZero K] [IsAlgClosed K] in
private lemma rootUnit_mul_torsionPole_zero_sub_one (sys : CompatibleRootsOfUnity K p)
    (hp : 2 ≤ p) {τ : MahlerTree K p _} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (l : ZMod (cycleLength τ)) {j : ℕ} (hj : j < p) :
    let _ : ∀ n : ℕ, NeZero (p ^ n) := fun n ↦ ⟨pow_ne_zero n (by omega)⟩
    (sys.rootUnit (by omega) 1) ^ j * torsionPole sys hp γ 0 0 (l - 1) =
      torsionPole sys hp γ 1 ((j : ℕ) : ZMod (p ^ 1)) l := by
  have hne_e : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  have _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 (by omega)⟩
  rw [torsionPole_zero_level sys hp γ, torsionPole]
  have hval : (((j : ℕ) : ZMod (p ^ 1))).val = j := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa using hj)]
  rw [hval]
  congr 2; push_cast; rfl

omit [IsAlgClosed K] in
/-- **Remark `rem:sigma-torsion` (`eq:sigma-torsion0`)**: action of the Mahler endomorphism `σ`
on a degree-`≤ m` partial fraction sum supported on the Mahler cycle `𝒞(τ)` (`n = 0` layer). -/
theorem mahlerOp_sum_torsion_zero_layer (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (m : ℕ)
    (d₀ : ℕ → ZMod (cycleLength τ) → K) :
    let _ : ∀ n : ℕ, NeZero (p ^ n) := fun n ↦ ⟨pow_ne_zero n (by omega)⟩
    let _ : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
    mahlerOp p (by omega)
        (∑ k ∈ Finset.Icc 1 m, ∑ l : ZMod (cycleLength τ),
          RatFunc.C (d₀ k l) *
            (RatFunc.X - RatFunc.C (torsionPole sys hp γ 0 0 l : K))⁻¹ ^ k) =
      (∑ k ∈ Finset.Icc 1 m, ∑ l : ZMod (cycleLength τ),
        RatFunc.C
          (∑ s ∈ Finset.Icc k m,
            mahlerCoeff p s k (torsionPole sys hp γ 0 0 l) * d₀ s (l + 1)) *
          (RatFunc.X - RatFunc.C (torsionPole sys hp γ 0 0 l : K))⁻¹ ^ k) +
      (∑ k ∈ Finset.Icc 1 m,
        ∑ i : ZMod (p ^ 1) with IsPrimitiveLevelIndex p 1 i,
          ∑ l : ZMod (cycleLength τ),
            RatFunc.C
              (∑ s ∈ Finset.Icc k m,
                mahlerCoeff p s k (torsionPole sys hp γ 1 i l) * d₀ s l) *
              (RatFunc.X - RatFunc.C (torsionPole sys hp γ 1 i l : K))⁻¹ ^ k) := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hne_pn : ∀ n : ℕ, NeZero (p ^ n) := fun n ↦ ⟨pow_ne_zero n (by omega)⟩
  have hne_e : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  dsimp only
  rw [map_sum]
  simp_rw [map_sum, map_mul, mahlerOp_C]
  have hstep :
      (∑ s ∈ Finset.Icc 1 m, ∑ l : ZMod (cycleLength τ),
        RatFunc.C (d₀ s l) *
          mahlerOp p hp1 ((RatFunc.X - RatFunc.C (torsionPole sys hp γ 0 0 l : K))⁻¹ ^ s)) =
      ∑ s ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 s,
        ((∑ l : ZMod (cycleLength τ),
            RatFunc.C (mahlerCoeff p s k (torsionPole sys hp γ 0 0 l) * d₀ s (l + 1)) *
              (RatFunc.X - RatFunc.C (torsionPole sys hp γ 0 0 l : K))⁻¹ ^ k) +
         (∑ i : ZMod (p ^ 1) with IsPrimitiveLevelIndex p 1 i,
            ∑ l : ZMod (cycleLength τ),
              RatFunc.C (mahlerCoeff p s k (torsionPole sys hp γ 1 i l) * d₀ s l) *
                (RatFunc.X - RatFunc.C (torsionPole sys hp γ 1 i l : K))⁻¹ ^ k)) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hinner : ∀ l : ZMod (cycleLength τ),
        RatFunc.C (d₀ s l) *
          mahlerOp p hp1 ((RatFunc.X - RatFunc.C (torsionPole sys hp γ 0 0 l : K))⁻¹ ^ s) =
        ∑ k ∈ Finset.Icc 1 s, ∑ j ∈ Finset.range p,
          RatFunc.C (mahlerCoeff p s k
              ((sys.rootUnit hp1 1) ^ j * torsionPole sys hp γ 0 0 (l - 1)) * d₀ s l) *
            (RatFunc.X - RatFunc.C
              (((sys.rootUnit hp1 1) ^ j * torsionPole sys hp γ 0 0 (l - 1) : Kˣ) : K))⁻¹ ^ k := by
      intro l
      rw [mahlerOp_inv_sub_pow_inv_eq hp sys hs1 (torsionPole_zero_sub_one_pow_prime sys hp hγ l),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, ← map_mul, mul_comm (d₀ s l)]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, CompatibleRootsOfUnity.coe_rootUnit]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrange_split : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    simp_rw [hrange_split, Finset.sum_insert (show (0 : ℕ) ∉ Finset.Icc 1 (p - 1) by simp)]
    rw [Finset.sum_add_distrib]
    congr 1
    · simp only [pow_zero, one_mul]
      have hshift := Equiv.sum_comp (Equiv.subRight (1 : ZMod (cycleLength τ)))
        (fun l : ZMod (cycleLength τ) ↦
          RatFunc.C (mahlerCoeff p s k (torsionPole sys hp γ 0 0 l) * d₀ s (l + 1)) *
            (RatFunc.X - RatFunc.C (torsionPole sys hp γ 0 0 l : K))⁻¹ ^ k)
      refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans hshift
      simp only [Equiv.subRight_apply, sub_add_cancel]
    · conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      let ψ : ℕ → ZMod (p ^ 1) := fun j ↦ (j : ZMod (p ^ 1))
      have hψ_val : ∀ j : ℕ, j < p → (ψ j).val = j := fun j hj ↦ by
        dsimp only [ψ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa using hj)]
      refine Finset.sum_bij' (fun j _ ↦ ψ j) (fun i _ ↦ i.val) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        have hjb := Finset.mem_Icc.mp hj
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (isPrimitiveLevelIndex_succ p 0 (ψ j)).mpr ?_⟩
        rw [hψ_val j (by omega)]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      · intro i hi
        have hndvd := (isPrimitiveLevelIndex_succ p 0 i).mp (Finset.mem_filter.mp hi).2
        have hlt : i.val < p := by simpa using ZMod.val_lt i
        have hpos : 1 ≤ i.val := by
          by_contra h0
          have hz : i.val = 0 := by omega
          exact hndvd (by rw [hz]; exact dvd_zero p)
        exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩
      · intro j hj; exact hψ_val j (by have := Finset.mem_Icc.mp hj; omega)
      · intro i _; exact ZMod.natCast_zmod_val i
      · intro j hj
        have hjb := Finset.mem_Icc.mp hj
        have hmul := rootUnit_mul_torsionPole_zero_sub_one sys hp hγ l (show j < p by omega)
        rw [hmul]
  rw [hstep]
  simp_rw [Finset.sum_add_distrib]
  rw [sum_Icc_Icc_swap, sum_Icc_Icc_swap]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [← map_mul, ← Finset.sum_mul]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [← map_mul, ← Finset.sum_mul]

private lemma val_lift_prime_pow (hp : 2 ≤ p) (n : ℕ) (i : ZMod (p ^ n)) {j : ℕ} (hj : j < p) :
    let _ : ∀ n' : ℕ, NeZero (p ^ n') := fun n' ↦ ⟨pow_ne_zero n' (by omega)⟩
    (((i.val + j * p ^ n : ℕ) : ZMod (p ^ (n + 1)))).val = i.val + j * p ^ n := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (by omega)⟩
  dsimp only
  have hsum_lt : i.val + j * p ^ n < p ^ (n + 1) := by
    calc i.val + j * p ^ n < p ^ n + j * p ^ n := Nat.add_lt_add_right (ZMod.val_lt i) _
      _ = (j + 1) * p ^ n := by ring
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ (by omega)
      _ = p ^ (n + 1) := (pow_succ' p n).symm
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt]

omit [CharZero K] [IsAlgClosed K] in
private lemma rootUnit_mul_torsionPole_lift (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (n : ℕ) (i : ZMod (p ^ n)) (l : ZMod (cycleLength τ)) {j : ℕ} (hj : j < p) :
    let _ : ∀ n' : ℕ, NeZero (p ^ n') := fun n' ↦ ⟨pow_ne_zero n' (by omega)⟩
    (sys.rootUnit (by omega) 1) ^ j *
        torsionPole sys hp γ (n + 1) ((i.val : ℕ) : ZMod (p ^ (n + 1))) l =
      torsionPole sys hp γ (n + 1) ((i.val + j * p ^ n : ℕ) : ZMod (p ^ (n + 1))) l := by
  have hp1 : 1 ≤ p := by omega
  have hne_pn : ∀ n' : ℕ, NeZero (p ^ n') := fun n' ↦ ⟨pow_ne_zero n' (by omega)⟩
  have hne_e : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  dsimp only
  have hval1 : (((i.val : ℕ) : ZMod (p ^ (n + 1)))).val = i.val := by
    have h0 := val_lift_prime_pow hp n i (j := 0) (by omega); simpa using h0
  have hval2 := val_lift_prime_pow hp n i hj
  have hroot_pn : (sys.rootUnit hp1 (n + 1)) ^ (p ^ n) = sys.rootUnit hp1 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, CompatibleRootsOfUnity.coe_rootUnit]
    have hsub : n + 1 - n = 1 := by omega
    simpa [hsub] using sys.pow_prime_pow (show n ≤ n + 1 by omega)
  rw [torsionPole, torsionPole, hval1, hval2, ← mul_assoc]
  congr 1
  rw [← hroot_pn, ← pow_mul, pow_add, mul_comm (p ^ n) j, mul_comm]

omit [CharZero K] [IsAlgClosed K] in
private lemma sum_primitive_level_succ_eq (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (F : ZMod (p ^ (n + 1)) → RatFunc K) :
    let _ : ∀ n' : ℕ, NeZero (p ^ n') := fun n' ↦ ⟨pow_ne_zero n' (by omega)⟩
    (∑ i : ZMod (p ^ n) with IsPrimitiveLevelIndex p n i,
      ∑ j ∈ Finset.range p, F ((i.val + j * p ^ n : ℕ) : ZMod (p ^ (n + 1)))) =
    ∑ i' : ZMod (p ^ (n + 1)) with IsPrimitiveLevelIndex p (n + 1) i', F i' := by
  classical
  have hne_pn : ∀ n' : ℕ, NeZero (p ^ n') := fun n' ↦ ⟨pow_ne_zero n' (by omega)⟩
  dsimp only
  let π := ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
  rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun (ij : ZMod (p ^ n) × ℕ) _ ↦ ((ij.1.val + ij.2 * p ^ n : ℕ) : ZMod (p ^ (n + 1))))
    (fun (i' : ZMod (p ^ (n + 1))) _ ↦ (π i', i'.val / p ^ n))
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ⟨i, j⟩ hij
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range] at hij ⊢
    have hval := val_lift_prime_pow hp n i hij.2
    rw [isPrimitiveLevelIndex_succ p n, hval]
    obtain ⟨n₀, rfl⟩ : ∃ n₀ : ℕ, n = n₀ + 1 := ⟨n - 1, by omega⟩
    have hp_dvd : p ∣ j * p ^ (n₀ + 1) :=
      dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) j
    rw [Nat.dvd_add_left hp_dvd]
    exact (isPrimitiveLevelIndex_succ p n₀ i).mp hij.1
  · intro i' hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_range] at hi' ⊢
    obtain ⟨n₀, rfl⟩ : ∃ n₀ : ℕ, n = n₀ + 1 := ⟨n - 1, by omega⟩
    have hndvd' : ¬ (p ∣ i'.val) := (isPrimitiveLevelIndex_succ p (n₀ + 1) i').mp hi'
    refine ⟨(isPrimitiveLevelIndex_succ p n₀ (π i')).mpr ?_, ?_⟩
    · rw [val_castHom_pow_succ hp (n₀ + 1) i']
      intro hdvd
      apply hndvd'
      rw [← Nat.mod_add_div i'.val (p ^ (n₀ + 1))]
      exact dvd_add hdvd (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)
    · rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) (n₀ + 1)), ← pow_succ']
      exact ZMod.val_lt i'
  · intro ⟨i, j⟩ hij
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range] at hij
    have hval := val_lift_prime_pow hp n i hij.2
    ext
    · apply ZMod.val_injective (p ^ n)
      rw [val_castHom_pow_succ hp n, hval, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (ZMod.val_lt i)]
    · dsimp only
      rw [hval, Nat.add_mul_div_right _ _ (pow_pos (by omega) n),
        Nat.div_eq_of_lt (ZMod.val_lt i), zero_add]
  · intro i' _
    apply ZMod.val_injective (p ^ (n + 1))
    rw [val_castHom_pow_succ hp n i']
    have hlt : i'.val % p ^ n + i'.val / p ^ n * p ^ n < p ^ (n + 1) := by
      rw [mul_comm (i'.val / p ^ n), Nat.mod_add_div]; exact ZMod.val_lt i'
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, mul_comm (i'.val / p ^ n), Nat.mod_add_div]

omit [IsAlgClosed K] in
/-- **Remark `rem:sigma-torsion` (`eq:sigma-torsion+`)**: for `1 ≤ n` and each `ℓ ∈ ZMod e`,
the Mahler endomorphism `σ` maps the `n`-th primitive layer cleanly onto the `(n + 1)`-st
primitive layer. -/
theorem mahlerOp_sum_torsion_succ_layer (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (m : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (l : ZMod (cycleLength τ))
    (dₙ : ℕ → ZMod (p ^ n) → K) :
    let _ : ∀ n' : ℕ, NeZero (p ^ n') := fun n' ↦ ⟨pow_ne_zero n' (by omega)⟩
    mahlerOp p (by omega)
        (∑ k ∈ Finset.Icc 1 m,
          ∑ i : ZMod (p ^ n) with IsPrimitiveLevelIndex p n i,
            RatFunc.C (dₙ k i) *
              (RatFunc.X - RatFunc.C (torsionPole sys hp γ n i l : K))⁻¹ ^ k) =
      ∑ k ∈ Finset.Icc 1 m,
        ∑ i' : ZMod (p ^ (n + 1)) with IsPrimitiveLevelIndex p (n + 1) i',
          RatFunc.C
            (∑ s ∈ Finset.Icc k m,
              mahlerCoeff p s k (torsionPole sys hp γ (n + 1) i' l) *
                dₙ s (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) i')) *
            (RatFunc.X - RatFunc.C (torsionPole sys hp γ (n + 1) i' l : K))⁻¹ ^ k := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hne_pn : ∀ n' : ℕ, NeZero (p ^ n') := fun n' ↦ ⟨pow_ne_zero n' (by omega)⟩
  dsimp only
  let π := ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
  rw [map_sum]
  simp_rw [map_sum, map_mul, mahlerOp_C]
  have hstep :
      (∑ s ∈ Finset.Icc 1 m,
        ∑ i : ZMod (p ^ n) with IsPrimitiveLevelIndex p n i,
          RatFunc.C (dₙ s i) *
            mahlerOp p hp1 ((RatFunc.X - RatFunc.C (torsionPole sys hp γ n i l : K))⁻¹ ^ s)) =
      ∑ s ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 s,
        ∑ i' : ZMod (p ^ (n + 1)) with IsPrimitiveLevelIndex p (n + 1) i',
          RatFunc.C (mahlerCoeff p s k (torsionPole sys hp γ (n + 1) i' l) * dₙ s (π i')) *
            (RatFunc.X - RatFunc.C (torsionPole sys hp γ (n + 1) i' l : K))⁻¹ ^ k := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hinner : ∀ i : ZMod (p ^ n),
        RatFunc.C (dₙ s i) *
          mahlerOp p hp1 ((RatFunc.X - RatFunc.C (torsionPole sys hp γ n i l : K))⁻¹ ^ s) =
        ∑ k ∈ Finset.Icc 1 s, ∑ j ∈ Finset.range p,
          RatFunc.C (mahlerCoeff p s k
              (torsionPole sys hp γ (n + 1) ((i.val + j * p ^ n : ℕ) : ZMod (p ^ (n + 1))) l) *
            dₙ s (π ((i.val + j * p ^ n : ℕ) : ZMod (p ^ (n + 1))))) *
            (RatFunc.X - RatFunc.C
              ((torsionPole sys hp γ (n + 1)
                ((i.val + j * p ^ n : ℕ) : ZMod (p ^ (n + 1))) l : Kˣ) : K))⁻¹ ^ k := by
      intro i
      let i₀ : ZMod (p ^ (n + 1)) := ((i.val : ℕ) : ZMod (p ^ (n + 1)))
      have hpow_i₀ : (torsionPole sys hp γ (n + 1) i₀ l) ^ p = torsionPole sys hp γ n i l := by
        rw [torsionPole_succ_pow_prime sys hp hγ n i₀ l]
        congr 1
        apply ZMod.val_injective (p ^ n)
        have h0 := val_lift_prime_pow hp n i (j := 0) (by omega)
        rw [val_castHom_pow_succ hp n i₀, show i₀.val = i.val by simpa [i₀] using h0,
          Nat.mod_eq_of_lt (ZMod.val_lt i)]
      rw [mahlerOp_inv_sub_pow_inv_eq hp sys hs1 hpow_i₀, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < p := Finset.mem_range.mp hj
      have hmul := rootUnit_mul_torsionPole_lift sys hp hγ n i l hj_lt
      have hval := val_lift_prime_pow hp n i hj_lt
      have hπ_eq : π ((i.val + j * p ^ n : ℕ) : ZMod (p ^ (n + 1))) = i := by
        apply ZMod.val_injective (p ^ n)
        rw [val_castHom_pow_succ hp n, hval, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (ZMod.val_lt i)]
      rw [hπ_eq, ← mul_assoc, ← map_mul, mul_comm (dₙ s i)]
      have hmul_val : (sys.root 1) ^ j * (torsionPole sys hp γ (n + 1) i₀ l : K) =
          (torsionPole sys hp γ (n + 1) ((i.val + j * p ^ n : ℕ) : ZMod (p ^ (n + 1))) l : K) := by
        have h := congrArg Units.val hmul
        simpa [i₀, Units.val_mul, Units.val_pow_eq_pow_val] using h
      rw [hmul_val]
      congr 2
      rw [hmul]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hbij := sum_primitive_level_succ_eq hp hn (fun i' ↦
      RatFunc.C (mahlerCoeff p s k (torsionPole sys hp γ (n + 1) i' l) * dₙ s (π i')) *
        (RatFunc.X - RatFunc.C (torsionPole sys hp γ (n + 1) i' l : K))⁻¹ ^ k)
    exact hbij
  rw [hstep, sum_Icc_Icc_swap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  simp_rw [← map_mul, ← Finset.sum_mul, ← map_sum]
  dsimp only [π]

end TorsionSigmaAction

section TorsionResidues

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {p : ℕ}

/-- The cycle-level inverse coefficients `c_γ(k, ℓ) = ℒ_γ^{(m)}(d_γ(·, 0, 0, ·))_{k, ℓ}`
(`eq:torsion-residue-coefficient-L`), extended by `0` outside `1 ≤ k ≤ m`. -/
@[expose] noncomputable def torsionCyclicInvCoeff (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (m k : ℕ) (l : ZMod (cycleLength τ)) : K :=
  if hk : 1 ≤ k ∧ k ≤ m then
    cyclicInvOp p hp hγ m
      (fun p₀ : Fin m × ZMod (cycleLength τ) ↦
        torsionCoeff sys hp f τ γ (p₀.1.1 + 1) 0 0 p₀.2)
      (⟨k - 1, by omega⟩, l)
  else 0

lemma torsionCyclicInvCoeff_def (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (m k : ℕ) (l : ZMod (cycleLength τ)) :
    torsionCyclicInvCoeff sys hp f τ hγ m k l =
      if hk : 1 ≤ k ∧ k ≤ m then
        cyclicInvOp p hp hγ m
          (fun p₀ : Fin m × ZMod (cycleLength τ) ↦
            torsionCoeff sys hp f τ γ (p₀.1.1 + 1) 0 0 p₀.2)
          (⟨k - 1, by omega⟩, l)
      else 0 :=
  rfl

lemma torsionCyclicInvCoeff_eq_zero_of_not_mem (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (m : ℕ) {k : ℕ} (hk : ¬ (1 ≤ k ∧ k ≤ m)) (l : ZMod (cycleLength τ)) :
    torsionCyclicInvCoeff sys hp f τ hγ m k l = 0 := by
  dsimp only [torsionCyclicInvCoeff]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hk

/-- Defining cyclic recurrence for `c_γ(k, ℓ)` (`eq:torsion-residue-coefficient-L`,
`eq:cyclic-coefficients`):
`c_γ(k, ℓ) - ∑_{s = k}^m V^s_k(γ^{p^ℓ}) c_γ(s, ℓ + 1) = d_γ(k, 0, 0, ℓ)` for `1 ≤ k ≤ m`. -/
theorem torsionCyclicInvCoeff_sub_sum_eq (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (l : ZMod (cycleLength τ)) :
    torsionCyclicInvCoeff sys hp f τ hγ m k l -
      ∑ s ∈ Finset.Icc k m,
        mahlerCoeff p s k (torsionPole sys hp γ 0 0 l) *
          torsionCyclicInvCoeff sys hp f τ hγ m s (l + 1) =
      torsionCoeff sys hp f τ γ k 0 0 l := by
  let d₀ : Fin m × ZMod (cycleLength τ) → K :=
    fun p₀ ↦ torsionCoeff sys hp f τ γ (p₀.1.1 + 1) 0 0 p₀.2
  have hrel := cyclicInvOp_apply_eq p hp hγ m d₀ ⟨k - 1, by omega⟩ l
  have hk_eq : k - 1 + 1 = k := by omega
  have hlhs : torsionCyclicInvCoeff sys hp f τ hγ m k l =
      cyclicInvOp p hp hγ m d₀ (⟨k - 1, by omega⟩, l) := by
    dsimp only [torsionCyclicInvCoeff]; exact dite_eq_left ⟨hk1, hkm⟩
  have hsum :
      (∑ s ∈ Finset.Icc k m,
        mahlerCoeff p s k (torsionPole sys hp γ 0 0 l) *
          torsionCyclicInvCoeff sys hp f τ hγ m s (l + 1)) =
      ∑ s ∈ Finset.filter (fun s : Fin m ↦ (k - 1) ≤ s.1) Finset.univ,
        mahlerCoeff p (s.1 + 1) (k - 1 + 1) (cyclePow (τ := τ) γ l) *
          cyclicInvOp p hp hγ m d₀ (s, l + 1) := by
    refine Finset.sum_bij'
      (fun (s : ℕ) (hs : s ∈ Finset.Icc k m) ↦
        (⟨s - 1, by have := (Finset.mem_Icc.mp hs).2; omega⟩ : Fin m))
      (fun (s : Fin m) _ ↦ s.1 + 1)
      (fun s hs ↦ by
        have := Finset.mem_Icc.mp hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega)
      (fun s hs ↦ by have := (Finset.mem_filter.mp hs).2; simp only [Finset.mem_Icc]; omega)
      (fun s hs ↦ by have := (Finset.mem_Icc.mp hs).1; dsimp only; omega)
      (fun s _ ↦ by ext; dsimp only; omega)
      fun s hs ↦ ?_
    have hsm := Finset.mem_Icc.mp hs
    have hc : torsionCyclicInvCoeff sys hp f τ hγ m s (l + 1) =
        cyclicInvOp p hp hγ m d₀ (⟨s - 1, by omega⟩, l + 1) := by
      dsimp only [torsionCyclicInvCoeff]; exact dite_eq_left ⟨by omega, hsm.2⟩
    rw [hc, show s - 1 + 1 = s by omega, hk_eq, torsionPole_zero_level sys hp γ 0 l]
  rw [hlhs, hsum, hrel]; dsimp only [d₀]; rw [hk_eq]

/-- Shift covariance of `torsionCyclicInvCoeff` under `γ ↦ cyclePow γ j`
(`rem:torsion-residue-independent`). -/
theorem torsionCyclicInvCoeff_cyclePow (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (j : ZMod (cycleLength τ)) (m k : ℕ) (l : ZMod (cycleLength τ)) :
    torsionCyclicInvCoeff sys hp f τ (cyclePow_mem_mahlerCycle hγ j) m k l =
      torsionCyclicInvCoeff sys hp f τ hγ m k (l + j) := by
  by_cases hk : 1 ≤ k ∧ k ≤ m
  · dsimp only [torsionCyclicInvCoeff]
    rw [dite_eq_left hk, dite_eq_left hk]
    let d₀ : Fin m × ZMod (cycleLength τ) → K :=
      fun p₀ ↦ torsionCoeff sys hp f τ γ (p₀.1.1 + 1) 0 0 p₀.2
    have hd_shift :
        (fun p₀ : Fin m × ZMod (cycleLength τ) ↦
          torsionCoeff sys hp f τ (cyclePow (τ := τ) γ j) (p₀.1.1 + 1) 0 0 p₀.2) =
        cycShift j d₀ := by
      ext ⟨r, l'⟩; exact torsionCoeff_cyclePow sys hp f hγ j (r.1 + 1) 0 0 l'
    rw [hd_shift, ← cycShift_cyclicInvOp p hp hγ m j d₀, cycShift_apply]
  · rw [torsionCyclicInvCoeff_eq_zero_of_not_mem _ _ _ _ _ _ hk,
      torsionCyclicInvCoeff_eq_zero_of_not_mem _ _ _ _ _ _ hk]

/-- Recursive lifted coefficients `\hat{d}_\gamma(k, n, i, \ell)`
(`eq:torsion-residue-coefficient0` and `eq:torsion-residue-coefficients`). -/
noncomputable def torsionHatCoeff (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (m : ℕ) : ℕ → (n : ℕ) → ZMod (p ^ n) → ZMod (cycleLength τ) → K
  | k, 0, _, l => torsionCyclicInvCoeff sys hp f τ hγ m k l
  | k, n + 1, i, l =>
    torsionCoeff sys hp f τ γ k (n + 1) i l +
      ∑ s ∈ Finset.Icc k m,
        mahlerCoeff p s k (torsionPole sys hp γ (n + 1) i l) *
          torsionHatCoeff sys hp f hγ m s n
            (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) i) l

@[simp]
lemma torsionHatCoeff_zero (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (m k : ℕ) (i : ZMod (p ^ 0)) (l : ZMod (cycleLength τ)) :
    torsionHatCoeff sys hp f hγ m k 0 i l = torsionCyclicInvCoeff sys hp f τ hγ m k l := by
  rw [torsionHatCoeff]

lemma torsionHatCoeff_succ (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (m k n : ℕ) (i : ZMod (p ^ (n + 1))) (l : ZMod (cycleLength τ)) :
    torsionHatCoeff sys hp f hγ m k (n + 1) i l =
      torsionCoeff sys hp f τ γ k (n + 1) i l +
        ∑ s ∈ Finset.Icc k m,
          mahlerCoeff p s k (torsionPole sys hp γ (n + 1) i l) *
            torsionHatCoeff sys hp f hγ m s n
              (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) i) l := by
  rw [torsionHatCoeff]

/-- Shift covariance of `\hat{d}_\gamma(k, n, i, \ell)` under `γ ↦ cyclePow γ j`
(`rem:torsion-residue-independent`). -/
theorem torsionHatCoeff_cyclePow (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (j : ZMod (cycleLength τ)) (m k n : ℕ) (i : ZMod (p ^ n)) (l : ZMod (cycleLength τ)) :
    torsionHatCoeff sys hp f (cyclePow_mem_mahlerCycle hγ j) m k n i l =
      torsionHatCoeff sys hp f hγ m k n i (l + j) := by
  induction n generalizing k with
  | zero => rw [torsionHatCoeff_zero, torsionHatCoeff_zero, torsionCyclicInvCoeff_cyclePow]
  | succ n ih =>
    rw [torsionHatCoeff_succ, torsionHatCoeff_succ, torsionCoeff_cyclePow sys hp f hγ j,
      torsionPole_cyclePow sys hp hγ j]
    congr 1; exact Finset.sum_congr rfl fun s _ ↦ by rw [ih s]

private lemma finset_sum_finsupp_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (g : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx => simp [Finset.sum_insert hx]

/-- **Definition `defn:torsion-residues`**: the Mahler discrete residue `dres(f, τ, k) ∈ Kˣ →₀ K`
of `f ∈ K(x)` at a torsion Mahler tree `τ ⊂ Kˣ_t` of degree `k ∈ ℕ`. -/
noncomputable def torsionResidue (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) (k : ℕ) : Kˣ →₀ K := by
  classical
  exact if hcond :
      IsTorsionTree τ ∧ some τ ∈ mahlerSupp (Nat.le_of_succ_le hp) f ∧
        1 ≤ k ∧ k ≤ torsionMaxOrder hp f τ then
    let _ : ∀ n : ℕ, NeZero (p ^ n) := fun n ↦ ⟨pow_ne_zero n (by omega)⟩
    let γ₀ := (nonempty_mahlerCycle_of_isTorsionTree hp hcond.1).some
    let hγ := (nonempty_mahlerCycle_of_isTorsionTree hp hcond.1).some_mem
    let _ : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
    let h := torsionHeight hp f τ
    let m := torsionMaxOrder hp f τ
    ∑ i : ZMod (p ^ h) with IsPrimitiveLevelIndex p h i,
      ∑ l : ZMod (cycleLength τ),
        Finsupp.single (torsionPole sys hp γ₀ h i l)
          (if h = 0 then torsionCoeff sys hp f τ γ₀ k 0 0 l
           else torsionHatCoeff sys hp f hγ m k h i l)
  else 0

lemma torsionResidue_eq_zero_of_not_cond (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) (k : ℕ)
    (hcond : ¬ (IsTorsionTree τ ∧ some τ ∈ mahlerSupp (by omega) f ∧
      1 ≤ k ∧ k ≤ torsionMaxOrder hp f τ)) :
    torsionResidue sys hp f τ k = 0 := by
  classical
  dsimp only [torsionResidue]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hcond

lemma torsionResidue_eq_zero_of_not_isTorsionTree (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} (htor : ¬ IsTorsionTree τ) (k : ℕ) :
    torsionResidue sys hp f τ k = 0 :=
  torsionResidue_eq_zero_of_not_cond sys hp f τ k fun h ↦ htor h.1

lemma torsionResidue_eq_zero_of_notMem_mahlerSupp (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)}
    (hsupp : some τ ∉ mahlerSupp (by omega) f) (k : ℕ) :
    torsionResidue sys hp f τ k = 0 :=
  torsionResidue_eq_zero_of_not_cond sys hp f τ k fun h ↦ hsupp h.2.1

lemma torsionResidue_eq_zero_of_torsionMaxOrder_lt (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) {k : ℕ}
    (hk : torsionMaxOrder hp f τ < k) :
    torsionResidue sys hp f τ k = 0 :=
  torsionResidue_eq_zero_of_not_cond sys hp f τ k fun h ↦ by omega

@[simp]
lemma torsionResidue_zero_order (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    torsionResidue sys hp f τ 0 = 0 :=
  torsionResidue_eq_zero_of_not_cond sys hp f τ 0 fun h ↦ by omega

/-- **Remark `rem:torsion-residue-independent`**: for any `γ ∈ 𝒞(τ)`, `torsionResidue` agrees
with the explicit sum built from `γ`. -/
theorem torsionResidue_eq_sum_of_mem_mahlerCycle (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    {k : ℕ} (hsupp : some τ ∈ mahlerSupp (by omega) f)
    (hk1 : 1 ≤ k) (hkm : k ≤ torsionMaxOrder hp f τ) :
    let _ : ∀ n : ℕ, NeZero (p ^ n) := fun n ↦ ⟨pow_ne_zero n (by omega)⟩
    let _ : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
    torsionResidue sys hp f τ k =
      ∑ i : ZMod (p ^ torsionHeight hp f τ) with
          IsPrimitiveLevelIndex p (torsionHeight hp f τ) i,
        ∑ l : ZMod (cycleLength τ),
          Finsupp.single (torsionPole sys hp γ (torsionHeight hp f τ) i l)
            (if torsionHeight hp f τ = 0 then torsionCoeff sys hp f τ γ k 0 0 l
             else torsionHatCoeff sys hp f hγ (torsionMaxOrder hp f τ) k
               (torsionHeight hp f τ) i l) := by
  classical
  have hne_pn : ∀ n : ℕ, NeZero (p ^ n) := fun n ↦ ⟨pow_ne_zero n (by omega)⟩
  have hne_e : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  dsimp only
  have htor : IsTorsionTree τ := by
    obtain ⟨htree, hfin, _⟩ := mem_mahlerCycle_iff_orderOf.mp hγ
    exact (isTorsionTree_iff_exists τ).mpr ⟨γ, htree, hfin⟩
  dsimp only [torsionResidue]
  rw [dite_eq_left ⟨htor, hsupp, hk1, hkm⟩]
  set γ₀ := (nonempty_mahlerCycle_of_isTorsionTree hp htor).some
  have hγ₀ : γ₀ ∈ mahlerCycle τ := (nonempty_mahlerCycle_of_isTorsionTree hp htor).some_mem
  obtain ⟨n₀, i₀, l₀, hi₀, hpole₀, _⟩ :=
    exists_unique_torsionPole sys hp hγ ((mem_mahlerCycle_iff_orderOf.mp hγ₀).1)
  have hn₀_zero : n₀ = 0 := by
    have hle := min_pow_mem_mahlerCycle_torsionPole sys hp hγ hi₀ l₀
      (r := 0) (by simpa [hpole₀] using hγ₀)
    omega
  subst hn₀_zero
  rw [torsionPole_zero_level sys hp γ i₀ l₀] at hpole₀
  have hγ₁ : cyclePow (τ := τ) γ l₀ ∈ mahlerCycle τ := hpole₀ ▸ hγ₀
  have hcongr_hat : ∀ {g₁ g₂ : Kˣ} (hg₁ : g₁ ∈ mahlerCycle τ) (hg₂ : g₂ ∈ mahlerCycle τ),
      g₁ = g₂ → ∀ i l,
        torsionHatCoeff sys hp f hg₁ (torsionMaxOrder hp f τ) k (torsionHeight hp f τ) i l =
          torsionHatCoeff sys hp f hg₂ (torsionMaxOrder hp f τ) k (torsionHeight hp f τ) i l := by
    rintro g₁ _ hg₁ hg₂ rfl _ _; rfl
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight l₀) (fun l : ZMod (cycleLength τ) ↦
    Finsupp.single (torsionPole sys hp γ (torsionHeight hp f τ) i l)
      (if torsionHeight hp f τ = 0 then torsionCoeff sys hp f τ γ k 0 0 l
       else torsionHatCoeff sys hp f hγ (torsionMaxOrder hp f τ) k
         (torsionHeight hp f τ) i l)))
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hpole_eq : torsionPole sys hp γ₀ (torsionHeight hp f τ) i l =
      torsionPole sys hp (cyclePow (τ := τ) γ l₀) (torsionHeight hp f τ) i l :=
    congrArg (fun g ↦ torsionPole sys hp g (torsionHeight hp f τ) i l) hpole₀.symm
  have hcoeff_eq : torsionCoeff sys hp f τ γ₀ k 0 0 l =
      torsionCoeff sys hp f τ (cyclePow (τ := τ) γ l₀) k 0 0 l :=
    congrArg (fun g ↦ torsionCoeff sys hp f τ g k 0 0 l) hpole₀.symm
  rw [hpole_eq, hcoeff_eq, hcongr_hat hγ₀ hγ₁ hpole₀.symm i l]
  simp only [torsionPole_cyclePow sys hp hγ l₀,
    torsionCoeff_cyclePow sys hp f hγ l₀, torsionHatCoeff_cyclePow sys hp f hγ l₀]
  rfl

/-- Evaluation of `dres(f, τ, k)` at `torsionPole sys hp γ (h(f, τ)) i l`
(`defn:torsion-residues`, covering both `h = 0` and `1 ≤ h`). -/
@[simp]
theorem torsionResidue_apply_torsionPole (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (hsupp : some τ ∈ mahlerSupp (by omega) f)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ torsionMaxOrder hp f τ)
    {i : ZMod (p ^ torsionHeight hp f τ)}
    (hi : IsPrimitiveLevelIndex p (torsionHeight hp f τ) i)
    (l : ZMod (cycleLength τ)) :
    torsionResidue sys hp f τ k (torsionPole sys hp γ (torsionHeight hp f τ) i l) =
      if torsionHeight hp f τ = 0 then torsionCoeff sys hp f τ γ k 0 0 l
      else torsionHatCoeff sys hp f hγ (torsionMaxOrder hp f τ) k
        (torsionHeight hp f τ) i l := by
  classical
  have hne_pn : ∀ n : ℕ, NeZero (p ^ n) := fun n ↦ ⟨pow_ne_zero n (by omega)⟩
  have hne_e : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  have hsum := torsionResidue_eq_sum_of_mem_mahlerCycle sys hp f hγ hsupp hk1 hkm
  dsimp only at hsum
  rw [hsum, finset_sum_finsupp_apply, Finset.sum_eq_single i]
  · rw [finset_sum_finsupp_apply, Finset.sum_eq_single l]
    · simp
    · intro l' _ hl'
      rw [Finsupp.single_apply, ite_eq_right_iff]
      exact fun hpole ↦ absurd ((torsionPole_eq_iff_of_same_level sys hp hγ l' l).mp hpole).2 hl'
    · intro hnot; exact absurd (Finset.mem_univ l) hnot
  · intro i' _ hii'
    rw [finset_sum_finsupp_apply]
    refine Finset.sum_eq_zero fun l' _ ↦ ?_
    rw [Finsupp.single_apply, ite_eq_right_iff]
    exact fun hpole ↦ absurd ((torsionPole_eq_iff_of_same_level sys hp hγ l' l).mp hpole).1 hii'
  · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hnot

lemma torsionResidue_support_subset (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
    (k : ℕ) :
    (torsionResidue sys hp f τ k).support ⊆
      torsionLevelFinset sys hp hγ (torsionHeight hp f τ) := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hne_pn : ∀ n : ℕ, NeZero (p ^ n) := fun n ↦ ⟨pow_ne_zero n (by omega)⟩
  have hne_e : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
  by_cases hcond : some τ ∈ mahlerSupp hp1 f ∧ 1 ≤ k ∧ k ≤ torsionMaxOrder hp f τ
  · have hsum := torsionResidue_eq_sum_of_mem_mahlerCycle sys hp f hγ hcond.1 hcond.2.1 hcond.2.2
    dsimp only at hsum
    intro α hα
    rw [hsum, Finsupp.mem_support_iff, finset_sum_finsupp_apply] at hα
    obtain ⟨i, hi, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    rw [finset_sum_finsupp_apply] at hi_ne
    obtain ⟨l, _, hl_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi_ne
    by_cases heq : torsionPole sys hp γ (torsionHeight hp f τ) i l = α
    · subst heq; exact torsionPole_mem_torsionLevelFinset sys hp hγ (Finset.mem_filter.mp hi).2 l
    · simp [heq] at hl_ne
  · rw [torsionResidue_eq_zero_of_not_cond sys hp f τ k (fun h ↦ hcond h.2), Finsupp.support_zero]
    exact Finset.empty_subset _

end TorsionResidues

attribute [nolint defsWithUnderscore]
  IsPrimitiveLevelIndex instDecidablePredIsPrimitiveLevelIndex torsionPole torsionLevelFinset
  torsionHeight torsionMaxOrder torsionCoeff torsionCyclicInvCoeff torsionHatCoeff torsionResidue

end Papers.arxiv_2202_09805
