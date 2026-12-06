module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Arreche, Yi Zhang, "Mahler
   discrete residues and summability for rational functions", arXiv:2202.09805 (v1),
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

/-!
# Mahler Discrete Residues at Non-Torsion Mahler Trees

Formalization of the non-torsion branch (`τ ⊄ Kˣ_t`) of Mahler discrete residues at Mahler trees,
including bouquets `β_h(γ)` and non-torsion height `h(f, τ)` (`lem:height`, `defn:height`),
non-torsion partial fraction expansions and anchor transformations (`lem:non-torsion-expansion`),
the `σ`-action on bouquet layers (`rem:sigma-non-torsion`), non-torsion Mahler discrete residues
`dres(f, τ, k)` and anchor independence (`defn:non-torsion-residues`,
`rem:non-torsion-residue-independent`), and the non-torsion Mahler reduction and summability
criterion (`prop:tree-residues`), proved under standard Lean axioms.

## Main declarations

* `bouquetPole` and `bouquet`: the bouquet `β_h(γ) = {ζ_{p^n}^i γ^{p^{h-n}} | 0 ≤ n ≤ h}` of
  height `h` anchored at `γ ∈ Kˣ`.
* `bouquetPole_injective_of_not_isOfFinOrder` and `exists_bouquet_subset_of_finite`: unique
  indexing and finite-subset containment in bouquets (`lem:height`).
* `nonTorsionHeight` and `nonTorsionAnchor`: the non-torsion height `h(f, τ)` (`defn:height`)
  and a minimal-height anchor `γ ∈ sing(f, τ)`.
* `nonTorsionMaxOrder`, `nonTorsionCoeff`, `treeProj_eq_sum_bouquet`,
  `exists_zmod_eq_of_subset_bouquet`, and `nonTorsionCoeff_shift`: partial fraction expansion of
  `f_τ` over `β_h(γ)` and anchor shift formula (`lem:non-torsion-expansion`).
* `mahlerOp_sum_bouquet_layer`: action of `σ` on a bouquet layer (`rem:sigma-non-torsion`).
* `nonTorsionHatCoeff`, `nonTorsionResidue`, and `nonTorsionResidue_apply_of_subset_bouquet`:
  non-torsion Mahler discrete residues `dres(f, τ, k)` and independence of anchor
  (`defn:non-torsion-residues`, `rem:non-torsion-residue-independent`).
* `nonTorsionTreeCert`, `nonTorsionTreeRem`, `treeProj_add_mahlerDelta_nonTorsionTreeCertStep`,
  `nonTorsionTreeRem_eq_sum_nonTorsionResidue`, `nonTorsionTreeRem_eq_zero_iff`, and
  `isMahlerSummable_treeProj_iff_of_not_isTorsionTree`: non-torsion Mahler reduction and
  complete obstruction to Mahler summability (`prop:tree-residues`).

## Source correspondence

* Section 4.2 (`arXiv:2202.09805v1`, `sec:tree-residues`): `lem:height`, `defn:height`.
* Section 4.2.1 (`arXiv:2202.09805v1`, `sec:non-torsion-residues`):
  `lem:non-torsion-expansion`, `eq:non-torsion-expansion`, `eq:non-torsion-coefficients`,
  `rem:sigma-non-torsion`, `eq:sigma-non-torsion`, `defn:non-torsion-residues`,
  `eq:non-torsion-residue-coefficients`, `rem:non-torsion-residue-independent`.
* Section 4.3 (`arXiv:2202.09805v1`, `sec:proof`, non-torsion branch):
  `eq:residues-induction1`, `eq:last-f-bar`, `rem:tree-remainder`, `prop:tree-residues`.
-/

public section

namespace Papers.arxiv_2202_09805

open Polynomial RatFunc

section BouquetsAndHeight

variable {K : Type*} [Field K]

/-- For a non-torsion unit `γ ∈ Kˣ` and `2 ≤ p`, the map `a ↦ γ ^ (p ^ a)` is injective. -/
private lemma pow_prime_pow_injective_of_not_isOfFinOrder {p : ℕ} (hp : 2 ≤ p) {γ : Kˣ}
    (hγ : ¬ IsOfFinOrder γ) {a b : ℕ} (hab : γ ^ (p ^ a) = γ ^ (p ^ b)) :
    a = b := by
  by_contra hne
  wlog hlt : a < b generalizing a b with H
  · exact H hab.symm (Ne.symm hne) (by omega)
  have hpa_lt_pb : p ^ a < p ^ b := Nat.pow_lt_pow_right (by omega) hlt
  have hpos : 0 < p ^ b - p ^ a := by omega
  have hpow1 : γ ^ (p ^ b - p ^ a) = 1 := by
    have hmul : γ ^ (p ^ b - p ^ a) * γ ^ (p ^ a) = 1 * γ ^ (p ^ a) := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hpa_lt_pb), one_mul, hab]
    exact mul_right_cancel hmul
  exact hγ (isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ b - p ^ a, hpos, hpow1⟩)

/-- The `(n, i)`-th pole `ζ_{p^n}^i * γ^{p^{h - n}}` in the height-`h` bouquet anchored at
`γ ∈ Kˣ` (`lem:height`). -/
@[expose] noncomputable def bouquetPole {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (γ : Kˣ) (h n : ℕ) (i : ZMod (p ^ n)) : Kˣ :=
  (sys.rootUnit (by omega) n) ^ i.val * γ ^ (p ^ (h - n))

lemma bouquetPole_def {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (γ : Kˣ) (h n : ℕ) (i : ZMod (p ^ n)) :
    bouquetPole sys hp γ h n i = (sys.rootUnit (by omega) n) ^ i.val * γ ^ (p ^ (h - n)) :=
  rfl

lemma bouquetPole_natCast {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (γ : Kˣ) (h n a : ℕ) :
    bouquetPole sys hp γ h n (a : ZMod (p ^ n)) =
      (sys.rootUnit (by omega) n) ^ a * γ ^ (p ^ (h - n)) := by
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
  have hζpow : (sys.rootUnit (by omega) n) ^ (p ^ n) = 1 :=
    Units.ext (by simp)
  rw [bouquetPole, ZMod.val_natCast]
  congr 1
  conv_rhs => rw [← Nat.mod_add_div a (p ^ n), pow_add, pow_mul, hζpow, one_pow, mul_one]

/-- Raising `bouquetPole sys hp γ h n i` to `p ^ n` yields `γ ^ (p ^ h)` when `n ≤ h`. -/
lemma bouquetPole_pow_prime_pow_self {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (γ : Kˣ) {h n : ℕ} (hn : n ≤ h) (i : ZMod (p ^ n)) :
    (bouquetPole sys hp γ h n i) ^ (p ^ n) = γ ^ (p ^ h) := by
  have hζpow : (sys.rootUnit (by omega) n) ^ (p ^ n) = 1 :=
    Units.ext (by simp)
  rw [bouquetPole, mul_pow, ← pow_mul, mul_comm i.val (p ^ n), pow_mul, hζpow, one_pow,
    one_mul, ← pow_mul, ← pow_add, Nat.sub_add_cancel hn]

/-- Raising `bouquetPole sys hp γ h n i` to `p ^ h` yields `γ ^ (p ^ (h + (h - n)))`
when `n ≤ h`. -/
lemma bouquetPole_pow_prime_pow_height {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (γ : Kˣ) {h n : ℕ} (hn : n ≤ h) (i : ZMod (p ^ n)) :
    (bouquetPole sys hp γ h n i) ^ (p ^ h) = γ ^ (p ^ (h + (h - n))) := by
  calc (bouquetPole sys hp γ h n i) ^ (p ^ h)
      = ((bouquetPole sys hp γ h n i) ^ (p ^ n)) ^ (p ^ (h - n)) := by
          rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hn]
    _ = (γ ^ (p ^ h)) ^ (p ^ (h - n)) := by
          rw [bouquetPole_pow_prime_pow_self sys hp γ hn i]
    _ = γ ^ (p ^ (h + (h - n))) := by rw [← pow_mul, ← pow_add]

/-- Every bouquet pole anchored at `γ` lies in the same Mahler tree as `γ`. -/
lemma mahlerTreeOf_bouquetPole {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (γ : Kˣ) {h n : ℕ} (hn : n ≤ h) (i : ZMod (p ^ n)) :
    mahlerTreeOf p (by omega) (bouquetPole sys hp γ h n i) = mahlerTreeOf p (by omega) γ :=
  (mahlerTreeOf_eq_iff p (by omega) _ _).mpr
    ⟨n, h, bouquetPole_pow_prime_pow_self sys hp γ hn i⟩

/-- Raising a level-`(n + 1)` bouquet pole to `p` projects the index `i : ZMod (p ^ (n + 1))`
to `ZMod (p ^ n)` when `n < h`. -/
lemma bouquetPole_succ_pow_prime {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (γ : Kˣ) {h n : ℕ} (hn : n < h) (i : ZMod (p ^ (n + 1))) :
    (bouquetPole sys hp γ h (n + 1) i) ^ p =
      bouquetPole sys hp γ h n
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) i) := by
  let _ : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (by omega)⟩
  have hζ_succ : (sys.rootUnit (by omega) (n + 1)) ^ p = sys.rootUnit (by omega) n :=
    Units.ext (by simp)
  have hexp : p ^ (h - (n + 1)) * p = p ^ (h - n) := by
    rw [← pow_succ]
    congr 1
    omega
  have hcast :
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) i =
        (i.val : ZMod (p ^ n)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val i]
    rw [map_natCast]
  conv_rhs => rw [hcast, bouquetPole_natCast]
  rw [bouquetPole, mul_pow, ← pow_mul, mul_comm i.val p, pow_mul, hζ_succ, ← pow_mul, hexp]

/-- Shifting the anchor `γ` by `ζ_{p^h}^j` shifts the bouquet index by `π^h_n(j)`. -/
lemma bouquetPole_shift {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (γ : Kˣ) {h n : ℕ} (hn : n ≤ h) (j : ZMod (p ^ h)) (i : ZMod (p ^ n)) :
    bouquetPole sys hp ((sys.rootUnit (by omega) h) ^ j.val * γ) h n i =
      bouquetPole sys hp γ h n (i + ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ n)) j) := by
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
  let _ : NeZero (p ^ h) := ⟨pow_ne_zero h (by omega)⟩
  have hζ_compat : (sys.rootUnit (by omega) h) ^ (p ^ (h - n)) = sys.rootUnit (by omega) n := by
    apply Units.ext
    simpa [Nat.sub_sub_self hn] using sys.pow_prime_pow (l := h - n) (n := h) (Nat.sub_le h n)
  have hcast :
      i + ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ n)) j =
        ((i.val + j.val : ℕ) : ZMod (p ^ n)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val j]
    rw [map_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
  conv_rhs => rw [hcast, bouquetPole_natCast]
  rw [bouquetPole, mul_pow, ← pow_mul, mul_comm j.val _, pow_mul, hζ_compat, pow_add, mul_assoc]

/-- The bouquet `β_h(γ) = {ζ_{p^n}^i * γ^{p^{h - n}} | 0 ≤ n ≤ h, i ∈ ZMod (p ^ n)}` of height `h`
anchored at `γ ∈ Kˣ` (`lem:height`). -/
noncomputable def bouquet {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (γ : Kˣ) (h : ℕ) : Finset Kˣ :=
  Finset.univ.biUnion (fun n : Fin (h + 1) ↦
    let _ : NeZero (p ^ n.1) := ⟨pow_ne_zero n.1 (by omega)⟩
    Finset.univ.image (fun i : ZMod (p ^ n.1) ↦ bouquetPole sys hp γ h n.1 i))

lemma mem_bouquet_iff {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (γ : Kˣ) (h : ℕ) (α : Kˣ) :
    α ∈ bouquet sys hp γ h ↔
      ∃ (n : ℕ) (_ : n ≤ h) (i : ZMod (p ^ n)), bouquetPole sys hp γ h n i = α := by
  simp only [bouquet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨n, i, rfl⟩
    exact ⟨n.1, Nat.lt_succ_iff.mp n.2, i, rfl⟩
  · rintro ⟨n, hn, i, rfl⟩
    exact ⟨⟨n, Nat.lt_succ_of_le hn⟩, i, rfl⟩

lemma bouquetPole_mem_bouquet {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (γ : Kˣ) {h n : ℕ} (hn : n ≤ h) (i : ZMod (p ^ n)) :
    bouquetPole sys hp γ h n i ∈ bouquet sys hp γ h :=
  (mem_bouquet_iff sys hp γ h _).mpr ⟨n, hn, i, rfl⟩

lemma self_mem_bouquet {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (γ : Kˣ) (h : ℕ) :
    γ ∈ bouquet sys hp γ h := by
  let _ : NeZero (p ^ h) := ⟨pow_ne_zero h (by omega)⟩
  refine (mem_bouquet_iff sys hp γ h γ).mpr ⟨h, le_rfl, 0, ?_⟩
  simp [bouquetPole]

/-- Uniqueness of the representation `α = ζ_{p^n}^i * γ^{p^{h - n}}` in `β_h(γ)` when `γ` is
not of finite order (`lem:height`, second claim). -/
theorem bouquetPole_injective_of_not_isOfFinOrder {p : ℕ} (sys : CompatibleRootsOfUnity K p)
    (hp : 2 ≤ p) {γ : Kˣ} (hγ : ¬ IsOfFinOrder γ) {h n₁ n₂ : ℕ}
    (hn₁ : n₁ ≤ h) (hn₂ : n₂ ≤ h) {i₁ : ZMod (p ^ n₁)} {i₂ : ZMod (p ^ n₂)}
    (heq : bouquetPole sys hp γ h n₁ i₁ = bouquetPole sys hp γ h n₂ i₂) :
    n₁ = n₂ := by
  have hpow : γ ^ (p ^ (h + (h - n₁))) = γ ^ (p ^ (h + (h - n₂))) := by
    rw [← bouquetPole_pow_prime_pow_height sys hp γ hn₁ i₁,
      ← bouquetPole_pow_prime_pow_height sys hp γ hn₂ i₂, heq]
  have hexp := pow_prime_pow_injective_of_not_isOfFinOrder hp hγ hpow
  omega

/-- Equality of indices at the same bouquet level `n` when `γ` is not of finite order. -/
lemma bouquetPole_eq_iff_of_same_level {p : ℕ} (sys : CompatibleRootsOfUnity K p)
    (hp : 2 ≤ p) (γ : Kˣ) (h n : ℕ) (i₁ i₂ : ZMod (p ^ n)) :
    bouquetPole sys hp γ h n i₁ = bouquetPole sys hp γ h n i₂ ↔ i₁ = i₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
  simp only [bouquetPole] at heq
  have hunit : (sys.rootUnit (by omega) n) ^ i₁.val = (sys.rootUnit (by omega) n) ^ i₂.val :=
    mul_right_cancel heq
  have hval : (sys.root n) ^ i₁.val = (sys.root n) ^ i₂.val := by
    simpa using congrArg Units.val hunit
  have hlt₁ : i₁.val ∈ (Finset.range (p ^ n) : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt i₁))
  have hlt₂ : i₂.val ∈ (Finset.range (p ^ n) : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt i₂))
  exact ZMod.val_injective (p ^ n) ((sys.isPrimitiveRoot n).injOn_pow hlt₁ hlt₂ hval)

/-- Any nonempty finite subset `S` of a non-torsion Mahler tree `τ` is contained in a bouquet
`β_h(γ)` for some `γ ∈ S` and `h : ℕ` (`lem:height`, first claim). -/
theorem exists_bouquet_subset_of_finite
    {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} (hτ : ¬ IsTorsionTree τ)
    {S : Finset Kˣ} (hS_ne : S.Nonempty)
    (hS : ∀ α ∈ S, mahlerTreeOf p (by omega) α = τ) :
    ∃ γ ∈ S, ∃ h : ℕ, ∀ α ∈ S, α ∈ bouquet sys hp γ h := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hnot_fin : ∀ α ∈ S, ¬ IsOfFinOrder α := by
    intro α hα hfin
    apply hτ
    rw [← hS α hα, isTorsionTree_mahlerTreeOf_iff]
    exact hfin
  have hex_dom : ∀ α ∈ S, ∃ t : ℕ, ∀ ξ ∈ S, ∃ s : ℕ, α ^ (p ^ t) = ξ ^ (p ^ s) := by
    intro α hα
    have hrel : ∀ ξ : S, ∃ r s : ℕ, α ^ (p ^ r) = ξ.1 ^ (p ^ s) := by
      rintro ⟨ξ, hξ⟩
      exact (mahlerTreeOf_eq_iff p hp1 α ξ).mp ((hS α hα).trans (hS ξ hξ).symm)
    choose r s hrs using hrel
    let R : ℕ := S.attach.sup r
    refine ⟨R, fun ξ hξ ↦ ?_⟩
    let ξ' : S := ⟨ξ, hξ⟩
    have hr_le : r ξ' ≤ R := Finset.le_sup (Finset.mem_attach S ξ')
    refine ⟨s ξ' + (R - r ξ'), ?_⟩
    have hR : R = r ξ' + (R - r ξ') := (Nat.add_sub_of_le hr_le).symm
    conv_lhs => rw [hR, pow_add, pow_mul, hrs ξ']
    rw [← pow_mul, ← pow_add]
  let hOf : Kˣ → ℕ := fun α ↦
    if hα : α ∈ S then Nat.find (hex_dom α hα) else 0
  have hhOf_spec : ∀ α ∈ S, ∀ ξ ∈ S, ∃ s : ℕ, α ^ (p ^ hOf α) = ξ ^ (p ^ s) := by
    intro α hα
    dsimp only [hOf]
    rw [dite_eq_left hα]
    exact Nat.find_spec (hex_dom α hα)
  have hhOf_min : ∀ α ∈ S, ∀ t : ℕ,
      (∀ ξ ∈ S, ∃ s : ℕ, α ^ (p ^ t) = ξ ^ (p ^ s)) → hOf α ≤ t := by
    intro α hα t ht
    dsimp only [hOf]
    rw [dite_eq_left hα]
    exact Nat.find_min' (hex_dom α hα) ht
  obtain ⟨γ, hγS, hγ_max⟩ := Finset.exists_mem_eq_sup S hS_ne hOf
  set h : ℕ := hOf γ
  refine ⟨γ, hγS, h, fun α hαS ↦ ?_⟩
  have hhα_le_h : hOf α ≤ h := by
    rw [← hγ_max]
    exact Finset.le_sup hαS
  obtain ⟨r, hr_eq⟩ := hhOf_spec α hαS γ hγS
  obtain ⟨t, ht_eq⟩ := hhOf_spec γ hγS α hαS
  have hhα_le_t : hOf α ≤ t := by
    refine hhOf_min α hαS t fun ξ hξS ↦ ?_
    obtain ⟨s', hs'⟩ := hhOf_spec γ hγS ξ hξS
    exact ⟨s', ht_eq.symm.trans hs'⟩
  have hh_le_r : h ≤ r := by
    refine hhOf_min γ hγS r fun ξ hξS ↦ ?_
    obtain ⟨s'', hs''⟩ := hhOf_spec α hαS ξ hξS
    exact ⟨s'', hr_eq.symm.trans hs''⟩
  have hγ_pow_eq : γ ^ (p ^ h) = γ ^ (p ^ (r + (t - hOf α))) := by
    calc γ ^ (p ^ h) = α ^ (p ^ t) := ht_eq
      _ = (α ^ (p ^ hOf α)) ^ (p ^ (t - hOf α)) := by
            rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hhα_le_t]
      _ = (γ ^ (p ^ r)) ^ (p ^ (t - hOf α)) := by rw [hr_eq]
      _ = γ ^ (p ^ (r + (t - hOf α))) := by rw [← pow_mul, ← pow_add]
  have hexp_eq := pow_prime_pow_injective_of_not_isOfFinOrder hp (hnot_fin γ hγS) hγ_pow_eq
  have hr_eq_h : r = h := by omega
  have hα_pow_eq : α ^ (p ^ hOf α) = γ ^ (p ^ h) := by
    rw [hr_eq, hr_eq_h]
  let n : ℕ := hOf α
  have hn : n ≤ h := hhα_le_h
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
  let u : Kˣ := α * (γ ^ (p ^ (h - n)))⁻¹
  have hu_pow : (u : K) ^ (p ^ n) = 1 := by
    have hu_unit : u ^ (p ^ n) = 1 := by
      dsimp only [u]
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hn, hα_pow_eq,
        _root_.mul_inv_cancel]
    rw [← Units.val_pow_eq_pow_val, hu_unit, Units.val_one]
  obtain ⟨i₀, _, hi₀_eq⟩ := (sys.isPrimitiveRoot n).eq_pow_of_pow_eq_one hu_pow
  refine (mem_bouquet_iff sys hp γ h α).mpr ⟨n, hn, (i₀ : ZMod (p ^ n)), ?_⟩
  rw [bouquetPole_natCast]
  apply Units.ext
  have hi₀_unit : (sys.rootUnit hp1 n) ^ i₀ = u := Units.ext (by simpa using hi₀_eq)
  rw [hi₀_unit]
  simp [u, mul_assoc]

/-- Existence of a bouquet height `h : ℕ` and anchor `γ ∈ sing(f, τ)` containing `sing(f, τ)`
whenever `τ ∈ supp(f)` is a non-torsion Mahler tree. -/
lemma exists_height_bouquet_of_mem_mahlerSupp
    {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {f : RatFunc K} {τ : MahlerTree K p (by omega)}
    (hτ : ¬ IsTorsionTree τ) (hf : some τ ∈ mahlerSupp (by omega) f) :
    ∃ h : ℕ, ∃ γ ∈ singSupp (by omega) f τ, singSupp (by omega) f τ ⊆ bouquet sys hp γ h := by
  obtain ⟨γ, hγ, h, hsub⟩ := exists_bouquet_subset_of_finite sys hp hτ
    ((mem_mahlerSupp_some_iff (by omega) f τ).mp hf)
    (fun α hα ↦ ((mem_singSupp_iff (by omega) f τ α).mp hα).2)
  exact ⟨h, γ, hγ, fun α hα ↦ hsub α hα⟩

/-- The non-torsion height `h(f, τ)` of `f ∈ K(x)` at a non-torsion Mahler tree `τ ∈ supp(f)`:
the smallest `h : ℕ` such that `sing(f, τ) ⊆ β_h(γ)` for some `γ ∈ sing(f, τ)`, and `0`
otherwise (`defn:height`, non-torsion case). -/
noncomputable def nonTorsionHeight
    {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) : ℕ := by
  classical
  exact if h : ¬ IsTorsionTree τ ∧ some τ ∈ mahlerSupp (Nat.le_of_succ_le hp) f then
    Nat.find (exists_height_bouquet_of_mem_mahlerSupp sys hp h.1 h.2)
  else 0

lemma nonTorsionHeight_of_cond
    {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {f : RatFunc K} {τ : MahlerTree K p (by omega)}
    (hτ : ¬ IsTorsionTree τ) (hf : some τ ∈ mahlerSupp (by omega) f) :
    nonTorsionHeight sys hp f τ =
      Nat.find (exists_height_bouquet_of_mem_mahlerSupp sys hp hτ hf) := by
  classical
  dsimp only [nonTorsionHeight]
  exact dite_eq_left ⟨hτ, hf⟩

lemma nonTorsionHeight_of_not_cond
    {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega))
    (h : ¬ (¬ IsTorsionTree τ ∧ some τ ∈ mahlerSupp (by omega) f)) :
    nonTorsionHeight sys hp f τ = 0 := by
  classical
  dsimp only [nonTorsionHeight]
  exact dite_eq_right h

/-- Existence of a minimal-height anchor `γ ∈ sing(f, τ)` with
`sing(f, τ) ⊆ β_{h(f, τ)}(γ)` when `τ ∈ supp(f)` is non-torsion. -/
lemma exists_nonTorsionAnchor
    {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {f : RatFunc K} {τ : MahlerTree K p (by omega)}
    (hτ : ¬ IsTorsionTree τ) (hf : some τ ∈ mahlerSupp (by omega) f) :
    ∃ γ ∈ singSupp (by omega) f τ,
      singSupp (by omega) f τ ⊆ bouquet sys hp γ (nonTorsionHeight sys hp f τ) := by
  classical
  dsimp only [nonTorsionHeight]
  split_ifs with hcond
  · exact Nat.find_spec (exists_height_bouquet_of_mem_mahlerSupp sys hp hcond.1 hcond.2)
  · exact absurd ⟨hτ, hf⟩ hcond

/-- Minimality of `nonTorsionHeight sys hp f τ`: if `sing(f, τ) ⊆ β_h(γ)` for some
`γ ∈ sing(f, τ)`, then `nonTorsionHeight sys hp f τ ≤ h`. -/
lemma nonTorsionHeight_le
    {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {f : RatFunc K} {τ : MahlerTree K p (by omega)}
    (hτ : ¬ IsTorsionTree τ) (hf : some τ ∈ mahlerSupp (by omega) f)
    {γ : Kˣ} (hγ : γ ∈ singSupp (by omega) f τ) {h : ℕ}
    (hsub : singSupp (by omega) f τ ⊆ bouquet sys hp γ h) :
    nonTorsionHeight sys hp f τ ≤ h := by
  classical
  dsimp only [nonTorsionHeight]
  split_ifs with hcond
  · exact Nat.find_min' (exists_height_bouquet_of_mem_mahlerSupp sys hp hcond.1 hcond.2)
      ⟨γ, hγ, hsub⟩
  · exact absurd ⟨hτ, hf⟩ hcond

/-- A canonical anchor `γ ∈ sing(f, τ)` achieving `sing(f, τ) ⊆ β_{h(f, τ)}(γ)` when
`τ ∈ supp(f)` is non-torsion (and `1` otherwise). -/
noncomputable def nonTorsionAnchor
    {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) : Kˣ := by
  classical
  exact if h : ¬ IsTorsionTree τ ∧ some τ ∈ mahlerSupp (Nat.le_of_succ_le hp) f then
    Classical.choose (exists_nonTorsionAnchor sys hp h.1 h.2)
  else 1

lemma nonTorsionAnchor_of_cond
    {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {f : RatFunc K} {τ : MahlerTree K p (by omega)}
    (hτ : ¬ IsTorsionTree τ) (hf : some τ ∈ mahlerSupp (by omega) f) :
    nonTorsionAnchor sys hp f τ =
      Classical.choose (exists_nonTorsionAnchor sys hp hτ hf) := by
  classical
  dsimp only [nonTorsionAnchor]
  exact dite_eq_left ⟨hτ, hf⟩

lemma nonTorsionAnchor_of_not_cond
    {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega))
    (h : ¬ (¬ IsTorsionTree τ ∧ some τ ∈ mahlerSupp (by omega) f)) :
    nonTorsionAnchor sys hp f τ = 1 := by
  classical
  dsimp only [nonTorsionAnchor]
  exact dite_eq_right h

lemma nonTorsionAnchor_mem_singSupp
    {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {f : RatFunc K} {τ : MahlerTree K p (by omega)}
    (hτ : ¬ IsTorsionTree τ) (hf : some τ ∈ mahlerSupp (by omega) f) :
    nonTorsionAnchor sys hp f τ ∈ singSupp (by omega) f τ := by
  classical
  dsimp only [nonTorsionAnchor]
  split_ifs with hcond
  · exact (Classical.choose_spec (exists_nonTorsionAnchor sys hp hcond.1 hcond.2)).1
  · exact absurd ⟨hτ, hf⟩ hcond

lemma singSupp_subset_bouquet_nonTorsionAnchor
    {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {f : RatFunc K} {τ : MahlerTree K p (by omega)}
    (hτ : ¬ IsTorsionTree τ) (hf : some τ ∈ mahlerSupp (by omega) f) :
    singSupp (by omega) f τ ⊆
      bouquet sys hp (nonTorsionAnchor sys hp f τ) (nonTorsionHeight sys hp f τ) := by
  classical
  dsimp only [nonTorsionAnchor]
  split_ifs with hcond
  · exact (Classical.choose_spec (exists_nonTorsionAnchor sys hp hcond.1 hcond.2)).2
  · exact absurd ⟨hτ, hf⟩ hcond

end BouquetsAndHeight

section NonTorsionExpansion

variable {K : Type*} [Field K]

/-- The maximum pole order `m` of `f ∈ K(x)` among poles in `sing(f, τ)`
(`lem:non-torsion-expansion`). -/
@[expose] noncomputable def nonTorsionMaxOrder {p : ℕ} (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) : ℕ :=
  (singSupp (by omega) f τ).sup (poleOrder f)

lemma nonTorsionMaxOrder_def {p : ℕ} (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    nonTorsionMaxOrder hp f τ = (singSupp (by omega) f τ).sup (poleOrder f) :=
  rfl

lemma one_le_nonTorsionMaxOrder {p : ℕ} (hp : 2 ≤ p)
    {f : RatFunc K} {τ : MahlerTree K p (by omega)}
    (hf : some τ ∈ mahlerSupp (by omega) f) :
    1 ≤ nonTorsionMaxOrder hp f τ := by
  obtain ⟨α, hα⟩ := (mem_mahlerSupp_some_iff (by omega) f τ).mp hf
  have hord : 1 ≤ poleOrder f α :=
    (poleOrder_pos_iff f α).mpr ((mem_singSupp_iff (by omega) f τ α).mp hα).1
  exact le_trans hord (Finset.le_sup hα)

/-- The partial fraction coefficient `c_γ(k, n, i)` of `f` at the bouquet pole
`ζ_{p^n}^i * γ^{p^{h - n}}` of order `k` (`lem:non-torsion-expansion`). -/
@[expose] noncomputable def nonTorsionCoeff [IsAlgClosed K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (_τ : MahlerTree K p (by omega)) (γ : Kˣ)
    (h k n : ℕ) (i : ZMod (p ^ n)) : K :=
  pfCoeff f (bouquetPole sys hp γ h n i) k

lemma nonTorsionCoeff_def [IsAlgClosed K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) (γ : Kˣ)
    (h k n : ℕ) (i : ZMod (p ^ n)) :
    nonTorsionCoeff sys hp f τ γ h k n i = pfCoeff f (bouquetPole sys hp γ h n i) k :=
  rfl

/-- Partial fraction expansion of `f_τ` over the height-`h` bouquet `β_h(γ)`
(`lem:non-torsion-expansion`, `eq:non-torsion-expansion`). -/
theorem treeProj_eq_sum_bouquet [IsAlgClosed K]
    {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {f : RatFunc K} {τ : MahlerTree K p (by omega)}
    (hτ : ¬ IsTorsionTree τ)
    {γ : Kˣ} (hγ : γ ∈ singSupp (by omega) f τ)
    (hsub : singSupp (by omega) f τ ⊆ bouquet sys hp γ (nonTorsionHeight sys hp f τ)) :
    let h := nonTorsionHeight sys hp f τ
    let m := nonTorsionMaxOrder hp f τ
    treeProj (by omega) τ f =
      ∑ k ∈ Finset.Icc 1 m, ∑ n ∈ Finset.range (h + 1),
        let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
        ∑ i : ZMod (p ^ n),
          RatFunc.C (nonTorsionCoeff sys hp f τ γ h k n i) *
            (RatFunc.X - RatFunc.C (bouquetPole sys hp γ h n i : K))⁻¹ ^ k := by
  classical
  dsimp only
  have hp1 : 1 ≤ p := by omega
  set h := nonTorsionHeight sys hp f τ
  set m := nonTorsionMaxOrder hp f τ
  have hγ_tree : mahlerTreeOf p hp1 γ = τ := ((mem_singSupp_iff hp1 f τ γ).mp hγ).2
  have hγ_not_fin : ¬ IsOfFinOrder γ := by
    intro hfin
    apply hτ
    rw [← hγ_tree, isTorsionTree_mahlerTreeOf_iff]
    exact hfin
  let term : Kˣ → RatFunc K := fun α ↦
    ∑ k ∈ Finset.Icc 1 m,
      RatFunc.C (pfCoeff f α k) * (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k
  have hswap :
      (∑ k ∈ Finset.Icc 1 m, ∑ n ∈ Finset.range (h + 1),
        let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
        ∑ i : ZMod (p ^ n),
          RatFunc.C (nonTorsionCoeff sys hp f τ γ h k n i) *
            (RatFunc.X - RatFunc.C (bouquetPole sys hp γ h n i : K))⁻¹ ^ k) =
      ∑ n ∈ Finset.range (h + 1),
        let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
        ∑ i : ZMod (p ^ n), term (bouquetPole sys hp γ h n i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
    rw [Finset.sum_comm]
    rfl
  have hsigma_sum :
      (∑ n ∈ Finset.range (h + 1),
        let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
        ∑ i : ZMod (p ^ n), term (bouquetPole sys hp γ h n i)) =
      ∑ x ∈ (Finset.univ : Finset (Fin (h + 1))).sigma
          (fun n ↦ let _ : NeZero (p ^ n.1) := ⟨pow_ne_zero n.1 (by omega)⟩
            (Finset.univ : Finset (ZMod (p ^ n.1)))),
        term (bouquetPole sys hp γ h x.1.1 x.2) := by
    symm
    rw [Finset.sum_sigma, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    split_ifs with hlt
    · let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
      rfl
    · exact absurd (Finset.mem_range.mp hn) hlt
  have hbouquet_sum :
      (∑ x ∈ (Finset.univ : Finset (Fin (h + 1))).sigma
          (fun n ↦ let _ : NeZero (p ^ n.1) := ⟨pow_ne_zero n.1 (by omega)⟩
            (Finset.univ : Finset (ZMod (p ^ n.1)))),
        term (bouquetPole sys hp γ h x.1.1 x.2)) =
      ∑ α ∈ bouquet sys hp γ h, term α := by
    have himg :
        ((Finset.univ : Finset (Fin (h + 1))).sigma
          (fun n ↦ let _ : NeZero (p ^ n.1) := ⟨pow_ne_zero n.1 (by omega)⟩
            (Finset.univ : Finset (ZMod (p ^ n.1))))).image
          (fun x ↦ bouquetPole sys hp γ h x.1.1 x.2) = bouquet sys hp γ h := by
      ext α
      simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and, mem_bouquet_iff]
      constructor
      · rintro ⟨⟨n, i⟩, _, rfl⟩
        exact ⟨n.1, Nat.lt_succ_iff.mp n.2, i, rfl⟩
      · rintro ⟨n, hn, i, rfl⟩
        exact ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, i⟩, rfl⟩
    rw [← himg, Finset.sum_image]
    rintro ⟨n₁, i₁⟩ _ ⟨n₂, i₂⟩ _ heq
    have hn_eq : n₁.1 = n₂.1 :=
      bouquetPole_injective_of_not_isOfFinOrder sys hp hγ_not_fin
        (Nat.lt_succ_iff.mp n₁.2) (Nat.lt_succ_iff.mp n₂.2) heq
    have hn_fin : n₁ = n₂ := Fin.ext hn_eq
    subst hn_fin
    have hi_eq : i₁ = i₂ := (bouquetPole_eq_iff_of_same_level sys hp γ h n₁.1 i₁ i₂).mp heq
    subst hi_eq
    rfl
  have hrestrict_sing :
      ∑ α ∈ bouquet sys hp γ h, term α = ∑ α ∈ singSupp hp1 f τ, term α := by
    symm
    refine Finset.sum_subset hsub fun α hα_bouq hα_not_sing ↦ ?_
    obtain ⟨n, hn, i, rfl⟩ := (mem_bouquet_iff sys hp γ h α).mp hα_bouq
    have htree_α : mahlerTreeOf p hp1 (bouquetPole sys hp γ h n i) = τ :=
      (mahlerTreeOf_bouquetPole sys hp γ hn i).trans hγ_tree
    have hnot_pole : bouquetPole sys hp γ h n i ∉ poleSet f := by
      intro hpole
      exact hα_not_sing ((mem_singSupp_iff hp1 f τ _).mpr ⟨hpole, htree_α⟩)
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [pfCoeff_eq_zero_of_notMem_poleSet hnot_pole k, map_zero, zero_mul]
  have hrestrict_ord : ∑ α ∈ singSupp hp1 f τ, term α = treeProj hp1 τ f := by
    rw [treeProj_apply]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Finset.le_sup hα)) fun k hk hk_not ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Finset.mem_Icc, not_and_or] at hk_not
    rcases hk_not with hk0 | hk2
    · omega
    · rw [pfCoeff_eq_zero_of_poleOrder_lt (by omega), map_zero, zero_mul]
  rw [hswap, hsigma_sum, hbouquet_sum, hrestrict_sing, hrestrict_ord]

/-- Any two anchors `γ, γ'` of height-`h` bouquets containing each other differ by a `p^h`-th
root of unity when `γ` is not of finite order (`lem:non-torsion-expansion`). -/
theorem exists_zmod_eq_of_subset_bouquet {p : ℕ} (sys : CompatibleRootsOfUnity K p)
    (hp : 2 ≤ p) {γ γ' : Kˣ} (hγ : ¬ IsOfFinOrder γ) {h : ℕ}
    (hγ' : γ' ∈ bouquet sys hp γ h) (hγ_in : γ ∈ bouquet sys hp γ' h) :
    ∃ j : ZMod (p ^ h), γ' = (sys.rootUnit (by omega) h) ^ j.val * γ := by
  obtain ⟨n₁, hn₁, i₁, hi₁⟩ := (mem_bouquet_iff sys hp γ h γ').mp hγ'
  obtain ⟨n₂, hn₂, i₂, hi₂⟩ := (mem_bouquet_iff sys hp γ' h γ).mp hγ_in
  have hpow₁ : γ' ^ (p ^ n₁) = γ ^ (p ^ h) := by
    rw [← hi₁, bouquetPole_pow_prime_pow_self sys hp γ hn₁ i₁]
  have hpow₂ : γ ^ (p ^ n₂) = γ' ^ (p ^ h) := by
    rw [← hi₂, bouquetPole_pow_prime_pow_self sys hp γ' hn₂ i₂]
  have hpow_tot : γ ^ (p ^ (n₂ + n₁)) = γ ^ (p ^ (h + h)) := by
    calc γ ^ (p ^ (n₂ + n₁)) = (γ ^ (p ^ n₂)) ^ (p ^ n₁) := by rw [pow_add, pow_mul]
      _ = (γ' ^ (p ^ h)) ^ (p ^ n₁) := by rw [hpow₂]
      _ = (γ' ^ (p ^ n₁)) ^ (p ^ h) := by rw [← pow_mul, mul_comm (p ^ h), pow_mul]
      _ = (γ ^ (p ^ h)) ^ (p ^ h) := by rw [hpow₁]
      _ = γ ^ (p ^ (h + h)) := by rw [← pow_mul, ← pow_add]
  have hexp := pow_prime_pow_injective_of_not_isOfFinOrder hp hγ hpow_tot
  have hn₁_eq : n₁ = h := by omega
  subst hn₁_eq
  refine ⟨i₁, ?_⟩
  rw [← hi₁, bouquetPole, Nat.sub_self, pow_zero, pow_one]

/-- Transformation law for `nonTorsionCoeff` under shifting the anchor `γ` by `ζ_{p^h}^j`
(`lem:non-torsion-expansion`, `eq:non-torsion-coefficients`). -/
theorem nonTorsionCoeff_shift [IsAlgClosed K] {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) (γ : Kˣ)
    {h n : ℕ} (hn : n ≤ h) (j : ZMod (p ^ h)) (k : ℕ) (i : ZMod (p ^ n)) :
    nonTorsionCoeff sys hp f τ ((sys.rootUnit (by omega) h) ^ j.val * γ) h k n i =
      nonTorsionCoeff sys hp f τ γ h k n
        (i + ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ n)) j) := by
  simp only [nonTorsionCoeff, bouquetPole_shift sys hp γ hn j i]

/-- Effect of the Mahler operator `σ` on a bouquet layer `0 ≤ n < h`
(`rem:sigma-non-torsion`, `eq:sigma-non-torsion`). -/
theorem mahlerOp_sum_bouquet_layer [CharZero K]
    {p : ℕ} (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (γ : Kˣ) {h n : ℕ} (hn : n < h) (m : ℕ)
    (c : ℕ → ZMod (p ^ n) → K) :
    let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
    let _ : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (by omega)⟩
    mahlerOp p (by omega)
        (∑ k ∈ Finset.Icc 1 m, ∑ i : ZMod (p ^ n),
          RatFunc.C (c k i) *
            (RatFunc.X - RatFunc.C (bouquetPole sys hp γ h n i : K))⁻¹ ^ k) =
      ∑ k ∈ Finset.Icc 1 m, ∑ i : ZMod (p ^ (n + 1)),
        RatFunc.C (∑ s ∈ Finset.Icc k m,
          mahlerCoeff p s k (bouquetPole sys hp γ h (n + 1) i) *
            c s (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) i)) *
          (RatFunc.X - RatFunc.C (bouquetPole sys hp γ h (n + 1) i : K))⁻¹ ^ k := by
  classical
  dsimp only
  have hp1 : 1 ≤ p := by omega
  have hpn_pos : 0 < p ^ n := pow_pos (by omega) n
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
  let _ : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (by omega)⟩
  have hζ_compat : (sys.rootUnit hp1 (n + 1)) ^ (p ^ n) = sys.rootUnit hp1 1 := by
    apply Units.ext
    simpa [Nat.add_sub_cancel_left] using
      sys.pow_prime_pow (l := n) (n := n + 1) (Nat.le_add_right n 1)
  have hpole_split : ∀ (j : ZMod (p ^ n)) (r : ℕ),
      (sys.rootUnit hp1 1) ^ r * bouquetPole sys hp γ h (n + 1) (j.val : ZMod (p ^ (n + 1))) =
        bouquetPole sys hp γ h (n + 1) ((r * p ^ n + j.val : ℕ) : ZMod (p ^ (n + 1))) := by
    intro j r
    rw [bouquetPole_natCast, bouquetPole_natCast, pow_add, mul_comm r (p ^ n),
      pow_mul, hζ_compat, mul_assoc]
  have hcast_split : ∀ (j : ZMod (p ^ n)) (r : ℕ),
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
        ((r * p ^ n + j.val : ℕ) : ZMod (p ^ (n + 1))) = j := by
    intro j r
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.natCast_zmod_val]
  have hbij_pair : ∀ (g : ZMod (p ^ (n + 1)) → RatFunc K),
      (∑ j : ZMod (p ^ n), ∑ r ∈ Finset.range p,
        g ((r * p ^ n + j.val : ℕ) : ZMod (p ^ (n + 1)))) =
      ∑ i : ZMod (p ^ (n + 1)), g i := by
    intro g
    rw [Finset.sum_comm, ← Finset.sum_product']
    refine Finset.sum_bij (fun q _ ↦ ((q.1 * p ^ n + q.2.val : ℕ) : ZMod (p ^ (n + 1))))
      ?_ ?_ ?_ ?_
    · intro q _
      exact Finset.mem_univ _
    · intro q₁ hq₁ q₂ hq₂ heq
      have hr₁ : q₁.1 < p := Finset.mem_range.mp (Finset.mem_product.mp hq₁).1
      have hr₂ : q₂.1 < p := Finset.mem_range.mp (Finset.mem_product.mp hq₂).1
      have hj₁ : q₁.2.val < p ^ n := ZMod.val_lt q₁.2
      have hj₂ : q₂.2.val < p ^ n := ZMod.val_lt q₂.2
      have hlt₁ : q₁.1 * p ^ n + q₁.2.val < p ^ (n + 1) := by
        rw [pow_succ']
        nlinarith
      have hlt₂ : q₂.1 * p ^ n + q₂.2.val < p ^ (n + 1) := by
        rw [pow_succ']
        nlinarith
      have hval_eq := congrArg ZMod.val heq
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁, ZMod.val_natCast, Nat.mod_eq_of_lt hlt₂]
        at hval_eq
      have hdiv : q₁.1 = q₂.1 := by
        have h1 : (q₁.1 * p ^ n + q₁.2.val) / p ^ n = q₁.1 := by
          rw [add_comm, Nat.add_mul_div_right _ _ hpn_pos, Nat.div_eq_of_lt hj₁, zero_add]
        have h2 : (q₂.1 * p ^ n + q₂.2.val) / p ^ n = q₂.1 := by
          rw [add_comm, Nat.add_mul_div_right _ _ hpn_pos, Nat.div_eq_of_lt hj₂, zero_add]
        rw [← h1, ← h2, hval_eq]
      have hmul_eq : q₁.1 * p ^ n = q₂.1 * p ^ n := by rw [hdiv]
      have hmod : q₁.2.val = q₂.2.val := by omega
      exact Prod.ext hdiv (ZMod.val_injective (p ^ n) hmod)
    · intro i _
      have hilt : i.val < p ^ n * p := by
        simpa [pow_succ] using ZMod.val_lt i
      refine ⟨(i.val / p ^ n, (i.val % p ^ n : ZMod (p ^ n))),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hilt),
          Finset.mem_univ _⟩, ?_⟩
      dsimp only
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hpn_pos), Nat.div_add_mod',
        ZMod.natCast_zmod_val]
    · intro q _
      rfl
  have hstep1 :
      mahlerOp p hp1
          (∑ s ∈ Finset.Icc 1 m, ∑ j : ZMod (p ^ n),
            RatFunc.C (c s j) *
              (RatFunc.X - RatFunc.C (bouquetPole sys hp γ h n j : K))⁻¹ ^ s) =
      ∑ s ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 m, ∑ i : ZMod (p ^ (n + 1)),
        RatFunc.C (mahlerCoeff p s k (bouquetPole sys hp γ h (n + 1) i) *
          c s (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) i)) *
          (RatFunc.X - RatFunc.C (bouquetPole sys hp γ h (n + 1) i : K))⁻¹ ^ k := by
    simp only [map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsm : s ≤ m := (Finset.mem_Icc.mp hs).2
    have hinner_j :
        (∑ j : ZMod (p ^ n), mahlerOp p hp1
          (RatFunc.C (c s j) *
            (RatFunc.X - RatFunc.C (bouquetPole sys hp γ h n j : K))⁻¹ ^ s)) =
        ∑ j : ZMod (p ^ n), ∑ k ∈ Finset.Icc 1 m, ∑ r ∈ Finset.range p,
          RatFunc.C (mahlerCoeff p s k (bouquetPole sys hp γ h (n + 1)
            ((r * p ^ n + j.val : ℕ) : ZMod (p ^ (n + 1)))) *
              c s (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
                ((r * p ^ n + j.val : ℕ) : ZMod (p ^ (n + 1))))) *
            (RatFunc.X - RatFunc.C ((bouquetPole sys hp γ h (n + 1)
              ((r * p ^ n + j.val : ℕ) : ZMod (p ^ (n + 1))) : Kˣ) : K))⁻¹ ^ k := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, mahlerOp_C]
      let δ := bouquetPole sys hp γ h (n + 1) (j.val : ZMod (p ^ (n + 1)))
      have hδp : δ ^ p = bouquetPole sys hp γ h n j := by
        have h1 := bouquetPole_succ_pow_prime sys hp γ hn (j.val : ZMod (p ^ (n + 1)))
        have h2 : ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
            (j.val : ZMod (p ^ (n + 1))) = j := by
          rw [map_natCast, ZMod.natCast_zmod_val]
        rwa [h2] at h1
      rw [mahlerOp_inv_sub_pow_inv_eq hp sys hs1 hδp, Finset.mul_sum]
      have hext :
          (∑ k ∈ Finset.Icc 1 s, RatFunc.C (c s j) *
            ∑ r ∈ Finset.range p,
              RatFunc.C (mahlerCoeff p s k ((sys.rootUnit hp1 1) ^ r * δ)) *
                (RatFunc.X - RatFunc.C ((sys.root 1) ^ r * (δ : K)))⁻¹ ^ k) =
          ∑ k ∈ Finset.Icc 1 m, RatFunc.C (c s j) *
            ∑ r ∈ Finset.range p,
              RatFunc.C (mahlerCoeff p s k ((sys.rootUnit hp1 1) ^ r * δ)) *
                (RatFunc.X - RatFunc.C ((sys.root 1) ^ r * (δ : K)))⁻¹ ^ k := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hsm) fun k hk hk_not ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [Finset.mem_Icc, not_and_or] at hk_not
        rcases hk_not with hk0 | hk2
        · omega
        · have hzero :
              (∑ r ∈ Finset.range p,
                RatFunc.C (mahlerCoeff p s k ((sys.rootUnit hp1 1) ^ r * δ)) *
                  (RatFunc.X - RatFunc.C ((sys.root 1) ^ r * (δ : K)))⁻¹ ^ k) = 0 := by
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            have huniv0 : universalMahlerCoeff p s k = 0 := by
              rw [universalMahlerCoeff_def]
              simp [show ¬ (k ≤ s) by omega]
            rw [mahlerCoeff_def, huniv0]
            simp
          rw [hzero, mul_zero]
      rw [hext]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hα_eq : (sys.rootUnit hp1 1) ^ r * δ =
          bouquetPole sys hp γ h (n + 1) ((r * p ^ n + j.val : ℕ) : ZMod (p ^ (n + 1))) :=
        hpole_split j r
      have hval_eq : (sys.root 1) ^ r * (δ : K) =
          ((bouquetPole sys hp γ h (n + 1)
            ((r * p ^ n + j.val : ℕ) : ZMod (p ^ (n + 1))) : Kˣ) : K) := by
        simpa using congrArg Units.val hα_eq
      rw [← mul_assoc, ← map_mul, mul_comm (c s j), hcast_split j r, hα_eq, hval_eq]
    rw [hinner_j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact hbij_pair (fun i ↦
      RatFunc.C (mahlerCoeff p s k (bouquetPole sys hp γ h (n + 1) i) *
        c s (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) i)) *
        (RatFunc.X - RatFunc.C (bouquetPole sys hp γ h (n + 1) i : K))⁻¹ ^ k)
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum]
  symm
  refine congrArg
    (fun a ↦ RatFunc.C a * (RatFunc.X - RatFunc.C (bouquetPole sys hp γ h (n + 1) i : K))⁻¹ ^ k)
    (Finset.sum_subset (M := K) (Finset.Icc_subset_Icc_left (α := ℕ) hk1) fun s hs hs_not ↦ ?_)
  have hsm : s ≤ m := (Finset.mem_Icc.mp hs).2
  rw [Finset.mem_Icc, not_and_or] at hs_not
  rcases hs_not with hks | hsm_not
  · have huniv0 : universalMahlerCoeff p s k = 0 := by
      rw [universalMahlerCoeff_def]
      simp [hks]
    rw [mahlerCoeff_def, huniv0]
    simp
  · omega

end NonTorsionExpansion

section NonTorsionResidues

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private lemma finset_sum_finsupp_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (g : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx => simp [Finset.sum_insert hx]

/-- The accumulated partial fraction coefficients `ĉ_γ(k, n, i)` defined recursively along the
levels `0 ≤ n ≤ h` of the bouquet `β_h(γ)` (`eq:non-torsion-residue-coefficients`). -/
@[expose] noncomputable def nonTorsionHatCoeff {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) (γ : Kˣ)
    (h m k : ℕ) : (n : ℕ) → ZMod (p ^ n) → K
  | 0 => fun i ↦ nonTorsionCoeff sys hp f τ γ h k 0 i
  | n + 1 => fun i ↦
    nonTorsionCoeff sys hp f τ γ h k (n + 1) i +
      ∑ s ∈ Finset.Icc k m,
        mahlerCoeff p s k (bouquetPole sys hp γ h (n + 1) i) *
          nonTorsionHatCoeff sys hp f τ γ h m s n
            (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) i)

@[simp]
lemma nonTorsionHatCoeff_zero {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) (γ : Kˣ)
    (h m k : ℕ) (i : ZMod (p ^ 0)) :
    nonTorsionHatCoeff sys hp f τ γ h m k 0 i = nonTorsionCoeff sys hp f τ γ h k 0 i :=
  rfl

lemma nonTorsionHatCoeff_succ {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) (γ : Kˣ)
    (h m k n : ℕ) (i : ZMod (p ^ (n + 1))) :
    nonTorsionHatCoeff sys hp f τ γ h m k (n + 1) i =
      nonTorsionCoeff sys hp f τ γ h k (n + 1) i +
        ∑ s ∈ Finset.Icc k m,
          mahlerCoeff p s k (bouquetPole sys hp γ h (n + 1) i) *
            nonTorsionHatCoeff sys hp f τ γ h m s n
              (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) i) :=
  rfl

/-- Shift equivariance of `nonTorsionHatCoeff` under `γ ↦ ζ_{p^h}^j * γ`
(`rem:non-torsion-residue-independent`). -/
lemma nonTorsionHatCoeff_shift {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) (γ : Kˣ)
    (h m k : ℕ) {n : ℕ} (hn : n ≤ h) (j : ZMod (p ^ h)) (i : ZMod (p ^ n)) :
    nonTorsionHatCoeff sys hp f τ ((sys.rootUnit (by omega) h) ^ j.val * γ) h m k n i =
      nonTorsionHatCoeff sys hp f τ γ h m k n
        (i + ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ n)) j) := by
  let _ : NeZero (p ^ h) := ⟨pow_ne_zero h (by omega)⟩
  induction n generalizing k with
  | zero =>
    exact nonTorsionCoeff_shift sys hp f τ γ (Nat.zero_le h) j k i
  | succ n ih =>
    rw [nonTorsionHatCoeff_succ, nonTorsionHatCoeff_succ,
      nonTorsionCoeff_shift sys hp f τ γ hn j k i]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [bouquetPole_shift sys hp γ hn j i, ih s (Nat.le_of_succ_le hn)]
    have hcast :
        ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
            (i + ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ (n + 1))) j) =
          ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) i +
            ZMod.castHom (pow_dvd_pow p (Nat.le_of_succ_le hn)) (ZMod (p ^ n)) j := by
      rw [map_add]
      congr 1
      rw [← ZMod.natCast_zmod_val j, map_natCast, map_natCast, map_natCast]
    rw [hcast]

/-- The non-torsion Mahler discrete residue `dres(f, τ, k) : Kˣ →₀ K` at a Mahler tree `τ`
of degree `k : ℕ` (`defn:non-torsion-residues`). -/
noncomputable def nonTorsionResidue {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) (k : ℕ) : Kˣ →₀ K := by
  classical
  let _ : NeZero (p ^ nonTorsionHeight sys hp f τ) :=
    ⟨pow_ne_zero (nonTorsionHeight sys hp f τ) (by omega)⟩
  exact if ¬ IsTorsionTree τ ∧ some τ ∈ mahlerSupp (Nat.le_of_succ_le hp) f ∧
      1 ≤ k ∧ k ≤ nonTorsionMaxOrder hp f τ then
    ∑ i : ZMod (p ^ nonTorsionHeight sys hp f τ),
      Finsupp.single
        (bouquetPole sys hp (nonTorsionAnchor sys hp f τ)
          (nonTorsionHeight sys hp f τ) (nonTorsionHeight sys hp f τ) i)
        (nonTorsionHatCoeff sys hp f τ (nonTorsionAnchor sys hp f τ)
          (nonTorsionHeight sys hp f τ) (nonTorsionMaxOrder hp f τ) k
          (nonTorsionHeight sys hp f τ) i)
  else 0

lemma nonTorsionResidue_eq_zero_of_isTorsionTree {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} (hτ : IsTorsionTree τ) (k : ℕ) :
    nonTorsionResidue sys hp f τ k = 0 := by
  classical
  dsimp only [nonTorsionResidue]
  exact ite_eq_right_iff.mpr (fun h ↦ absurd hτ h.1)

lemma nonTorsionResidue_eq_zero_of_notMem_mahlerSupp {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)}
    (hf : some τ ∉ mahlerSupp (by omega) f) (k : ℕ) :
    nonTorsionResidue sys hp f τ k = 0 := by
  classical
  dsimp only [nonTorsionResidue]
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h.2.1 hf)

lemma nonTorsionResidue_eq_zero_of_zero {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    nonTorsionResidue sys hp f τ 0 = 0 := by
  classical
  dsimp only [nonTorsionResidue]
  exact ite_eq_right_iff.mpr (fun h ↦ by omega)

lemma nonTorsionResidue_eq_zero_of_lt {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) {k : ℕ}
    (hk : nonTorsionMaxOrder hp f τ < k) :
    nonTorsionResidue sys hp f τ k = 0 := by
  classical
  dsimp only [nonTorsionResidue]
  exact ite_eq_right_iff.mpr (fun h ↦ by omega)

/-- Anchor-independence of `nonTorsionResidue`: for any anchor `γ ∈ sing(f, τ)` with
`sing(f, τ) ⊆ β_h(γ)`, `dres(f, τ, k)_{ζ_{p^h}^i γ} = ĉ_γ(k, h, i)`
(`rem:non-torsion-residue-independent`). -/
theorem nonTorsionResidue_apply_of_subset_bouquet {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {f : RatFunc K} {τ : MahlerTree K p (by omega)}
    (hτ : ¬ IsTorsionTree τ) (hf : some τ ∈ mahlerSupp (by omega) f)
    {γ : Kˣ} (hγ : γ ∈ singSupp (by omega) f τ)
    (hsub : singSupp (by omega) f τ ⊆ bouquet sys hp γ (nonTorsionHeight sys hp f τ))
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ nonTorsionMaxOrder hp f τ)
    (i : ZMod (p ^ (nonTorsionHeight sys hp f τ))) :
    let h := nonTorsionHeight sys hp f τ
    let m := nonTorsionMaxOrder hp f τ
    nonTorsionResidue sys hp f τ k (bouquetPole sys hp γ h h i) =
      nonTorsionHatCoeff sys hp f τ γ h m k h i := by
  classical
  dsimp only
  rw [nonTorsionResidue]
  have hp1 : 1 ≤ p := by omega
  let h := nonTorsionHeight sys hp f τ
  let m := nonTorsionMaxOrder hp f τ
  let γ₀ := nonTorsionAnchor sys hp f τ
  let _ : NeZero (p ^ h) := ⟨pow_ne_zero h (by omega)⟩
  have hcond : ¬ IsTorsionTree τ ∧ some τ ∈ mahlerSupp hp1 f ∧ 1 ≤ k ∧ k ≤ m :=
    ⟨hτ, hf, hk1, hkm⟩
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hcond hnot), finset_sum_finsupp_apply]
  have hγ_tree : mahlerTreeOf p hp1 γ = τ := ((mem_singSupp_iff hp1 f τ γ).mp hγ).2
  have hγ_not_fin : ¬ IsOfFinOrder γ := by
    intro hfin
    apply hτ
    rw [← hγ_tree, isTorsionTree_mahlerTreeOf_iff]
    exact hfin
  have hγ₀_sing : γ₀ ∈ singSupp hp1 f τ := nonTorsionAnchor_mem_singSupp sys hp hτ hf
  have hγ₀_sub : singSupp hp1 f τ ⊆ bouquet sys hp γ₀ h :=
    singSupp_subset_bouquet_nonTorsionAnchor sys hp hτ hf
  obtain ⟨j, hj_eq⟩ := exists_zmod_eq_of_subset_bouquet sys hp hγ_not_fin
    (hsub hγ₀_sing) (hγ₀_sub hγ)
  have hpole_rel : bouquetPole sys hp γ₀ h h (i - j) = bouquetPole sys hp γ h h i := by
    rw [hj_eq, bouquetPole_shift sys hp γ le_rfl j (i - j)]
    have hcast : ZMod.castHom (pow_dvd_pow p (le_rfl : h ≤ h)) (ZMod (p ^ h)) j = j := by
      conv_lhs => rw [← ZMod.natCast_zmod_val j]
      rw [map_natCast, ZMod.natCast_zmod_val]
    rw [hcast, sub_add_cancel]
  rw [Finset.sum_eq_single (i - j)]
  · have hsingle :
        (Finsupp.single (bouquetPole sys hp γ₀ h h (i - j))
          (nonTorsionHatCoeff sys hp f τ γ₀ h m k h (i - j)))
        (bouquetPole sys hp γ h h i) =
        nonTorsionHatCoeff sys hp f τ γ₀ h m k h (i - j) := by
      rw [hpole_rel, Finsupp.single_eq_same]
    rw [hsingle, hj_eq, nonTorsionHatCoeff_shift sys hp f τ γ h m k le_rfl j (i - j)]
    have hcast : ZMod.castHom (pow_dvd_pow p (le_rfl : h ≤ h)) (ZMod (p ^ h)) j = j := by
      conv_lhs => rw [← ZMod.natCast_zmod_val j]
      rw [map_natCast, ZMod.natCast_zmod_val]
    rw [hcast, sub_add_cancel]
  · intro i' _ hne
    refine Finsupp.single_eq_of_ne fun heq ↦ hne ?_
    have heq' : bouquetPole sys hp γ₀ h h i' = bouquetPole sys hp γ₀ h h (i - j) :=
      heq.symm.trans hpole_rel.symm
    exact (bouquetPole_eq_iff_of_same_level sys hp γ₀ h h i' (i - j)).mp heq'
  · intro hnot
    exact absurd (Finset.mem_univ (i - j)) hnot

/-- Every element in the support of `nonTorsionResidue sys hp f τ k` is of the form
`ζ_{p^h}^i * γ`, hence satisfies `α^{p^h} = γ^{p^h}` and lies in `τ`. -/
lemma mem_nonTorsionResidue_support_imp {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {f : RatFunc K} {τ : MahlerTree K p (by omega)}
    (hτ : ¬ IsTorsionTree τ) (hf : some τ ∈ mahlerSupp (by omega) f)
    {γ : Kˣ} (hγ : γ ∈ singSupp (by omega) f τ)
    (hsub : singSupp (by omega) f τ ⊆ bouquet sys hp γ (nonTorsionHeight sys hp f τ))
    {k : ℕ} {α : Kˣ} (hα : α ∈ (nonTorsionResidue sys hp f τ k).support) :
    let h := nonTorsionHeight sys hp f τ
    (∃ i : ZMod (p ^ h), bouquetPole sys hp γ h h i = α) ∧
      α ^ (p ^ h) = γ ^ (p ^ h) ∧
      mahlerTreeOf p (by omega) α = τ := by
  classical
  have hp1 : 1 ≤ p := by omega
  set h := nonTorsionHeight sys hp f τ
  set m := nonTorsionMaxOrder hp f τ
  set γ₀ := nonTorsionAnchor sys hp f τ
  let _ : NeZero (p ^ h) := ⟨pow_ne_zero h (by omega)⟩
  rw [Finsupp.mem_support_iff] at hα
  dsimp only [nonTorsionResidue] at hα
  change (if ¬ IsTorsionTree τ ∧ some τ ∈ mahlerSupp hp1 f ∧ 1 ≤ k ∧ k ≤ m then
      ∑ i : ZMod (p ^ h),
        Finsupp.single (bouquetPole sys hp γ₀ h h i)
          (nonTorsionHatCoeff sys hp f τ γ₀ h m k h i)
    else 0) α ≠ 0 at hα
  split_ifs at hα with hcond
  · rw [finset_sum_finsupp_apply] at hα
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    have hpole₀ : bouquetPole sys hp γ₀ h h i₀ = α := by
      by_contra hne
      exact hi₀ (Finsupp.single_eq_of_ne fun heq ↦ hne heq.symm)
    have hγ_tree : mahlerTreeOf p hp1 γ = τ := ((mem_singSupp_iff hp1 f τ γ).mp hγ).2
    have hγ_not_fin : ¬ IsOfFinOrder γ := by
      intro hfin
      apply hτ
      rw [← hγ_tree, isTorsionTree_mahlerTreeOf_iff]
      exact hfin
    have hγ₀_sing : γ₀ ∈ singSupp hp1 f τ := nonTorsionAnchor_mem_singSupp sys hp hτ hf
    have hγ₀_sub : singSupp hp1 f τ ⊆ bouquet sys hp γ₀ h :=
      singSupp_subset_bouquet_nonTorsionAnchor sys hp hτ hf
    obtain ⟨j, hj_eq⟩ := exists_zmod_eq_of_subset_bouquet sys hp hγ_not_fin
      (hsub hγ₀_sing) (hγ₀_sub hγ)
    have hpole_rel : bouquetPole sys hp γ h h (i₀ + j) = α := by
      rw [← hpole₀, hj_eq, bouquetPole_shift sys hp γ le_rfl j i₀]
      have hcast : ZMod.castHom (pow_dvd_pow p (le_rfl : h ≤ h)) (ZMod (p ^ h)) j = j := by
        rw [← ZMod.natCast_zmod_val j, map_natCast, ZMod.natCast_zmod_val]
      rw [hcast]
    refine ⟨⟨i₀ + j, hpole_rel⟩, ?_, ?_⟩
    · rw [← hpole_rel]
      exact bouquetPole_pow_prime_pow_self sys hp γ le_rfl (i₀ + j)
    · rw [← hpole_rel]
      exact (mahlerTreeOf_bouquetPole sys hp γ le_rfl (i₀ + j)).trans hγ_tree
  · exact absurd rfl hα

lemma nonTorsionResidue_apply_eq_zero_of_pow_ne {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {f : RatFunc K} {τ : MahlerTree K p (by omega)}
    (hτ : ¬ IsTorsionTree τ) (hf : some τ ∈ mahlerSupp (by omega) f)
    {γ : Kˣ} (hγ : γ ∈ singSupp (by omega) f τ)
    (hsub : singSupp (by omega) f τ ⊆ bouquet sys hp γ (nonTorsionHeight sys hp f τ))
    (k : ℕ) {α : Kˣ}
    (hpow : α ^ (p ^ (nonTorsionHeight sys hp f τ)) ≠
      γ ^ (p ^ (nonTorsionHeight sys hp f τ))) :
    nonTorsionResidue sys hp f τ k α = 0 := by
  by_contra hne
  have hmem := (mem_nonTorsionResidue_support_imp sys hp hτ hf hγ hsub
    (Finsupp.mem_support_iff.mpr hne)).2.1
  exact hpow hmem

end NonTorsionResidues

section NonTorsionReductionAndSummability

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Partial sum `g_τ^{(n)}` in the non-torsion Mahler reduction (`prop:tree-residues`). -/
@[expose] noncomputable def nonTorsionTreeCertStep {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) (γ : Kˣ)
    (h m : ℕ) : ℕ → RatFunc K
  | 0 => 0
  | n + 1 =>
    let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
    nonTorsionTreeCertStep sys hp f τ γ h m n +
      ∑ k ∈ Finset.Icc 1 m, ∑ i : ZMod (p ^ n),
        RatFunc.C (nonTorsionHatCoeff sys hp f τ γ h m k n i) *
          (RatFunc.X - RatFunc.C (bouquetPole sys hp γ h n i : K))⁻¹ ^ k

@[simp]
lemma nonTorsionTreeCertStep_zero {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) (γ : Kˣ) (h m : ℕ) :
    nonTorsionTreeCertStep sys hp f τ γ h m 0 = 0 :=
  rfl

lemma nonTorsionTreeCertStep_succ {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) (γ : Kˣ) (h m n : ℕ) :
    let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
    nonTorsionTreeCertStep sys hp f τ γ h m (n + 1) =
      nonTorsionTreeCertStep sys hp f τ γ h m n +
        ∑ k ∈ Finset.Icc 1 m, ∑ i : ZMod (p ^ n),
          RatFunc.C (nonTorsionHatCoeff sys hp f τ γ h m k n i) *
            (RatFunc.X - RatFunc.C (bouquetPole sys hp γ h n i : K))⁻¹ ^ k :=
  rfl

/-- Each partial certificate `nonTorsionTreeCertStep sys hp f τ γ h m n` lies in `K(x)_τ` when
`mahlerTreeOf p _ γ = τ` and `n ≤ h`. -/
lemma nonTorsionTreeCertStep_mem_treeSubspace {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} {γ : Kˣ}
    (hγ_tree : mahlerTreeOf p (by omega) γ = τ) {h m n : ℕ} (hn : n ≤ h) :
    nonTorsionTreeCertStep sys hp f τ γ h m n ∈ treeSubspace (by omega) τ := by
  have hp1 : 1 ≤ p := by omega
  induction n with
  | zero =>
    exact (treeSubspace hp1 τ).zero_mem
  | succ n ih =>
    rw [nonTorsionTreeCertStep_succ]
    refine (treeSubspace hp1 τ).add_mem (ih (Nat.le_of_succ_le hn)) ?_
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.sum_mem _ fun i _ ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [mem_treeSubspace_iff]
    refine ⟨isTreeRatFunc_C_mul_X_sub_C_inv_pow _ _ hk1, fun α hα ↦ ?_⟩
    obtain ⟨r, hr⟩ := (mem_poleSet_iff_exists_pfCoeff_ne_zero _ α).mp hα
    rw [pfCoeff_C_mul_X_sub_C_inv_pow _ _ hk1] at hr
    have hα_eq : α = bouquetPole sys hp γ h n i := by
      by_contra hne
      exact hr (ite_eq_right_iff.mpr fun hcond ↦ absurd hcond.1 hne)
    rw [hα_eq]
    exact (mahlerTreeOf_bouquetPole sys hp γ (Nat.le_of_succ_le hn) i).trans hγ_tree

/-- The inductive reduction identity `f_τ + Δ(g_τ^{(n)}) = \bar{f}_τ^{(n)}` for `0 ≤ n ≤ h`
(`eq:residues-induction1`). -/
theorem treeProj_add_mahlerDelta_nonTorsionTreeCertStep {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {f : RatFunc K} {τ : MahlerTree K p (by omega)}
    (hτ : ¬ IsTorsionTree τ)
    {γ : Kˣ} (hγ : γ ∈ singSupp (by omega) f τ)
    (hsub : singSupp (by omega) f τ ⊆ bouquet sys hp γ (nonTorsionHeight sys hp f τ))
    {n : ℕ} (hn : n ≤ nonTorsionHeight sys hp f τ) :
    let h := nonTorsionHeight sys hp f τ
    let m := nonTorsionMaxOrder hp f τ
    let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
    treeProj (by omega) τ f +
        mahlerDelta p (by omega) (nonTorsionTreeCertStep sys hp f τ γ h m n) =
      (∑ k ∈ Finset.Icc 1 m, ∑ s ∈ Finset.Icc (n + 1) h,
        let _ : NeZero (p ^ s) := ⟨pow_ne_zero s (by omega)⟩
        ∑ i : ZMod (p ^ s),
          RatFunc.C (nonTorsionCoeff sys hp f τ γ h k s i) *
            (RatFunc.X - RatFunc.C (bouquetPole sys hp γ h s i : K))⁻¹ ^ k) +
      (∑ k ∈ Finset.Icc 1 m, ∑ i : ZMod (p ^ n),
        RatFunc.C (nonTorsionHatCoeff sys hp f τ γ h m k n i) *
          (RatFunc.X - RatFunc.C (bouquetPole sys hp γ h n i : K))⁻¹ ^ k) := by
  dsimp only
  have hp1 : 1 ≤ p := by omega
  induction n with
  | zero =>
    let _ : NeZero (p ^ 0) := ⟨by simp⟩
    rw [nonTorsionTreeCertStep_zero, map_zero, add_zero, treeProj_eq_sum_bouquet sys hp hτ hγ hsub]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrange : Finset.range (nonTorsionHeight sys hp f τ + 1) =
        insert 0 (Finset.Icc 1 (nonTorsionHeight sys hp f τ)) := by
      ext s
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp), add_comm]
    rfl
  | succ n ih =>
    have hn_lt : n < nonTorsionHeight sys hp f τ := Nat.lt_of_succ_le hn
    let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
    let _ : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (by omega)⟩
    let h := nonTorsionHeight sys hp f τ
    let m := nonTorsionMaxOrder hp f τ
    let L : RatFunc K := ∑ k ∈ Finset.Icc 1 m, ∑ i : ZMod (p ^ n),
      RatFunc.C (nonTorsionHatCoeff sys hp f τ γ h m k n i) *
        (RatFunc.X - RatFunc.C (bouquetPole sys hp γ h n i : K))⁻¹ ^ k
    have hcert_succ :
        nonTorsionTreeCertStep sys hp f τ γ h m (n + 1) =
          nonTorsionTreeCertStep sys hp f τ γ h m n + L := rfl
    rw [hcert_succ, map_add, ← add_assoc, ih (Nat.le_of_succ_le hn), mahlerDelta_apply]
    have hcancel :
        ((∑ k ∈ Finset.Icc 1 m, ∑ s ∈ Finset.Icc (n + 1) h,
          let _ : NeZero (p ^ s) := ⟨pow_ne_zero s (by omega)⟩
          ∑ i : ZMod (p ^ s),
            RatFunc.C (nonTorsionCoeff sys hp f τ γ h k s i) *
              (RatFunc.X - RatFunc.C (bouquetPole sys hp γ h s i : K))⁻¹ ^ k) + L) +
          (mahlerOp p hp1 L - L) =
        (∑ k ∈ Finset.Icc 1 m, ∑ s ∈ Finset.Icc (n + 1) h,
          let _ : NeZero (p ^ s) := ⟨pow_ne_zero s (by omega)⟩
          ∑ i : ZMod (p ^ s),
            RatFunc.C (nonTorsionCoeff sys hp f τ γ h k s i) *
              (RatFunc.X - RatFunc.C (bouquetPole sys hp γ h s i : K))⁻¹ ^ k) +
          mahlerOp p hp1 L := by
      abel
    rw [hcancel]
    have hsplit_s :
        (∑ k ∈ Finset.Icc 1 m, ∑ s ∈ Finset.Icc (n + 1) h,
          let _ : NeZero (p ^ s) := ⟨pow_ne_zero s (by omega)⟩
          ∑ i : ZMod (p ^ s),
            RatFunc.C (nonTorsionCoeff sys hp f τ γ h k s i) *
              (RatFunc.X - RatFunc.C (bouquetPole sys hp γ h s i : K))⁻¹ ^ k) =
        (∑ k ∈ Finset.Icc 1 m, ∑ s ∈ Finset.Icc (n + 2) h,
          let _ : NeZero (p ^ s) := ⟨pow_ne_zero s (by omega)⟩
          ∑ i : ZMod (p ^ s),
            RatFunc.C (nonTorsionCoeff sys hp f τ γ h k s i) *
              (RatFunc.X - RatFunc.C (bouquetPole sys hp γ h s i : K))⁻¹ ^ k) +
        (∑ k ∈ Finset.Icc 1 m, ∑ i : ZMod (p ^ (n + 1)),
          RatFunc.C (nonTorsionCoeff sys hp f τ γ h k (n + 1) i) *
            (RatFunc.X - RatFunc.C (bouquetPole sys hp γ h (n + 1) i : K))⁻¹ ^ k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hIcc : Finset.Icc (n + 1) h = insert (n + 1) (Finset.Icc (n + 2) h) := by
        ext s
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), add_comm]
    rw [hsplit_s, add_assoc]
    congr 1
    rw [mahlerOp_sum_bouquet_layer sys hp γ hn_lt m
      (fun k i ↦ nonTorsionHatCoeff sys hp f τ γ h m k n i), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_mul, ← map_add, nonTorsionHatCoeff_succ]

/-- The non-torsion Mahler certificate `g_τ^{(h)} ∈ K(x)_τ` (`rem:tree-remainder`). -/
noncomputable def nonTorsionTreeCert {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) : RatFunc K := by
  classical
  exact if ¬ IsTorsionTree τ ∧ some τ ∈ mahlerSupp (Nat.le_of_succ_le hp) f then
    nonTorsionTreeCertStep sys hp f τ (nonTorsionAnchor sys hp f τ)
      (nonTorsionHeight sys hp f τ) (nonTorsionMaxOrder hp f τ)
      (nonTorsionHeight sys hp f τ)
  else 0

lemma nonTorsionTreeCert_of_cond {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    {f : RatFunc K} {τ : MahlerTree K p (by omega)}
    (hτ : ¬ IsTorsionTree τ) (hf : some τ ∈ mahlerSupp (by omega) f) :
    nonTorsionTreeCert sys hp f τ =
      nonTorsionTreeCertStep sys hp f τ (nonTorsionAnchor sys hp f τ)
        (nonTorsionHeight sys hp f τ) (nonTorsionMaxOrder hp f τ)
        (nonTorsionHeight sys hp f τ) := by
  classical
  dsimp only [nonTorsionTreeCert]; exact ite_eq_left ⟨hτ, hf⟩

lemma nonTorsionTreeCert_of_not_cond {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega))
    (h : ¬ (¬ IsTorsionTree τ ∧ some τ ∈ mahlerSupp (by omega) f)) :
    nonTorsionTreeCert sys hp f τ = 0 := by
  classical
  dsimp only [nonTorsionTreeCert]; exact ite_eq_right h

/-- The non-torsion Mahler remainder `\bar{f}_τ^{(h)} = f_τ + Δ(g_τ^{(h)})`
(`rem:tree-remainder`, `eq:last-f-bar`). -/
@[expose] noncomputable def nonTorsionTreeRem {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) : RatFunc K :=
  treeProj (by omega) τ f + mahlerDelta p (by omega) (nonTorsionTreeCert sys hp f τ)

lemma nonTorsionTreeRem_def {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    nonTorsionTreeRem sys hp f τ =
      treeProj (by omega) τ f + mahlerDelta p (by omega) (nonTorsionTreeCert sys hp f τ) :=
  rfl

lemma nonTorsionTreeCert_mem_treeSubspace {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    nonTorsionTreeCert sys hp f τ ∈ treeSubspace (by omega) τ := by
  classical
  have hp1 : 1 ≤ p := by omega
  dsimp only [nonTorsionTreeCert]
  split_ifs with hcond
  · exact nonTorsionTreeCertStep_mem_treeSubspace sys hp f
      ((mem_singSupp_iff hp1 f τ _).mp (nonTorsionAnchor_mem_singSupp sys hp hcond.1 hcond.2)).2
      le_rfl
  · exact (treeSubspace hp1 τ).zero_mem

lemma nonTorsionTreeRem_mem_treeSubspace {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    nonTorsionTreeRem sys hp f τ ∈ treeSubspace (by omega) τ := by
  have hp1 : 1 ≤ p := by omega
  rw [nonTorsionTreeRem, mahlerDelta_apply, sub_eq_add_neg]
  refine (treeSubspace hp1 τ).add_mem (treeProj_mem_treeSubspace hp1 τ f) ?_
  refine (treeSubspace hp1 τ).add_mem ?_
    ((treeSubspace hp1 τ).neg_mem (nonTorsionTreeCert_mem_treeSubspace sys hp f τ))
  exact mahlerOp_mem_treeSubspace hp1 (nonTorsionTreeCert_mem_treeSubspace sys hp f τ)

/-- Explicit partial fraction expansion of `\bar{f}_τ^{(h)}` in terms of the non-torsion Mahler
discrete residues `dres(f, τ, k)` (`eq:last-f-bar`). -/
theorem nonTorsionTreeRem_eq_sum_nonTorsionResidue {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} (hτ : ¬ IsTorsionTree τ) :
    nonTorsionTreeRem sys hp f τ =
      ∑ k ∈ Finset.Icc 1 (nonTorsionMaxOrder hp f τ),
        ∑ α ∈ (nonTorsionResidue sys hp f τ k).support,
          RatFunc.C (nonTorsionResidue sys hp f τ k α) *
            (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k := by
  classical
  have hp1 : 1 ≤ p := by omega
  by_cases hf : some τ ∈ mahlerSupp hp1 f
  · set h := nonTorsionHeight sys hp f τ
    set m := nonTorsionMaxOrder hp f τ
    set γ₀ := nonTorsionAnchor sys hp f τ
    let _ : NeZero (p ^ h) := ⟨pow_ne_zero h (by omega)⟩
    have hcond : ¬ IsTorsionTree τ ∧ some τ ∈ mahlerSupp hp1 f := ⟨hτ, hf⟩
    have hγ₀_sing : γ₀ ∈ singSupp hp1 f τ := nonTorsionAnchor_mem_singSupp sys hp hτ hf
    have hγ₀_sub : singSupp hp1 f τ ⊆ bouquet sys hp γ₀ h :=
      singSupp_subset_bouquet_nonTorsionAnchor sys hp hτ hf
    have hrem_eq :
        nonTorsionTreeRem sys hp f τ =
          ∑ k ∈ Finset.Icc 1 m, ∑ i : ZMod (p ^ h),
            RatFunc.C (nonTorsionHatCoeff sys hp f τ γ₀ h m k h i) *
              (RatFunc.X - RatFunc.C (bouquetPole sys hp γ₀ h h i : K))⁻¹ ^ k := by
      rw [nonTorsionTreeRem, nonTorsionTreeCert_of_cond sys hp hτ hf,
        treeProj_add_mahlerDelta_nonTorsionTreeCertStep sys hp hτ hγ₀_sing hγ₀_sub le_rfl]
      have hempty :
          Finset.Icc (nonTorsionHeight sys hp f τ + 1) (nonTorsionHeight sys hp f τ) = ∅ :=
        Finset.Icc_eq_empty (by omega)
      simp only [hempty, Finset.sum_empty, Finset.sum_const_zero, zero_add]; rfl
    rw [hrem_eq]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
    let imgSet : Finset Kˣ :=
      Finset.univ.image (fun i : ZMod (p ^ h) ↦ bouquetPole sys hp γ₀ h h i)
    have hsupp_sub : (nonTorsionResidue sys hp f τ k).support ⊆ imgSet := fun α hα ↦ by
      obtain ⟨i, rfl⟩ :=
        (mem_nonTorsionResidue_support_imp sys hp hτ hf hγ₀_sing hγ₀_sub hα).1
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have himg_sum :
        (∑ i : ZMod (p ^ h),
          RatFunc.C (nonTorsionHatCoeff sys hp f τ γ₀ h m k h i) *
            (RatFunc.X - RatFunc.C (bouquetPole sys hp γ₀ h h i : K))⁻¹ ^ k) =
        ∑ α ∈ imgSet,
          RatFunc.C (nonTorsionResidue sys hp f τ k α) *
            (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k := by
      rw [Finset.sum_image fun i₁ _ i₂ _ heq ↦
        (bouquetPole_eq_iff_of_same_level sys hp γ₀ h h i₁ i₂).mp heq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [nonTorsionResidue_apply_of_subset_bouquet sys hp hτ hf hγ₀_sing hγ₀_sub hk1 hkm i]
    rw [himg_sum]
    symm
    refine Finset.sum_subset hsupp_sub fun α _ hnot_supp ↦ ?_
    simp [Finsupp.notMem_support_iff.mp hnot_supp]
  · have hsing_empty : singSupp hp1 f τ = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun α hα ↦
        hf ((mem_mahlerSupp_some_iff hp1 f τ).mpr ⟨α, hα⟩)
    have hrem0 : nonTorsionTreeRem sys hp f τ = 0 := by
      rw [nonTorsionTreeRem, treeProj_apply, hsing_empty, Finset.sum_empty,
        nonTorsionTreeCert_of_not_cond sys hp _ τ (fun h ↦ absurd h.2 hf), map_zero, add_zero]
    rw [hrem0]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [nonTorsionResidue_eq_zero_of_notMem_mahlerSupp sys hp f hf k, Finsupp.support_zero,
      Finset.sum_empty]

/-- `\bar{f}_τ^{(h)} = 0` if and only if `dres(f, τ, k) = 0` for all `k : ℕ`
(`prop:tree-residues`, non-torsion branch). -/
theorem nonTorsionTreeRem_eq_zero_iff {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} (hτ : ¬ IsTorsionTree τ) :
    nonTorsionTreeRem sys hp f τ = 0 ↔ ∀ k : ℕ, nonTorsionResidue sys hp f τ k = 0 := by
  classical
  constructor
  · intro hrem0 k
    rcases eq_or_ne k 0 with rfl | hk0
    · exact nonTorsionResidue_eq_zero_of_zero sys hp f τ
    · by_cases hkm : k ≤ nonTorsionMaxOrder hp f τ
      · ext α
        rw [Finsupp.zero_apply]
        have hpf0 : pfCoeff (nonTorsionTreeRem sys hp f τ) α k = 0 := by rw [hrem0, pfCoeff_zero]
        rw [nonTorsionTreeRem_eq_sum_nonTorsionResidue sys hp f hτ, pfCoeff_sum] at hpf0
        simp_rw [pfCoeff_sum] at hpf0
        rw [Finset.sum_eq_single k] at hpf0
        · by_cases hα : α ∈ (nonTorsionResidue sys hp f τ k).support
          · rw [Finset.sum_eq_single α] at hpf0
            · rw [pfCoeff_C_mul_X_sub_C_inv_pow _ _ (by omega)] at hpf0; simpa using hpf0
            · intro β _ hne
              rw [pfCoeff_C_mul_X_sub_C_inv_pow _ _ (by omega)]
              exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne.symm
            · exact fun hnot ↦ absurd hα hnot
          · exact Finsupp.notMem_support_iff.mp hα
        · intro r hr hne
          refine Finset.sum_eq_zero fun β _ ↦ ?_
          rw [pfCoeff_C_mul_X_sub_C_inv_pow _ _ (Finset.mem_Icc.mp hr).1]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne.symm
        · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, hkm⟩) hnot
      · exact nonTorsionResidue_eq_zero_of_lt sys hp f τ (by omega)
  · intro hall
    rw [nonTorsionTreeRem_eq_sum_nonTorsionResidue sys hp f hτ]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hall k, Finsupp.support_zero, Finset.sum_empty]

/-- For a non-torsion Mahler tree `τ`, the component `f_τ` is Mahler summable if and only if
`dres(f, τ, k) = 0` for every `k : ℕ` (`prop:tree-residues`, non-torsion case). -/
theorem isMahlerSummable_treeProj_iff_of_not_isTorsionTree {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} (hτ : ¬ IsTorsionTree τ) :
    IsMahlerSummable p (by omega) (treeProj (by omega) τ f) ↔
      ∀ k : ℕ, nonTorsionResidue sys hp f τ k = 0 := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hsumm_iff :
      IsMahlerSummable p hp1 (treeProj hp1 τ f) ↔
        IsMahlerSummable p hp1 (nonTorsionTreeRem sys hp f τ) :=
    ⟨fun ⟨g, hg⟩ ↦ ⟨g + nonTorsionTreeCert sys hp f τ, by rw [map_add, hg, nonTorsionTreeRem]⟩,
     fun ⟨g, hg⟩ ↦ ⟨g - nonTorsionTreeCert sys hp f τ,
       by rw [map_sub, hg, nonTorsionTreeRem, add_sub_cancel_right]⟩⟩
  rw [hsumm_iff, ← nonTorsionTreeRem_eq_zero_iff sys hp f hτ]
  constructor
  · intro hsumm
    by_contra hrem_ne
    have hrem_mem := (mem_treeSubspace_iff hp1 τ _).mp
      (nonTorsionTreeRem_mem_treeSubspace sys hp f τ)
    have hsupp_ne : (mahlerSupp hp1 (nonTorsionTreeRem sys hp f τ)).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
        hrem_ne ((mahlerSupp_eq_empty_iff hp1 _).mp hemp)
    obtain ⟨pt, hpt⟩ := hsupp_ne
    have hpt_tau : pt = some τ := by
      cases pt with
      | none =>
        rw [mem_mahlerSupp_none_iff, laurentPart_of_isTreeRatFunc hrem_mem.1] at hpt
        exact absurd rfl hpt
      | some τ' =>
        obtain ⟨α, hα⟩ := (mem_mahlerSupp_some_iff hp1 _ τ').mp hpt
        rw [mem_singSupp_iff] at hα; rw [← hα.2, hrem_mem.2 α hα.1]
    subst hpt_tau
    have hdisp_ne : mahlerDisp hp (nonTorsionTreeRem sys hp f τ) (some τ) ≠ 0 :=
      mahlerDisp_ne_zero_of_isMahlerSummable hp hsumm hpt
    have hdisp_zero : mahlerDisp hp (nonTorsionTreeRem sys hp f τ) (some τ) = 0 := by
      rw [mahlerDisp_some]
      have hdisj :
          ¬ ((singSupp hp1 (nonTorsionTreeRem sys hp f τ) τ : Set Kˣ) ∩
            mahlerCycle τ).Nonempty := by
        rw [(mahlerCycle_eq_empty_iff hp τ).mpr hτ, Set.inter_empty]; exact Set.not_nonempty_empty
      obtain ⟨d_max, ⟨α₀, hα₀_sing, hα₀d_sing⟩, _, hd_eq⟩ :=
        exists_max_treeDisp_of_disjoint_mahlerCycle hp
          ((mem_mahlerSupp_some_iff hp1 _ τ).mp hpt) hdisj
      rw [hd_eq]
      suffices hd0 : d_max = 0 by subst hd0; rfl
      have hf_supp : some τ ∈ mahlerSupp hp1 f := by
        by_contra hf_not
        exact hrem_ne ((nonTorsionTreeRem_eq_zero_iff sys hp f hτ).mpr
          fun k ↦ nonTorsionResidue_eq_zero_of_notMem_mahlerSupp sys hp f hf_not k)
      set h := nonTorsionHeight sys hp f τ
      set γ₀ := nonTorsionAnchor sys hp f τ
      have hγ₀_sing : γ₀ ∈ singSupp hp1 f τ := nonTorsionAnchor_mem_singSupp sys hp hτ hf_supp
      have hγ₀_sub : singSupp hp1 f τ ⊆ bouquet sys hp γ₀ h :=
        singSupp_subset_bouquet_nonTorsionAnchor sys hp hτ hf_supp
      have hγ₀_not_fin : ¬ IsOfFinOrder γ₀ := by
        intro hfin; apply hτ
        rw [← ((mem_singSupp_iff hp1 f τ γ₀).mp hγ₀_sing).2, isTorsionTree_mahlerTreeOf_iff]
        exact hfin
      have hpow_h : ∀ β ∈ singSupp hp1 (nonTorsionTreeRem sys hp f τ) τ,
          β ^ (p ^ h) = γ₀ ^ (p ^ h) := by
        intro β hβ
        have hβ_pole : β ∈ poleSet (nonTorsionTreeRem sys hp f τ) :=
          ((mem_singSupp_iff hp1 _ τ β).mp hβ).1
        obtain ⟨k, hk⟩ := (mem_poleSet_iff_exists_pfCoeff_ne_zero _ β).mp hβ_pole
        rw [nonTorsionTreeRem_eq_sum_nonTorsionResidue sys hp f hτ, pfCoeff_sum] at hk
        obtain ⟨r, hr, hkr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
        rw [pfCoeff_sum] at hkr
        obtain ⟨δ, hδ_supp, hδ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hkr
        rw [pfCoeff_C_mul_X_sub_C_inv_pow _ _ (Finset.mem_Icc.mp hr).1] at hδ_ne
        have hβ_eq_δ : β = δ := by
          by_contra hne; exact hδ_ne (ite_eq_right_iff.mpr fun hcond ↦ absurd hcond.1 hne)
        rw [hβ_eq_δ]
        exact (mem_nonTorsionResidue_support_imp sys hp hτ hf_supp hγ₀_sing hγ₀_sub hδ_supp).2.1
      have hpow_tot : γ₀ ^ (p ^ (h + d_max)) = γ₀ ^ (p ^ h) := by
        calc γ₀ ^ (p ^ (h + d_max)) = (γ₀ ^ (p ^ h)) ^ (p ^ d_max) := by rw [pow_add, pow_mul]
          _ = (α₀ ^ (p ^ h)) ^ (p ^ d_max) := by rw [hpow_h α₀ hα₀_sing]
          _ = (α₀ ^ (p ^ d_max)) ^ (p ^ h) := by rw [← pow_mul, mul_comm (p ^ h), pow_mul]
          _ = γ₀ ^ (p ^ h) := hpow_h (α₀ ^ (p ^ d_max)) hα₀d_sing
      have hexp := pow_prime_pow_injective_of_not_isOfFinOrder hp hγ₀_not_fin hpow_tot
      omega
    exact hdisp_ne hdisp_zero
  · intro hrem0; rw [hrem0]; exact ⟨0, map_zero _⟩

end NonTorsionReductionAndSummability
attribute [nolint defsWithUnderscore] bouquetPole bouquet nonTorsionHeight nonTorsionAnchor
  nonTorsionMaxOrder nonTorsionCoeff nonTorsionHatCoeff nonTorsionResidue nonTorsionTreeCertStep
  nonTorsionTreeCert nonTorsionTreeRem
end Papers.arxiv_2202_09805
