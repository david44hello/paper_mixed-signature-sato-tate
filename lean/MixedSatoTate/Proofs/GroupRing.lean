-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedSatoTate.Defs
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.QuotientGroup

/-!
# The group-ring identity (4.2)

Proof of `formula_4_2`. In a group `V` of order `p²` in which every element has order dividing
`p`, each non-identity element `v` lies in exactly one subgroup of order `p`, namely `⟨v⟩`.
Counting pairs `(v, B)` with `v ∈ B` then shows there are `p + 1` such subgroups. Comparing
coefficients, `∑_{|B| = p} N_B - N_V = p · 1` in `ℤ[V]`.
-/

@[expose] public section

namespace MixedSatoTate

/-- (4.2): in a plane `V` of order `p²` (every element of order dividing `p`),
`∑_{B ≤ V, |B| = p} N_B - N_V = p · 1` in the integral group ring. -/
theorem formula_4_2_proof {V : Type*} [CommGroup V] [Fintype V] {p : ℕ} (hp : p.Prime)
    (hcard : Fintype.card V = p ^ 2) (hexp : ∀ v : V, v ^ p = 1) :
    (∑ᶠ B ∈ {B : Subgroup V | Nat.card B = p}, orbitSum B) - orbitSum (⊤ : Subgroup V) =
      (p : MonoidAlgebra ℤ V) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Subgroup V) := Finite.of_injective _ SetLike.coe_injective
  have hfin : {B : Subgroup V | Nat.card B = p}.Finite := Set.toFinite _
  set S := hfin.toFinset with hS
  have hmemS : ∀ B, B ∈ S ↔ Nat.card B = p := by intro B; simp [hS]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← hS]
  have hord : ∀ v : V, v ≠ 1 → orderOf v = p := fun v hv => orderOf_eq_prime (hexp v) hv
  have hcount : ∀ v : V, v ≠ 1 → S.filter (fun B => v ∈ B) = {Subgroup.zpowers v} := by
    intro v hv
    ext B
    simp only [Finset.mem_filter, Finset.mem_singleton, hmemS]
    constructor
    · rintro ⟨hB, hvB⟩
      symm
      apply Subgroup.eq_of_le_of_card_ge
      · exact Subgroup.zpowers_le.mpr hvB
      · rw [hB, Nat.card_zpowers, hord v hv]
    · rintro rfl
      exact ⟨by rw [Nat.card_zpowers, hord v hv], Subgroup.mem_zpowers v⟩
  have hone : S.filter (fun B => (1 : V) ∈ B) = S :=
    Finset.filter_true_of_mem (fun B _ => Subgroup.one_mem B)
  have hS_card : S.card = p + 1 := by
    have hdc : ∑ v : V, (S.filter (fun B => v ∈ B)).card = S.card * p := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_const_nat
      intro B hB
      rw [← Finset.card_filter, ← (hmemS B).1 hB, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    have hdc2 : ∑ v : V, (S.filter (fun B => v ∈ B)).card = S.card + (p ^ 2 - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : V)), hone]
      congr 1
      rw [Finset.sum_congr rfl (g := fun _ => 1) ?_]
      · rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, hcard]
      · intro v hv
        rw [hcount v (Finset.ne_of_mem_erase hv), Finset.card_singleton]
    have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
    have h2 := hp.two_le
    have heq := hdc.symm.trans hdc2
    zify [h1] at heq
    have hprod : ((S.card : ℤ) - (p + 1)) * ((p : ℤ) - 1) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hprod with h | h
    · omega
    · omega
  have hsum : ∑ B ∈ S, orbitSum B =
      ∑ v : V, (S.filter (fun B => v ∈ B)).card • MonoidAlgebra.of ℤ V v := by
    simp only [orbitSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const]
  have htop : orbitSum (⊤ : Subgroup V) = ∑ v : V, MonoidAlgebra.of ℤ V v := by
    simp [orbitSum]
  rw [hsum, htop, ← Finset.sum_sub_distrib, Finset.sum_eq_single (1 : V)]
  · rw [hone, hS_card, map_one, succ_nsmul, add_sub_cancel_right, nsmul_one]
  · intro v _ hv
    rw [hcount v hv, Finset.card_singleton, one_smul, sub_self]
  · intro h
    exact absurd (Finset.mem_univ _) h

end MixedSatoTate
