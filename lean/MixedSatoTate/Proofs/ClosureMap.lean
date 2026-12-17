-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedSatoTate.Defs
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Minimal

/-!
# Stable closures under surjections, and the `p`-group case of `A_y`

Proofs of `sec4_1_map` and `sec3_7_p_group`.

In a finite group the family of subgroups of `U` that are subnormal in `U` and contain `y` is
closed under intersection, so a minimal member exists and equals the infimum: the stable closure
`S_U(y)` is itself subnormal in `U` and contains `y`. Under a surjection `f`, the image of a
subnormal subgroup is subnormal and the preimage of a subnormal subgroup is subnormal, which gives
both inclusions of `f(S(s)) = S(f s)`.

For a normal `p`-subgroup `N` and a `p`-element `y`, `N ⟨y⟩` is a `p`-group, hence nilpotent, hence
satisfies the normalizer condition, so every subgroup of it is subnormal; in particular `⟨y⟩` is,
and `A_y = ⟨y⟩`.
-/

@[expose] public section

namespace MixedSatoTate

section StableClosure

variable {G : Type*} [Group G]

/-- The family whose infimum defines `stableClosure U y`. -/
private def closureFamily (U : Subgroup G) (y : G) : Set (Subgroup G) :=
  {H : Subgroup G | H ≤ U ∧ (H.subgroupOf U).IsSubnormal ∧ y ∈ H}

private theorem stableClosure_eq_sInf (U : Subgroup G) (y : G) :
    stableClosure U y = sInf (closureFamily U y) := rfl

private theorem subgroupOf_inf_eq (H K U : Subgroup G) :
    (H ⊓ K).subgroupOf U = H.subgroupOf U ⊓ K.subgroupOf U := by
  ext x
  simp [Subgroup.mem_subgroupOf]

private theorem closureFamily_inf {U H K : Subgroup G} {y : G}
    (hH : H ∈ closureFamily U y) (hK : K ∈ closureFamily U y) :
    H ⊓ K ∈ closureFamily U y := by
  refine ⟨inf_le_left.trans hH.1, ?_, ⟨hH.2.2, hK.2.2⟩⟩
  rw [subgroupOf_inf_eq]
  exact hH.2.1.inf hK.2.1

private theorem self_mem_closureFamily {U : Subgroup G} {y : G} (hy : y ∈ U) :
    U ∈ closureFamily U y := by
  refine ⟨le_rfl, ?_, hy⟩
  rw [Subgroup.subgroupOf_self]
  exact Subgroup.IsSubnormal.top

private theorem finite_subgroup [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

/-- In a finite group, `stableClosure U y` (for `y ∈ U`) is itself a member of the family: it lies
in `U`, is subnormal in `U`, and contains `y`. -/
private theorem stableClosure_mem [Finite G] {U : Subgroup G} {y : G} (hy : y ∈ U) :
    stableClosure U y ∈ closureFamily U y := by
  have := finite_subgroup (G := G)
  obtain ⟨M, hM⟩ := exists_minimal_of_wellFoundedLT (· ∈ closureFamily U y)
    ⟨U, self_mem_closureFamily hy⟩
  have hEq : stableClosure U y = M := by
    refine le_antisymm (sInf_le hM.1) (le_sInf fun H hH => ?_)
    have hle : M ≤ M ⊓ H := hM.2 (closureFamily_inf hM.1 hH) inf_le_left
    exact hle.trans inf_le_right
  rw [hEq]
  exact hM.1

private theorem isSubnormal_of_subgroupOf_top {H : Subgroup G}
    (h : (H.subgroupOf ⊤).IsSubnormal) : H.IsSubnormal :=
  Subgroup.IsSubnormal.trans le_top h Subgroup.IsSubnormal.top

private theorem mem_closureFamily_top {H : Subgroup G} {y : G} (hH : H.IsSubnormal)
    (hy : y ∈ H) : H ∈ closureFamily ⊤ y :=
  ⟨le_top, hH.subgroupOf, hy⟩

end StableClosure

/-- §4.1: the stable closure maps onto the stable closure under every surjection. -/
theorem sec4_1_map_proof {G G' : Type*} [Group G] [Group G'] [Finite G] [Finite G'] {f : G →* G'}
    (hf : Function.Surjective f) (s : G) :
    (stableClosure ⊤ s).map f = stableClosure ⊤ (f s) := by
  have hS := stableClosure_mem (U := (⊤ : Subgroup G)) (y := s) (Subgroup.mem_top s)
  have hS' := stableClosure_mem (U := (⊤ : Subgroup G')) (y := f s) (Subgroup.mem_top (f s))
  refine le_antisymm ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap, stableClosure_eq_sInf ⊤ s]
    refine sInf_le (mem_closureFamily_top ?_ ?_)
    · exact (isSubnormal_of_subgroupOf_top hS'.2.1).comap f
    · exact hS'.2.2
  · rw [stableClosure_eq_sInf ⊤ (f s)]
    refine sInf_le (mem_closureFamily_top ?_ ?_)
    · exact (isSubnormal_of_subgroupOf_top hS.2.1).map hf
    · exact Subgroup.mem_map_of_mem f hS.2.2

section PGroup

variable {P : Type*} [Group P]

/-- In a finite `p`-group every subgroup is subnormal. -/
private theorem isSubnormal_of_isPGroup [Finite P] {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P)
    (H : Subgroup P) : H.IsSubnormal := by
  have := hP.isNilpotent
  have := finite_subgroup (G := P)
  have hnc : NormalizerCondition P := Group.normalizerCondition_of_isNilpotent
  refine WellFounded.induction (wellFounded_gt (α := Subgroup P)) H ?_
  intro K ih
  rcases eq_or_ne K ⊤ with rfl | hne
  · exact Subgroup.IsSubnormal.top
  · have hlt : K < Subgroup.normalizer (K : Set P) := hnc K hne.lt_top
    exact Subgroup.IsSubnormal.step K _ Subgroup.le_normalizer (ih _ hlt)
      Subgroup.normal_in_normalizer

end PGroup

/-- §3.7: if `N` is a normal `p`-subgroup and `y` a `p`-element, then `N⟨y⟩` is a `p`-group
and `A_y = ⟨y⟩`. -/
theorem sec3_7_p_group_proof {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal] {p : ℕ}
    [Fact p.Prime] (hN : IsPGroup p N) {y : G} (hy : ∃ k : ℕ, orderOf y = p ^ k) :
    IsPGroup p (N ⊔ Subgroup.zpowers y : Subgroup G) ∧ hullA N y = Subgroup.zpowers y := by
  obtain ⟨k, hk⟩ := hy
  have hY : IsPGroup p (Subgroup.zpowers y) :=
    IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk])
  have hU : IsPGroup p (N ⊔ Subgroup.zpowers y : Subgroup G) := hN.to_sup_of_normal_left hY
  refine ⟨hU, le_antisymm ?_ ?_⟩
  · refine sInf_le ⟨le_sup_right, ?_, Subgroup.mem_zpowers y⟩
    exact isSubnormal_of_isPGroup hU _
  · refine le_sInf fun H hH => ?_
    exact Subgroup.zpowers_le.mpr hH.2.2

end MixedSatoTate
