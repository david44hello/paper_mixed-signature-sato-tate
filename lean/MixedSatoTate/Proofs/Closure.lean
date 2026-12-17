-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedSatoTate.Defs
public import Mathlib.GroupTheory.Solvable

@[expose] public section
namespace MixedSatoTate
open Subgroup

variable {G : Type*} [Group G]

/-! ## Stable closures inside an ambient group -/

/-- One round of conjugation computes the normal closure in the current subgroup. -/
lemma map_internal_normalClosure (A : Subgroup G) {s : G} (hs : s ∈ A) :
    (normalClosure {(⟨s, hs⟩ : A)}).map A.subtype =
      Subgroup.closure {x | ∃ a ∈ A, x = a * s * a⁻¹} := by
  rw [normalClosure, MonoidHom.map_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨_, rfl, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hb
    obtain ⟨a, rfl⟩ := isConj_iff.mp hc
    exact ⟨a, a.property, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, Group.mem_conjugatesOfSet_iff.mpr
      ⟨_, rfl, isConj_iff.mpr ⟨(⟨a, ha⟩ : A), rfl⟩⟩, rfl⟩

private lemma mem_iter {U : Subgroup G} {s : G} (hs : s ∈ U) (n : ℕ) :
    s ∈ iterClosure U s n := by
  cases n with
  | zero => exact hs
  | succ n =>
    rw [iterClosure]
    exact subset_closure ⟨1, one_mem _, by simp⟩

private lemma iter_antitone {U : Subgroup G} {s : G} (hs : s ∈ U) :
    Antitone (iterClosure U s) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [iterClosure, ← map_internal_normalClosure _ (mem_iter hs n)]
  exact map_subtype_le _

/-- Each term is subnormal in the starting group. -/
private lemma iter_subnormal {U : Subgroup G} {s : G} (hs : s ∈ U) (n : ℕ) :
    ((iterClosure U s n).subgroupOf U).IsSubnormal := by
  induction n with
  | zero => simp [iterClosure]
  | succ n ih =>
    have hle : iterClosure U s n ≤ U := iter_antitone hs (Nat.zero_le n)
    have hn : ((iterClosure U s (n + 1)).subgroupOf (iterClosure U s n)).Normal := by
      rw [iterClosure, ← map_internal_normalClosure _ (mem_iter hs n), subgroupOf,
        comap_map_eq_self_of_injective (subtype_injective _)]
      infer_instance
    refine IsSubnormal.step _ _ (subgroupOf_mono U (iter_antitone hs n.le_succ)) ih ?_
    exact hn.comap (subgroupOfEquivOfLe hle).toMonoidHom

/-- Restrict a subnormal chain to the ambient group of the iteration. -/
lemma stable_le_of_subnormal {U H : Subgroup G} {s : G} (hs : s ∈ U) (hsH : s ∈ H)
    (hH : (H.subgroupOf U).IsSubnormal) : stableClosure U s ≤ H := by
  have hEq : (H ⊓ U).subgroupOf U = H.subgroupOf U := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.property⟩⟩
  exact (sInf_le (s := {K : Subgroup G | K ≤ U ∧ (K.subgroupOf U).IsSubnormal ∧ s ∈ K})
    (a := H ⊓ U) ⟨inf_le_right, hEq.symm ▸ hH, hsH, hs⟩).trans inf_le_left

/-- A normal generator in a subgroup forces inclusion in each subnormal subgroup containing it.
Follow the subnormal chain down, taking conjugates at each step. -/
lemma le_of_normal_generator {U A H : Subgroup G} {s : G} (hA : A ≤ U) (hs : s ∈ U)
    (hgen : Subgroup.closure {x | ∃ a ∈ A, x = a * s * a⁻¹} = A)
    (hH : (H.subgroupOf U).IsSubnormal) (hsH : s ∈ H) : A ≤ H := by
  suffices ∀ K : Subgroup U, K.IsSubnormal → (⟨s, hs⟩ : U) ∈ K → A.subgroupOf U ≤ K from
    fun a ha => this _ hH hsH (show (⟨a, hA ha⟩ : U) ∈ A.subgroupOf U from ha)
  intro K hK
  induction hK with
  | top => exact fun _ => le_top
  | step J K hJK _ hn ih =>
    intro hJ
    have hAK := ih (hJK hJ)
    have hincl : A ≤ J.map U.subtype := by
      rw [← hgen, Subgroup.closure_le]
      rintro x ⟨a, ha, rfl⟩
      let b : U := ⟨a, hA ha⟩
      have hb : b ∈ K := hAK (show b ∈ A.subgroupOf U from ha)
      exact ⟨_, (mem_normalizer_iff.mp
        ((normal_subgroupOf_iff_le_normalizer hJK).mp hn hb) _).mp hJ, rfl⟩
    exact (subgroupOf_mono U hincl).trans
      (comap_map_eq_self_of_injective U.subtype_injective J).le

theorem sec1_2_iteration_proof {G : Type*} [Group G] [Finite G] (U : Subgroup G) {s : G}
    (hs : s ∈ U) :
    ∃ n : ℕ, ∀ m, n ≤ m → iterClosure U s m = stableClosure U s := by
  let : Finite (Subgroup G) := Finite.of_injective (fun H => (H : Set G)) SetLike.coe_injective
  have ha := iter_antitone hs
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ :=
    (Set.toFinite (Set.range (iterClosure U s))).exists_minimal (Set.range_nonempty _)
  have he (m : ℕ) (hm : n ≤ m) : iterClosure U s m = iterClosure U s n :=
    le_antisymm (ha hm) (hmin (Set.mem_range_self m) (ha hm))
  refine ⟨n, fun m hm => (he m hm).trans ?_⟩
  refine le_antisymm ?_ (stable_le_of_subnormal hs (mem_iter hs n) (iter_subnormal hs n))
  apply le_sInf
  rintro H ⟨_, hH, hsH⟩
  exact le_of_normal_generator (ha (Nat.zero_le n)) hs (he (n+1) n.le_succ) hH hsH

theorem sec4_1_closure_proof {G : Type*} [Group G] [Finite G] (U : Subgroup G) {s : G}
    (hs : s ∈ U) :
    stableClosure U s ≤ U ∧ ((stableClosure U s).subgroupOf U).IsSubnormal ∧
      s ∈ stableClosure U s ∧
      (∀ H : Subgroup G, H ≤ U → (H.subgroupOf U).IsSubnormal → s ∈ H →
        stableClosure U s ≤ H) ∧
      Subgroup.closure {x | ∃ a ∈ stableClosure U s, x = a * s * a⁻¹} = stableClosure U s := by
  obtain ⟨n, hn⟩ := sec1_2_iteration_proof U hs
  have he := hn n le_rfl
  have hgen := hn (n + 1) n.le_succ
  rw [iterClosure, he] at hgen
  refine ⟨?_, ?_, ?_, fun H _ hH hsH => stable_le_of_subnormal hs hsH hH, hgen⟩
  · rw [← he]
    exact iter_antitone hs (Nat.zero_le n)
  · rw [← he]
    exact iter_subnormal hs n
  · rw [← he]
    exact mem_iter hs n

theorem sec4_1_subnormal_normal_generator_proof {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.IsSubnormal) {x : G} (hx : x ∈ H) (hgen : Subgroup.normalClosure {x} = ⊤) :
    H = ⊤ := by
  by_contra hne
  obtain ⟨K, hn, hle, hlt⟩ := hH.exists_normal_and_le_and_lt_top_of_ne hne
  apply hlt.not_ge
  rw [← hgen]
  exact normalClosure_le_normal (Set.singleton_subset_iff.mpr (hle hx))

theorem sec4_1_normal_generator_proof {G : Type*} [Group G] [Group.IsSolvable G] (x : G) :
    Subgroup.normalClosure {x} = ⊤ ↔ Subgroup.zpowers x ⊔ commutator G = ⊤ := by
  constructor
  · intro hgen
    have hn : (zpowers x ⊔ _root_.commutator G).Normal :=
      Normal.of_commutator_le G le_sup_right
    apply top_unique
    rw [← hgen]
    exact normalClosure_le_normal (Set.singleton_subset_iff.mpr
      ((le_sup_left : zpowers x ≤ zpowers x ⊔ _root_.commutator G) (mem_zpowers x)))
  · intro hgen
    let K := normalClosure ({x} : Set G)
    change K = ⊤
    by_contra hne
    have : Nontrivial (G ⧸ K) := QuotientGroup.nontrivial_iff.mpr hne
    have htriv : (zpowers x).map (QuotientGroup.mk' K) = ⊥ := by
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk', zpowers_le]
      exact subset_normalClosure (Set.mem_singleton x)
    have h := congrArg (Subgroup.map (QuotientGroup.mk' K)) hgen
    rw [Subgroup.map_sup, htriv, bot_sup_eq, map_commutator_of_surjective (QuotientGroup.mk'_surjective K),
      map_top_of_surjective _ (QuotientGroup.mk'_surjective K)] at h
    exact (Group.IsSolvable.commutator_lt_top_of_nontrivial (G ⧸ K)).ne h

/-- Mapping a closure into another ambient group sends it into the closure of the image.
The comparison follows by pulling back each subnormal subgroup. -/
lemma stable_map_le {G' : Type*} [Group G'] {U : Subgroup G} {V : Subgroup G'} (f : G →* G')
    (huv : U.map f ≤ V) {s : G} (hs : s ∈ U) :
    (stableClosure U s).map f ≤ stableClosure V (f s) := by
  apply le_sInf
  rintro H ⟨_, hH, hsH⟩
  apply map_le_iff_le_comap.mpr
  let φ : U →* V := (f.comp U.subtype).codRestrict V
    (fun a => huv (mem_map_of_mem f a.property))
  exact stable_le_of_subnormal hs (show s ∈ H.comap f from hsH) (hH.comap φ)

lemma stable_mono {U V : Subgroup G} (huv : U ≤ V) {s : G} (hs : s ∈ U) :
    stableClosure U s ≤ stableClosure V s := by
  simpa using stable_map_le (V := V) (MonoidHom.id G) (by simpa using huv) hs

theorem sec4_1_subgroup_proof {G : Type*} [Group G] [Finite G] {H : Subgroup G} {s : G}
    (hs : s ∈ H) :
    stableClosure H s ≤ stableClosure ⊤ s ∧
      (stableClosure ⊤ s ≤ H → stableClosure H s = stableClosure ⊤ s) := by
  have hle := stable_mono (V := ⊤) le_top hs
  refine ⟨hle, fun hH => le_antisymm hle ?_⟩
  obtain ⟨_, _, _, _, hgen⟩ := sec4_1_closure_proof ⊤ (mem_top s)
  obtain ⟨_, hsub, hmem, _⟩ := sec4_1_closure_proof H hs
  exact le_of_normal_generator hH hs hgen hsub hmem

end MixedSatoTate
