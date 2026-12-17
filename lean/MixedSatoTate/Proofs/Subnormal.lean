-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedSatoTate.Defs
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.QuotientGroup.Simple
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.Atoms.Finite

/-!
# Subnormal subgroups: accessibility and joins

Proofs of two rows of `MixedSatoTate.Paper.Statements`:

* `sec1_3_accessible_proof`: in a finite solvable group a subgroup is accessible (reached from the
  top by normal steps of prime index) if and only if it is subnormal. Each normal step of a
  subnormal chain is refined through normal subgroups of prime index, which exist in every
  nontrivial finite solvable group.
* `sec4_1_join_proof`: the join of two subnormal subgroups of a finite (solvable) group is
  subnormal. We use the classical argument (valid in every finite group): by induction on the
  order, the join `X` of the conjugates of `H` by `K` is subnormal; `K` normalizes `X`, and the
  series of successive normal closures of `X` is `K`-invariant, which gives `X ⊔ K = H ⊔ K`
  subnormal.
-/

@[expose] public section

universe u

open Subgroup

namespace MixedSatoTate

/-! ## Accessible subgroups -/

/-- A nontrivial finite solvable group has a normal subgroup of prime index. -/
private theorem exists_normal_index_prime {Q : Type*} [Group Q] [Finite Q] [Group.IsSolvable Q]
    [Nontrivial Q] : ∃ M : Subgroup Q, M.Normal ∧ M.index.Prime := by
  have hlt : commutator Q < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial Q
  have : Finite (Subgroup Q) :=
    Finite.of_injective (fun M : Subgroup Q => (M : Set Q)) SetLike.coe_injective
  obtain ⟨M, hMc, hCM⟩ :=
    (IsCoatomic.eq_top_or_exists_le_coatom (commutator Q)).resolve_left hlt.ne
  have hMn : M.Normal := Subgroup.Normal.of_commutator_le Q hCM
  have hsimple : IsSimpleGroup (Q ⧸ M) := Group.isSimpleGroup_of_isCoatom hMc
  have hcomm : ∀ a b : Q ⧸ M, a * b = b * a :=
    IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance
  have : IsMulCommutative (Q ⧸ M) := ⟨⟨hcomm⟩⟩
  exact ⟨M, hMn, Group.is_simple_iff_prime_card.mp hsimple⟩

/-- A proper normal step `H ⊴ K` in a finite solvable group can be shortened by a normal step
`M ⊴ K` of prime index with `H ≤ M`. -/
private theorem exists_prime_step {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {H K : Subgroup G} (hHK : H ≤ K) (hn : (H.subgroupOf K).Normal) (hne : H ≠ K) :
    ∃ M : Subgroup G, H ≤ M ∧ M ≤ K ∧ (M.subgroupOf K).Normal ∧
      (M.subgroupOf K).index.Prime := by
  have := hn
  have hL : H.subgroupOf K ≠ ⊤ := by
    intro h
    apply hne
    refine le_antisymm hHK fun x hx => ?_
    have hmem : (⟨x, hx⟩ : K) ∈ H.subgroupOf K := h ▸ Subgroup.mem_top _
    exact hmem
  have : Nontrivial (K ⧸ H.subgroupOf K) := QuotientGroup.nontrivial_iff.mpr hL
  obtain ⟨M', hM'n, hM'p⟩ := exists_normal_index_prime (Q := K ⧸ H.subgroupOf K)
  refine ⟨(M'.comap (QuotientGroup.mk' (H.subgroupOf K))).map K.subtype, ?_, map_subtype_le _,
    ?_, ?_⟩
  · intro x hx
    refine ⟨⟨x, hHK hx⟩, ?_, rfl⟩
    show QuotientGroup.mk' (H.subgroupOf K) ⟨x, hHK hx⟩ ∈ M'
    rw [QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff (N := H.subgroupOf K) (⟨x, hHK hx⟩ : K)).mpr
        (Subgroup.mem_subgroupOf.mpr hx)]
    exact M'.one_mem
  · rw [show ((M'.comap (QuotientGroup.mk' (H.subgroupOf K))).map K.subtype).subgroupOf K =
        M'.comap (QuotientGroup.mk' (H.subgroupOf K)) from
        Subgroup.comap_map_eq_self_of_injective K.subtype_injective _]
    exact hM'n.comap _
  · rw [show ((M'.comap (QuotientGroup.mk' (H.subgroupOf K))).map K.subtype).subgroupOf K =
        M'.comap (QuotientGroup.mk' (H.subgroupOf K)) from
        Subgroup.comap_map_eq_self_of_injective K.subtype_injective _,
      Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
    exact hM'p

/-- A normal subgroup of an accessible subgroup is accessible, by strong induction on its index. -/
private theorem accessible_of_normal_step {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] :
    ∀ (n : ℕ) (H K : Subgroup G), (H.subgroupOf K).index = n → H ≤ K →
      (H.subgroupOf K).Normal → Accessible K → Accessible H := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H K hidx hHK hn hK
  by_cases hEq : H = K
  · subst hEq
    exact hK
  obtain ⟨M, hHM, hMK, hMn, hMp⟩ := exists_prime_step hHK hn hEq
  have hM : Accessible M := Accessible.step M K hMK hK hMn hMp
  have hnM : (H.subgroupOf M).Normal := by
    rw [normal_subgroupOf_iff_le_normalizer hHM]
    rw [normal_subgroupOf_iff_le_normalizer hHK] at hn
    exact hMK.trans hn
  have hmul : (H.subgroupOf M).index * (M.subgroupOf K).index = (H.subgroupOf K).index :=
    relIndex_mul_relIndex H M K hHM hMK
  have ha : 0 < (H.subgroupOf M).index := Nat.pos_of_ne_zero (index_ne_zero_of_finite)
  have hlt : (H.subgroupOf M).index < n := by
    rw [← hidx, ← hmul]
    exact lt_mul_of_one_lt_right ha hMp.one_lt
  exact ih _ hlt H M rfl hHM hnM hM

/-- §1.3: in a finite solvable group, accessible ↔ subnormal. -/
theorem sec1_3_accessible_proof {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (J : Subgroup G) : Accessible J ↔ J.IsSubnormal := by
  constructor
  · intro h
    induction h with
    | top => exact IsSubnormal.top
    | step J K hle hK hn hp ih => exact IsSubnormal.step J K hle ih hn
  · intro h
    induction h with
    | top => exact Accessible.top
    | step H K hle hK hn ih => exact accessible_of_normal_step _ H K rfl hle hn ih

/-! ## Joins of subnormal subgroups -/

section Join

variable {G : Type*} [Group G]

/-- The series of successive normal closures of `H`: the whole group, then at each step the
subgroup generated by the conjugates of `H` by elements of the previous term. -/
private def ncSeries (H : Subgroup G) : ℕ → Subgroup G
  | 0 => ⊤
  | (i + 1) => Subgroup.closure {x | ∃ a ∈ ncSeries H i, ∃ h ∈ H, x = a * h * a⁻¹}

private theorem ncSeries_zero (H : Subgroup G) : ncSeries H 0 = ⊤ := rfl

private theorem ncSeries_succ (H : Subgroup G) (i : ℕ) :
    ncSeries H (i + 1) =
      Subgroup.closure {x | ∃ a ∈ ncSeries H i, ∃ h ∈ H, x = a * h * a⁻¹} := rfl

/-- If conjugation by each element of `M` maps `N` into itself, then `M` normalizes `N`. -/
private theorem le_normalizer_of_conj_mem {N M : Subgroup G}
    (h : ∀ m ∈ M, ∀ x ∈ N, m * x * m⁻¹ ∈ N) : M ≤ normalizer N := by
  intro m hm
  rw [mem_normalizer_iff]
  intro x
  refine ⟨h m hm x, fun hx => ?_⟩
  have hc := h m⁻¹ (M.inv_mem hm) _ hx
  simpa [mul_assoc] using hc

/-- Conjugation by `g` preserves the closure of a set that it preserves. -/
private theorem conj_mem_closure {S : Set G} {g : G} (hS : ∀ s ∈ S, g * s * g⁻¹ ∈ S) {x : G}
    (hx : x ∈ Subgroup.closure S) : g * x * g⁻¹ ∈ Subgroup.closure S := by
  have hle : Subgroup.closure S ≤ (Subgroup.closure S).comap (MulAut.conj g).toMonoidHom := by
    rw [Subgroup.closure_le]
    intro s hs
    simp only [Subgroup.coe_comap, Set.mem_preimage, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, SetLike.mem_coe]
    exact Subgroup.subset_closure (hS s hs)
  simpa using hle hx

private theorem le_ncSeries (H : Subgroup G) : ∀ i, H ≤ ncSeries H i
  | 0 => le_top
  | (i + 1) => fun h hh => Subgroup.subset_closure ⟨1, (ncSeries H i).one_mem, h, hh, by simp⟩

private theorem ncSeries_succ_le (H : Subgroup G) (i : ℕ) : ncSeries H (i + 1) ≤ ncSeries H i := by
  show Subgroup.closure _ ≤ _
  rw [Subgroup.closure_le]
  rintro x ⟨a, ha, h, hh, rfl⟩
  exact mul_mem (mul_mem ha (le_ncSeries H i hh)) (inv_mem ha)

private theorem ncSeries_le_normalizer (H : Subgroup G) (i : ℕ) :
    ncSeries H i ≤ normalizer (ncSeries H (i + 1)) := by
  apply le_normalizer_of_conj_mem
  intro m hm x hx
  rw [ncSeries_succ] at hx ⊢
  refine conj_mem_closure ?_ hx
  rintro s ⟨a, ha, h, hh, rfl⟩
  exact ⟨m * a, mul_mem hm ha, h, hh, by group⟩

/-- A subgroup normalizing `H` normalizes every term of the series of normal closures. -/
private theorem le_normalizer_ncSeries {H K : Subgroup G} (hK : K ≤ normalizer H) :
    ∀ i, K ≤ normalizer (ncSeries H i)
  | 0 => fun k _ => mem_normalizer_iff.mpr fun x => by simp [ncSeries_zero]
  | (i + 1) => by
    apply le_normalizer_of_conj_mem
    intro k hk x hx
    rw [ncSeries_succ] at hx ⊢
    refine conj_mem_closure ?_ hx
    rintro s ⟨a, ha, h, hh, rfl⟩
    refine ⟨k * a * k⁻¹, ?_, k * h * k⁻¹, ?_, by group⟩
    · exact (mem_normalizer_iff.mp (le_normalizer_ncSeries hK i hk) a).mp ha
    · exact (mem_normalizer_iff.mp (hK hk) h).mp hh

private theorem ncSeries_mono {H K : Subgroup G} (hHK : H ≤ K) :
    ∀ i, ncSeries H i ≤ ncSeries K i
  | 0 => le_rfl
  | (i + 1) => by
    show Subgroup.closure _ ≤ Subgroup.closure _
    apply Subgroup.closure_mono
    rintro x ⟨a, ha, h, hh, rfl⟩
    exact ⟨a, ncSeries_mono hHK i ha, h, hHK hh, rfl⟩

/-- The series of normal closures of a subnormal subgroup reaches it. -/
private theorem ncSeries_terminates {H : Subgroup G} (hH : H.IsSubnormal) :
    ∃ d, ncSeries H d = H := by
  suffices hs : ∃ d, ncSeries H d ≤ H by
    obtain ⟨d, hd⟩ := hs
    exact ⟨d, le_antisymm hd (le_ncSeries H d)⟩
  induction hH with
  | top => exact ⟨0, le_top⟩
  | step H K hle hK hn ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨d + 1, ?_⟩
    rw [normal_subgroupOf_iff_le_normalizer hle] at hn
    show Subgroup.closure _ ≤ H
    rw [Subgroup.closure_le]
    rintro x ⟨a, ha, h, hh, rfl⟩
    have haK : a ∈ K := hd (ncSeries_mono hle d ha)
    exact (mem_normalizer_iff.mp (hn haK) h).mp hh

/-- The join of a subnormal subgroup and a normal subgroup is subnormal. -/
private theorem isSubnormal_sup_normal {N K : Subgroup G} (hN : N.Normal) (hK : K.IsSubnormal) :
    (K ⊔ N).IsSubnormal := by
  have hmap := (hK.map (QuotientGroup.mk'_surjective N)).comap (QuotientGroup.mk' N)
  rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at hmap

/-- Inside a subnormal `P`, the join of a subgroup normalized by `P` and a subgroup subnormal in
`P` is subnormal. -/
private theorem isSubnormal_sup_of_normalizes {A B P : Subgroup G} (hAP : A ≤ P) (hBP : B ≤ P)
    (hPA : P ≤ normalizer A) (hB : (B.subgroupOf P).IsSubnormal) (hP : P.IsSubnormal) :
    (A ⊔ B).IsSubnormal := by
  have hAn : (A.subgroupOf P).Normal := (normal_subgroupOf_iff_le_normalizer hAP).mpr hPA
  have h1 : (B.subgroupOf P ⊔ A.subgroupOf P).IsSubnormal := isSubnormal_sup_normal hAn hB
  rw [← subgroupOf_sup hBP hAP, sup_comm] at h1
  exact IsSubnormal.trans (sup_le hAP hBP) h1 hP

/-- If `K` is subnormal and normalizes the subnormal `H`, then `H ⊔ K` is subnormal: the series
of normal closures of `H` is `K`-invariant. -/
private theorem isSubnormal_sup_of_le_normalizer {H K : Subgroup G} (hH : H.IsSubnormal)
    (hK : K.IsSubnormal) (hKH : K ≤ normalizer H) : (H ⊔ K).IsSubnormal := by
  have key : ∀ i, (ncSeries H i ⊔ K).IsSubnormal := by
    intro i
    induction i with
    | zero => simp [ncSeries_zero]
    | succ i ih =>
      have hle : ncSeries H (i + 1) ≤ ncSeries H i ⊔ K := (ncSeries_succ_le H i).trans le_sup_left
      exact isSubnormal_sup_of_normalizes hle le_sup_right
        (sup_le (ncSeries_le_normalizer H i) (le_normalizer_ncSeries hKH (i + 1)))
        hK.subgroupOf ih
  obtain ⟨d, hd⟩ := ncSeries_terminates hH
  simpa [hd] using key d

/-- A finite join of subnormal subgroups is subnormal, in a group where binary joins are. -/
private theorem isSubnormal_iSup_of_join {D : Type*} [Group D]
    (hjoin : ∀ A B : Subgroup D, A.IsSubnormal → B.IsSubnormal → (A ⊔ B).IsSubnormal)
    {ι : Type*} [Finite ι] (f : ι → Subgroup D) (hf : ∀ i, (f i).IsSubnormal) :
    (⨆ i, f i).IsSubnormal := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices hs : ∀ s : Finset ι, (s.sup f).IsSubnormal by
    simpa [Finset.sup_univ_eq_iSup] using hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert]
    exact hjoin _ _ (hf a) ih

end Join

/-- Wielandt's join theorem for finite groups, by strong induction on the order. -/
private theorem isSubnormal_sup_finite :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G], Nat.card G = n →
      ∀ H K : Subgroup G, H.IsSubnormal → K.IsSubnormal → (H ⊔ K).IsSubnormal := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hcard H K hH hK
  by_cases hHt : H = ⊤
  · subst hHt
    simp
  obtain ⟨M, hMn, hHM, hMlt⟩ := hH.exists_normal_and_le_and_lt_top_of_ne hHt
  have hcardM : Nat.card M < n := by
    rw [← hcard, ← Subgroup.card_top (G := G)]
    exact Subgroup.card_lt_of_lt hMlt
  have hjoinM : ∀ A B : Subgroup M, A.IsSubnormal → B.IsSubnormal → (A ⊔ B).IsSubnormal :=
    ih _ hcardM M rfl
  -- the conjugates of `H` by the elements of `K`, and their join `X`
  let A : K → Subgroup G := fun k => H.map (MulAut.conj (k : G)).toMonoidHom
  have hA : ∀ k, (A k).IsSubnormal := fun k => hH.map (MulAut.conj (k : G)).surjective
  have hAM : ∀ k, A k ≤ M := by
    rintro k _ ⟨h, hh, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact hMn.conj_mem h (hHM hh) k
  have hX : (⨆ k, A k).IsSubnormal := by
    have hXM := (isSubnormal_iSup_of_join hjoinM (fun k => (A k).subgroupOf M)
      fun k => (hA k).subgroupOf).trans' hMn.isSubnormal
    rwa [Subgroup.map_iSup, iSup_congr fun k => map_subgroupOf_eq_of_le (hAM k)] at hXM
  have hKX : K ≤ normalizer ((⨆ k, A k : Subgroup G) : Set G) := by
    apply le_normalizer_of_conj_mem
    intro k' hk' x hx
    have hle : (⨆ k, A k) ≤ (⨆ k, A k).comap (MulAut.conj k').toMonoidHom := by
      refine iSup_le fun k => ?_
      rintro _ ⟨h, hh, rfl⟩
      rw [Subgroup.mem_comap]
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      have hmem : k' * ((k : G) * h * (k : G)⁻¹) * k'⁻¹ ∈ A ⟨k' * k, mul_mem hk' k.2⟩ :=
        ⟨h, hh, by simp [mul_assoc]⟩
      exact Subgroup.mem_iSup_of_mem _ hmem
    exact hle hx
  have hHX : H ≤ ⨆ k, A k := fun h hh =>
    Subgroup.mem_iSup_of_mem (1 : K) ⟨h, hh, by simp⟩
  have hXle : (⨆ k, A k) ≤ H ⊔ K := by
    refine iSup_le fun k => ?_
    rintro _ ⟨h, hh, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact mul_mem (mul_mem (mem_sup_right k.2) (mem_sup_left hh)) (inv_mem (mem_sup_right k.2))
  have hXK : (⨆ k, A k) ⊔ K = H ⊔ K :=
    le_antisymm (sup_le hXle le_sup_right) (sup_le_sup_right hHX K)
  rw [← hXK]
  exact isSubnormal_sup_of_le_normalizer hX hK hKX

/-- §4.1: the join of two subnormal subgroups of a finite solvable group is subnormal (this holds
in every finite group). -/
theorem sec4_1_join_proof {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {H K : Subgroup G} (hH : H.IsSubnormal) (hK : K.IsSubnormal) : (H ⊔ K).IsSubnormal :=
  isSubnormal_sup_finite _ G rfl H K hH hK

end MixedSatoTate
