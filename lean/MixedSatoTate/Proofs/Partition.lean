-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedSatoTate.Defs
import MixedSatoTate.Proofs.Closure
public import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Group

@[expose] public section
namespace MixedSatoTate
open Subgroup

variable {G : Type*} [Group G]

/-! ## Primary parts -/

private lemma IsPPart.power {p n : ℕ} {g y : G} (hy : IsPPart p g y)
    (hn : n ≡ 1 [MOD orderOf y]) (hm : n ≡ 0 [MOD orderOf (g * y⁻¹)]) : g ^ n = y := by
  have hc : Commute g y := by
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hy.1
    exact (Commute.refl g).zpow_right i
  have he : (g * y⁻¹) ^ n = 1 := pow_eq_one_iff_modEq.mpr hm
  rw [hc.inv_right.mul_pow, inv_pow, mul_inv_eq_one] at he
  exact he.trans ((pow_eq_pow_iff_modEq.mpr hn).trans (pow_one y))

/-- One exponent extracts both primary parts, including for elements of different orders. -/
lemma IsPPart.common_pow {p : ℕ} {g y z t : G} (hy : IsPPart p g y) (ht : IsPPart p z t) :
    ∃ n : ℕ, g ^ n = y ∧ z ^ n = t := by
  obtain ⟨k, hk⟩ := hy.2.1
  obtain ⟨l, hl⟩ := ht.2.1
  have hc : Nat.Coprime (orderOf y * orderOf t) (orderOf (g * y⁻¹) * orderOf (z * t⁻¹)) := by
    rw [hk, hl, ← pow_add]
    exact (hy.2.2.mul_right ht.2.2).pow_left _
  obtain ⟨n, hn, hm⟩ := Nat.chineseRemainder hc 1 0
  exact ⟨n, hy.power (hn.of_dvd (dvd_mul_right _ _)) (hm.of_dvd (dvd_mul_right _ _)),
    ht.power (hn.of_dvd (dvd_mul_left _ _)) (hm.of_dvd (dvd_mul_left _ _))⟩

theorem sec3_5_p_part_proof {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (g : G) :
    ∃ y, IsPPart p g y ∧ ∀ y', IsPPart p g y' → y' = y := by
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' p hp.ne_one
  have hc := hp.coprime_iff_not_dvd.mpr hm
  obtain ⟨n, hn, hd⟩ := Nat.chineseRemainder (hc.pow_left k) 1 0
  have hy : IsPPart p g (g ^ n) := by
    refine ⟨npow_mem_zpowers _ _, ?_, ?_⟩
    · have hdiv : orderOf (g ^ n) ∣ p ^ k := by
        rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, he, mul_comm n]
        exact Nat.mul_dvd_mul_left _ (Nat.modEq_zero_iff_dvd.mp hd)
      obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp hdiv
      exact ⟨i, hi⟩
    · apply hc.of_dvd_right
      rw [orderOf_dvd_iff_pow_eq_one, ((Commute.refl g).pow_right n).inv_right.mul_pow,
        inv_pow, mul_inv_eq_one, ← pow_mul]
      symm
      apply pow_eq_pow_iff_modEq.mpr
      rw [he]
      simpa using hn.mul_right' m
  refine ⟨_, hy, fun y' hy' => ?_⟩
  obtain ⟨i, hi, hi'⟩ := hy.common_pow hy'
  exact hi'.symm.trans hi

/-! ## Conjugation of the parts -/

lemma hull_conj {N : Subgroup G} [N.Normal] (y h : G) :
    (hullA N y).map (MulAut.conj h).toMonoidHom = hullA N (h * y * h⁻¹) := by
  have hmap (a b : G) : (hullA N a).map (MulAut.conj b).toMonoidHom ≤ hullA N (b * a * b⁻¹) := by
    apply stable_map_le (MulAut.conj b).toMonoidHom _ (Subgroup.mem_sup_right (mem_zpowers a))
    rw [Subgroup.map_sup, MonoidHom.map_zpowers]
    exact sup_le_sup (Normal.map_conj_eq N b).le le_rfl
  refine le_antisymm (hmap y h) ?_
  intro x hx
  have hx' := mem_map_of_mem (MulAut.conj h⁻¹).toMonoidHom hx
  have hx'' := hmap (h * y * h⁻¹) h⁻¹ hx'
  rw [show h⁻¹ * (h * y * h⁻¹) * h⁻¹⁻¹ = y by group] at hx''
  exact ⟨_, hx'', by simp [MulAut.conj_apply, mul_assoc]⟩

theorem sec3_5_conj_proof {G : Type*} [Group G] {N : Subgroup G} [N.Normal] (g y h : G) :
    part N (h * g * h⁻¹) (h * y * h⁻¹) = (fun z => h * z * h⁻¹) '' part N g y := by
  let f := (MulAut.conj h).toMonoidHom
  have hiff (z : G) : f z ∈ part N (h * g * h⁻¹) (h * y * h⁻¹) ↔ z ∈ part N g y := by
    change (f g)⁻¹ * f z ∈ ⁅hullA N (h * y * h⁻¹), hullA N (h * y * h⁻¹)⁆ ↔
      g⁻¹ * z ∈ ⁅hullA N y, hullA N y⁆
    rw [← map_inv, ← map_mul, ← hull_conj, ← Subgroup.map_commutator]
    constructor
    · rintro ⟨a, ha, he⟩
      exact (MulAut.conj h).injective he ▸ ha
    · exact mem_map_of_mem f
  ext x
  constructor
  · obtain ⟨z, rfl⟩ := (MulAut.conj h).surjective x
    exact fun hx => ⟨z, (hiff z).mp hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact (hiff z).mpr hz

/-! ## Constancy on a part -/

theorem sec3_5_lines_constant_proof {G : Type*} [Group G] [Finite G] {N U J : Subgroup G} [N.Normal]
    {p : ℕ} (hp : p.Prime) (hJU : J ≤ U) (hJn : (J.subgroupOf U).Normal)
    (hidx : Nat.Coprime p (J.subgroupOf U).index) (hsub : (J.subgroupOf (N ⊔ J)).IsSubnormal)
    {g y : G} (hgU : g ∈ U) (hy : IsPPart p g y) :
    y ∈ J ∧ hullA N y ≤ J ∧ part N g y ⊆ U ∧ ∀ z ∈ part N g y, g⁻¹ * z ∈ ⁅U, U⁆ := by
  clear hp -- Coprimality alone suffices for this inclusion.
  have hyU := (zpowers_le.mpr hgU) hy.1
  obtain ⟨k, hk⟩ := hy.2.1
  have hyJ : y ∈ J := by
    have hc : Nat.Coprime (orderOf y) (J.subgroupOf U).index := hk.symm ▸ hidx.pow_left k
    obtain ⟨n, hn, hm⟩ := Nat.chineseRemainder hc 1 0
    obtain ⟨d, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hm
    have he : y ^ ((J.subgroupOf U).index * d) = y :=
      (pow_eq_pow_iff_modEq.mpr hn).trans (pow_one y)
    rw [← he, pow_mul]
    exact J.pow_mem (show y ^ (J.subgroupOf U).index ∈ J from
      (J.subgroupOf U).pow_index_mem ⟨y, hyU⟩) d
  have hA : hullA N y ≤ J := by
    have hle : N ⊔ zpowers y ≤ N ⊔ J := sup_le_sup_left (zpowers_le.mpr hyJ) _
    exact stable_le_of_subnormal (Subgroup.mem_sup_right (mem_zpowers y)) hyJ
      (hsub.comap (inclusion hle))
  have hcomm := commutator_mono (hA.trans hJU) (hA.trans hJU)
  refine ⟨hyJ, hA, ?_, fun _ hz => hcomm hz⟩
  intro z hz
  simpa using U.mul_mem hgU ((commutator_le_self U) (hcomm hz))

/-! ## The derived subgroup and change of normal generator -/

/-- Modulo the normal kernel the hull lies in a cyclic group. -/
lemma hull_derived_le [Finite G] {N : Subgroup G} [N.Normal] (y : G) :
    ⁅hullA N y, hullA N y⁆ ≤ N := by
  let f := QuotientGroup.mk' N
  have ha : hullA N y ≤ N ⊔ zpowers y :=
    (sec4_1_closure_proof _ (Subgroup.mem_sup_right (mem_zpowers y))).1
  have hc : (hullA N y).map f ≤ zpowers (f y) := by
    refine (map_mono ha).trans ?_
    have hN : N.map f = ⊥ := (Subgroup.map_eq_bot_iff N).mpr (QuotientGroup.ker_mk' N).ge
    rw [Subgroup.map_sup, hN, bot_sup_eq, MonoidHom.map_zpowers]
  have he : (⁅hullA N y, hullA N y⁆).map f = ⊥ := by
    rw [Subgroup.map_commutator]
    exact le_bot_iff.mp ((commutator_mono hc hc).trans
      (commutator_self_eq_bot_iff.mpr inferInstance).le)
  exact ((Subgroup.map_eq_bot_iff _).mp he).trans (QuotientGroup.ker_mk' N).le

private lemma solvable_of_derived_le {A N : Subgroup G} [Group.IsSolvable N]
    (hle : ⁅A, A⁆ ≤ N) : Group.IsSolvable A := by
  apply Group.isSolvable_commutator_iff.mp
  let f := A.subtype.comp (_root_.commutator A).subtype
  have hf (x : _root_.commutator A) : f x ∈ N := by
    apply hle
    rw [← map_subtype_commutator]
    exact mem_map_of_mem A.subtype x.property
  apply Group.isSolvable_of_isSolvable_injective (f := f.codRestrict N hf)
  intro x z h
  exact Subtype.ext (Subtype.ext (congrArg N.subtype h))

/-- Normal generation in a solvable subgroup depends only on the image in its abelianization. -/
private lemma change_normal_generator {A : Subgroup G} [Group.IsSolvable A] {y t : G}
    (hy : y ∈ A) (ht : t ∈ A) (hd : y⁻¹ * t ∈ ⁅A, A⁆)
    (hgen : Subgroup.closure {x | ∃ a ∈ A, x = a * y * a⁻¹} = A) :
    Subgroup.closure {x | ∃ a ∈ A, x = a * t * a⁻¹} = A := by
  let Y : A := ⟨y, hy⟩
  let T : A := ⟨t, ht⟩
  have hn : normalClosure {Y} = ⊤ := by
    rw [← Subgroup.map_subtype_inj, Subgroup.map_top, range_subtype]
    exact (map_internal_normalClosure A hy).trans hgen
  have hc : Y⁻¹ * T ∈ _root_.commutator A := by
    rw [← map_subtype_commutator] at hd
    obtain ⟨x, hx, he⟩ := hd
    exact (show x = Y⁻¹ * T from Subtype.ext he) ▸ hx
  have htop : normalClosure {T} = ⊤ := by
    apply (sec4_1_normal_generator_proof T).mpr
    apply top_unique
    rw [← (sec4_1_normal_generator_proof Y).mp hn]
    apply sup_le _ le_sup_right
    rw [zpowers_le]
    simpa using (zpowers T ⊔ _root_.commutator A).mul_mem
      (Subgroup.mem_sup_left (mem_zpowers T)) (Subgroup.mem_sup_right (inv_mem hc))
  rw [← map_internal_normalClosure A ht, htop, Subgroup.map_top, range_subtype]

private lemma ambient_eq {N : Subgroup G} {y t : G} (hd : y⁻¹ * t ∈ N) :
    N ⊔ zpowers t = N ⊔ zpowers y := by
  apply le_antisymm <;> apply sup_le le_sup_left <;> rw [zpowers_le]
  · simpa using (N ⊔ zpowers y).mul_mem (Subgroup.mem_sup_right (mem_zpowers y))
      (Subgroup.mem_sup_left hd)
  · simpa using (N ⊔ zpowers t).mul_mem (Subgroup.mem_sup_right (mem_zpowers t))
      (Subgroup.mem_sup_left (inv_mem hd))

lemma hull_eq_of_derived [Finite G] {N : Subgroup G} [N.Normal] [Group.IsSolvable N]
    {y t : G} (hd : y⁻¹ * t ∈ ⁅hullA N y, hullA N y⁆) :
    t ∈ hullA N y ∧ hullA N t = hullA N y := by
  let A := hullA N y
  let U := N ⊔ zpowers y
  have hyU : y ∈ U := Subgroup.mem_sup_right (mem_zpowers y)
  obtain ⟨ha, hsn, hy, _, hgen⟩ := sec4_1_closure_proof U hyU
  have ht : t ∈ A := by simpa using A.mul_mem hy ((commutator_le_self A) hd)
  have hdN := hull_derived_le (N := N) y
  have : Group.IsSolvable A := solvable_of_derived_le hdN
  have hnew := change_normal_generator (A := A) hy ht hd hgen
  refine ⟨ht, ?_⟩
  unfold hullA
  rw [ambient_eq (hdN hd)]
  exact le_antisymm (stable_le_of_subnormal (ha ht) ht hsn)
    (le_of_normal_generator ha (ha ht) hnew
      (sec4_1_closure_proof U (ha ht)).2.1 (sec4_1_closure_proof U (ha ht)).2.2.1)

/-- The first element normalizes the derived subgroup used to define its part. -/
private lemma normalizes_derived {N : Subgroup G} [N.Normal] {g y : G} (hy : y ∈ zpowers g) :
    g ∈ normalizer (⁅hullA N y, hullA N y⁆ : Subgroup G) := by
  have he : g * y * g⁻¹ = y := by
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hy
    exact ((Commute.refl g).zpow_right n).mul_inv_cancel
  apply mem_normalizer_iff_map_conj_eq.mpr
  change (⁅hullA N y, hullA N y⁆).map (MulAut.conj g).toMonoidHom = _
  rw [Subgroup.map_commutator, hull_conj, he]

/-- Powers preserve the coset comparison as soon as the first element normalizes the subgroup. -/
private lemma pow_coset {D : Subgroup G} {g z : G} (hn : g ∈ normalizer D)
    (hz : g⁻¹ * z ∈ D) (n : ℕ) : (g ^ n)⁻¹ * z ^ n ∈ D := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hconj := (mem_normalizer_iff.mp (inv_mem hn) _).mp ih
    convert D.mul_mem hconj hz using 1
    group

theorem sec3_5_partition_proof {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    [Group.IsSolvable N] {p : ℕ} (hp : p.Prime) {g y z t : G} (hy : IsPPart p g y)
    (hz : z ∈ part N g y) (ht : IsPPart p z t) :
    ⁅hullA N y, hullA N y⁆ ≤ N ∧ t ∈ hullA N y ∧ y⁻¹ * t ∈ ⁅hullA N y, hullA N y⁆ ∧
      hullA N t = hullA N y ∧ part N z t = part N g y := by
  clear hp -- The comparison uses only the existence of a common extracting exponent.
  let A := hullA N y
  let D := ⁅A, A⁆
  obtain ⟨n, hn, hn'⟩ := hy.common_pow ht
  have hg : g ∈ normalizer D := normalizes_derived hy.1
  have hd : y⁻¹ * t ∈ D := by
    rw [← hn, ← hn']
    exact pow_coset hg hz n
  obtain ⟨htA, heq⟩ := hull_eq_of_derived (N := N) (y := y) hd
  refine ⟨hull_derived_le y, htA, hd, heq, ?_⟩
  unfold part
  rw [heq]
  change g⁻¹ * z ∈ D at hz
  ext w
  change z⁻¹ * w ∈ D ↔ g⁻¹ * w ∈ D
  constructor
  · intro hw
    simpa [mul_assoc] using D.mul_mem hz hw
  · intro hw
    simpa [mul_assoc] using D.mul_mem (D.inv_mem hz) hw

/-! ## The centralizer condition -/

/-- Translate the orbit into the subgroup. A trivial centralizer makes this self-map injective
and finiteness makes it surjective. -/
private lemma orbit_fills_coset [Finite G] {D : Subgroup G} {g : G} (hn : g ∈ normalizer D)
    (hc : ∀ a ∈ D, Commute a g → a = 1) :
    {z | g⁻¹ * z ∈ D} = {z | ∃ a ∈ D, z = a * g * a⁻¹} := by
  have hmem (a : D) : g⁻¹ * (a * g * (a : G)⁻¹) ∈ D := by
    have ha := (mem_normalizer_iff.mp (inv_mem hn) _).mp a.property
    simpa [mul_assoc] using D.mul_mem ha (D.inv_mem a.property)
  let f : D → D := fun a => ⟨_, hmem a⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have he : (a : G) * g * (a : G)⁻¹ = (b : G) * g * (b : G)⁻¹ :=
      mul_left_cancel (a := g⁻¹) (congrArg D.subtype hab)
    apply Subtype.ext
    apply inv_mul_eq_one.mp
    apply hc _ (D.mul_mem (D.inv_mem a.property) b.property)
    calc
      (a : G)⁻¹ * (b : G) * g = (a : G)⁻¹ * (b * g * (b : G)⁻¹) * b := by group
      _ = g * ((a : G)⁻¹ * (b : G)) := by rw [← he]; group
  ext z
  constructor
  · intro hz
    obtain ⟨a, ha⟩ := Finite.surjective_of_injective hinj ⟨_, hz⟩
    exact ⟨a, a.property, mul_left_cancel (a := g⁻¹) (congrArg D.subtype ha.symm)⟩
  · rintro ⟨a, ha, rfl⟩
    exact hmem ⟨a, ha⟩

theorem sec3_5_orbit_fills_part_proof {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    {p : ℕ} (hp : p.Prime) {g y : G} (hy : IsPPart p g y)
    (hc : ∀ a ∈ ⁅hullA N y, hullA N y⁆, a * y = y * a → a = 1) :
    part N g y = {z | ∃ a ∈ ⁅hullA N y, hullA N y⁆, z = a * g * a⁻¹} := by
  clear hp -- The only required property here is that the primary part is a power of g.
  apply orbit_fills_coset (normalizes_derived hy.1)
  intro a ha hcomm
  apply hc a ha
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hy.1
  exact (hcomm.zpow_right n).eq

end MixedSatoTate
