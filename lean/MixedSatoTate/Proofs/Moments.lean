-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedSatoTate.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Semicircle moments and the identity (3.5)

Proofs of the §1.2 rows (the values `C_j(2 cos θ)`, the total masses of `μ` and `μ₊`, and the
vanishing of the `C_j`-moments) and of the identity (3.5). The polynomials `C_j` are Mathlib's
`Polynomial.Chebyshev.S`; the integrals are computed by the substitution `x = 2 cos θ`.
-/

@[expose] public section

open Polynomial Real

namespace MixedSatoTate

/-! ## The recursion and the link with `Polynomial.Chebyshev.S` -/

private theorem C_add_two (j : ℕ) : C (j + 2) = X * C (j + 1) - C j := by
  rw [C]

private theorem C_eval_rec (j k : ℕ) (hk : k = j + 2) (x : ℝ) :
    (C k).eval x = x * (C (j + 1)).eval x - (C j).eval x := by
  subst hk
  rw [C_add_two, eval_sub, eval_mul, eval_X]

private theorem C_eq_S (j : ℕ) : C j = Polynomial.Chebyshev.S ℝ (j : ℤ) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [C, Polynomial.Chebyshev.S_zero]
  | one => simp [C, Polynomial.Chebyshev.S_one]
  | more n h0 h1 =>
    rw [C_add_two, h0, h1]
    have h := Polynomial.Chebyshev.S_add_two ℝ (n : ℤ)
    push_cast
    rw [h]

/-! ## §1.2: `C_j(2 cos θ) sin θ = sin((j + 1) θ)` -/

theorem sec1_2_C_two_cos_proof (j : ℕ) (θ : ℝ) :
    (C j).eval (2 * Real.cos θ) * Real.sin θ = Real.sin ((j + 1) * θ) := by
  rw [C_eq_S]
  simp

/-! ## The substitution `x = 2 cos θ` -/

private theorem integral_two_cos (g : ℝ → ℝ) (hg : Continuous g) (α β : ℝ) :
    ∫ x in (2 * cos β)..(2 * cos α), g x = ∫ θ in α..β, g (2 * cos θ) * (2 * sin θ) := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := α) (b := β)
    (f := fun θ => 2 * cos θ) (f' := fun θ => -(2 * sin θ)) (g := g)
    (fun θ _ => by simpa using (hasDerivAt_cos θ).const_mul 2) (by fun_prop) hg
  simp only [Function.comp_def, mul_neg, intervalIntegral.integral_neg] at h
  rw [intervalIntegral.integral_symm, ← h, neg_neg]

private theorem sqrt_four_sub_two_cos_sq {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    √(4 - (2 * cos θ) ^ 2) = 2 * sin θ := by
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 hπ
  rw [show 4 - (2 * cos θ) ^ 2 = (2 * sin θ) ^ 2 by
    linear_combination (-4 : ℝ) * sin_sq_add_cos_sq θ]
  exact Real.sqrt_sq (by positivity)

/-! ## The trigonometric integrals -/

private theorem hasDerivAt_aux (j : ℕ) (hj : 1 ≤ j) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => (sin (j * θ) / j - sin ((j + 2) * θ) / (j + 2)) / 2)
      (sin ((j + 1) * θ) * sin θ) θ := by
  have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
  have h1 := ((hasDerivAt_id θ).const_mul (j : ℝ)).sin
  have h2 := ((hasDerivAt_id θ).const_mul ((j : ℝ) + 2)).sin
  have e1 : (j : ℝ) * θ = (j + 1) * θ - θ := by ring
  have e2 : ((j : ℝ) + 2) * θ = (j + 1) * θ + θ := by ring
  convert ((h1.div_const (j : ℝ)).sub (h2.div_const ((j : ℝ) + 2))).div_const 2 using 1
  · funext y
    simp only [Pi.sub_apply, id]
  · simp only [id, mul_one]
    rw [mul_div_cancel_right₀ _ hj', mul_div_cancel_right₀ _ hj2, e1, e2, cos_sub, cos_add]
    ring

private theorem integral_sin_mul_sin (j : ℕ) (hj : 1 ≤ j) (α β : ℝ) :
    ∫ θ in α..β, sin ((j + 1) * θ) * sin θ =
      (sin (j * β) / j - sin ((j + 2) * β) / (j + 2)) / 2 -
        (sin (j * α) / j - sin ((j + 2) * α) / (j + 2)) / 2 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_aux j hj θ)
    ((by fun_prop : Continuous fun θ : ℝ => sin ((j + 1) * θ) * sin θ).intervalIntegrable _ _)

/-! ## §1.2: the masses of `μ` and `μ₊` -/

private theorem continuous_muDensity : Continuous muDensity := by
  unfold muDensity; fun_prop

private theorem continuous_muPlusDensity : Continuous muPlusDensity := by
  unfold muPlusDensity; fun_prop

theorem sec1_2_measures_proof :
    (∫ x in (-2 : ℝ)..2, muDensity x) = 1 ∧ (∫ x in (0 : ℝ)..2, muPlusDensity x) = 1 := by
  constructor
  · have h := integral_two_cos muDensity continuous_muDensity 0 π
    rw [cos_zero, cos_pi] at h
    norm_num at h
    rw [h, intervalIntegral.integral_congr (g := fun θ => 2 / π * sin θ ^ 2)]
    · rw [intervalIntegral.integral_const_mul, integral_sin_sq]
      simp
    · intro θ hθ
      rw [Set.uIcc_of_le pi_pos.le] at hθ
      simp only [muDensity]
      rw [sqrt_four_sub_two_cos_sq hθ.1 hθ.2]
      field_simp
  · have h := integral_two_cos muPlusDensity continuous_muPlusDensity 0 (π / 2)
    rw [cos_zero, cos_pi_div_two] at h
    norm_num at h
    rw [h, intervalIntegral.integral_congr (g := fun θ => 4 / π * sin θ ^ 2)]
    · rw [intervalIntegral.integral_const_mul, integral_sin_sq]
      simp
      field_simp
      norm_num
    · intro θ hθ
      rw [Set.uIcc_of_le (by positivity)] at hθ
      simp only [muPlusDensity]
      rw [sqrt_four_sub_two_cos_sq hθ.1 (by linarith [hθ.2, pi_pos])]
      field_simp
      ring

/-! ## §1.2: the moments of `C_j` -/

theorem sec1_2_mean_zero_proof (j : ℕ) (hj : 1 ≤ j) :
    ∫ x in (-2 : ℝ)..2, (C j).eval x * muDensity x = 0 := by
  have hg : Continuous fun x => (C j).eval x * muDensity x :=
    (C j).continuous.mul continuous_muDensity
  have h := integral_two_cos _ hg 0 π
  rw [cos_zero, cos_pi] at h
  norm_num at h
  rw [h, intervalIntegral.integral_congr (g := fun θ => 2 / π * (sin ((j + 1) * θ) * sin θ))]
  · rw [intervalIntegral.integral_const_mul, integral_sin_mul_sin j hj]
    have s1 : sin ((j : ℝ) * π) = 0 := sin_nat_mul_pi j
    have s2 : sin (((j : ℝ) + 2) * π) = 0 := by exact_mod_cast sin_nat_mul_pi (j + 2)
    simp [s1, s2]
  · intro θ hθ
    rw [Set.uIcc_of_le pi_pos.le] at hθ
    simp only [muDensity]
    rw [sqrt_four_sub_two_cos_sq hθ.1 hθ.2, ← sec1_2_C_two_cos_proof j θ]
    field_simp

theorem sec1_2_even_mean_zero_plus_proof (b : ℕ) (hb : 1 ≤ b) :
    ∫ x in (0 : ℝ)..2, (C (2 * b)).eval x * muPlusDensity x = 0 := by
  have hg : Continuous fun x => (C (2 * b)).eval x * muPlusDensity x :=
    (C (2 * b)).continuous.mul continuous_muPlusDensity
  have h := integral_two_cos _ hg 0 (π / 2)
  rw [cos_zero, cos_pi_div_two] at h
  norm_num at h
  rw [h, intervalIntegral.integral_congr
    (g := fun θ => 4 / π * (sin ((((2 * b : ℕ) : ℝ) + 1) * θ) * sin θ))]
  · rw [intervalIntegral.integral_const_mul, integral_sin_mul_sin (2 * b) (by omega)]
    have s1 : sin (((2 * b : ℕ) : ℝ) * (π / 2)) = 0 := by
      rw [show ((2 * b : ℕ) : ℝ) * (π / 2) = (b : ℕ) * π by push_cast; ring]
      exact sin_nat_mul_pi b
    have s2 : sin ((((2 * b : ℕ) : ℝ) + 2) * (π / 2)) = 0 := by
      rw [show (((2 * b : ℕ) : ℝ) + 2) * (π / 2) = ((b + 1 : ℕ) : ℝ) * π by push_cast; ring]
      exact sin_nat_mul_pi (b + 1)
    rw [s1, s2]
    simp
  · intro θ hθ
    rw [Set.uIcc_of_le (by positivity)] at hθ
    simp only [muPlusDensity]
    rw [sqrt_four_sub_two_cos_sq hθ.1 (by linarith [hθ.2, pi_pos]),
      ← sec1_2_C_two_cos_proof (2 * b) θ]
    field_simp
    ring

/-! ## (3.5): the doubling identities -/

private theorem C_double_aux (x : ℝ) (n : ℕ) :
    (C (2 * n + 1)).eval x = x * (C n).eval (x ^ 2 - 2) ∧
    (C (2 * n + 2)).eval x = (C (n + 1)).eval (x ^ 2 - 2) + (C n).eval (x ^ 2 - 2) := by
  induction n with
  | zero =>
    refine ⟨by simp [C], ?_⟩
    rw [C_eval_rec 0 (2 * 0 + 2) rfl]
    simp [C]
    ring
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : (C (2 * (n + 1) + 1)).eval x = x * (C (n + 1)).eval (x ^ 2 - 2) := by
      rw [C_eval_rec (2 * n + 1) _ (by omega), show 2 * n + 1 + 1 = 2 * n + 2 by omega, h2, h1]
      ring
    refine ⟨h3, ?_⟩
    rw [C_eval_rec (2 * n + 2) _ (by omega), show 2 * n + 2 + 1 = 2 * (n + 1) + 1 by omega, h3,
      h2, C_eval_rec n (n + 1 + 1) rfl]
    ring

private theorem C_two_mul_eval_sq_sub_two (x : ℝ) (b : ℕ) (hb : 1 ≤ b) :
    (C (2 * b)).eval x = (C b).eval (x ^ 2 - 2) + (C (b - 1)).eval (x ^ 2 - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, show n + 1 - 1 = n by omega]
  exact (C_double_aux x n).2

private theorem C_add_aux (x : ℝ) (m n : ℕ) :
    (C (m + n + 2)).eval x =
      (C (m + 1)).eval x * (C (n + 1)).eval x - (C m).eval x * (C n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [C_eval_rec m _ (by omega)]
    simp [C]
    ring
  | one =>
    rw [C_eval_rec (m + 1) _ (by omega), C_eval_rec m (m + 1 + 1) rfl, C_eval_rec 0 (1 + 1) rfl]
    simp [C]
    ring
  | more n h0 h1 =>
    rw [C_eval_rec (m + n + 2) _ (by omega), show m + n + 2 + 1 = m + (n + 1) + 2 by omega, h1,
      h0, C_eval_rec (n + 1) (n + 2 + 1) (by omega), C_eval_rec n (n + 1 + 1) rfl]
    ring

private theorem C_two_mul_eval_sq_sub_sq (x : ℝ) (b : ℕ) (hb : 1 ≤ b) :
    (C (2 * b)).eval x = (C b).eval x ^ 2 - (C (b - 1)).eval x ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  rw [show 2 * (n + 1) = n + n + 2 by omega, show n + 1 - 1 = n by omega, C_add_aux]
  ring

/-! ## (3.5) -/

theorem formula_3_5_proof {d : ℕ} (b : Fin d → ℕ) (hb : ∀ i, 1 ≤ b i) (x : Fin d → ℝ) :
    (∏ i, (C (2 * b i)).eval (x i) =
      ∑ e : Fin d → Bool, ∏ i, (C (b i - (e i).toNat)).eval (x i ^ 2 - 2)) ∧
    (∏ i, (C (2 * b i)).eval (x i) =
      ∑ e : Fin d → Bool,
        (-1 : ℝ) ^ (∑ i, (e i).toNat) * ∏ i, (C (b i - (e i).toNat)).eval (x i) ^ 2) := by
  constructor
  · have h : ∀ i, (C (2 * b i)).eval (x i) =
        ∑ e : Bool, (C (b i - e.toNat)).eval (x i ^ 2 - 2) := by
      intro i
      rw [Fintype.sum_bool]
      simp only [Bool.toNat_true, Bool.toNat_false, Nat.sub_zero]
      rw [C_two_mul_eval_sq_sub_two (x i) (b i) (hb i)]
      ring
    rw [Finset.prod_congr rfl (fun i _ => h i)]
    exact Fintype.prod_sum (fun i (e : Bool) => (C (b i - e.toNat)).eval (x i ^ 2 - 2))
  · have h : ∀ i, (C (2 * b i)).eval (x i) =
        ∑ e : Bool, (-1 : ℝ) ^ e.toNat * (C (b i - e.toNat)).eval (x i) ^ 2 := by
      intro i
      rw [Fintype.sum_bool]
      simp only [Bool.toNat_true, Bool.toNat_false, Nat.sub_zero]
      rw [C_two_mul_eval_sq_sub_sq (x i) (b i) (hb i)]
      ring
    rw [Finset.prod_congr rfl (fun i _ => h i), Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end MixedSatoTate
