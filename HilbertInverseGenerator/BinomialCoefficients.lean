import Mathlib

/-!
# Taylor coefficients of `(1 - x)^(-θ)`

Recursions, convolution identities, a truncated Beta sum and a telescoping bound for the
square sum.
-/

namespace HilbertInverseGenerator

open Finset

/-- The Taylor coefficients of `(1 - x)^(-θ)`. -/
noncomputable def coef (θ : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => coef θ r * (θ + r) / (r + 1)

theorem coef_zero (θ : ℝ) : coef θ 0 = 1 := rfl

theorem coef_succ (θ : ℝ) (r : ℕ) : ((r : ℝ) + 1) * coef θ (r + 1) = (θ + r) * coef θ r := by
  have : (r : ℝ) + 1 ≠ 0 := by positivity
  simp only [coef]
  field_simp

theorem coef_pos {θ : ℝ} (hθ : 0 < θ) (r : ℕ) : 0 < coef θ r := by
  induction r with
  | zero => simp [coef]
  | succ r ih => simp only [coef]; positivity

/-- Lowering the parameter by one. -/
theorem coef_shift (θ : ℝ) (r : ℕ) : ((r : ℝ) + 1) * coef θ (r + 1) = θ * coef (1 + θ) r := by
  induction r with
  | zero => simp [coef]
  | succ r ih =>
    have h1 := coef_succ θ (r + 1)
    have h2 := coef_succ (1 + θ) r
    have h0 : (r : ℝ) + 1 ≠ 0 := by positivity
    push_cast at h1 ⊢
    rw [h1]
    apply mul_left_cancel₀ h0
    calc ((r : ℝ) + 1) * ((θ + (r + 1)) * coef θ (r + 1))
        = (θ + (r + 1)) * (((r : ℝ) + 1) * coef θ (r + 1)) := by ring
      _ = θ * ((1 + θ + r) * coef (1 + θ) r) := by rw [ih]; ring
      _ = _ := by rw [← h2]; ring

theorem coef_zero_param (r : ℕ) : coef 0 (r + 1) = 0 := by
  have h := coef_shift 0 r
  have h0 : (r : ℝ) + 1 ≠ 0 := by positivity
  simpa [h0] using h

/-- Partial sums of the coefficients. -/
theorem sum_coef (θ : ℝ) (m : ℕ) : ∑ r ∈ range (m + 1), coef θ r = coef (1 + θ) m := by
  induction m with
  | zero => simp [coef]
  | succ m ih =>
    rw [sum_range_succ, ih]
    have h1 := coef_shift θ m
    have h2 := coef_succ (1 + θ) m
    have h0 : (m : ℝ) + 1 ≠ 0 := by positivity
    apply mul_left_cancel₀ h0
    rw [mul_add, h1, h2]
    ring

/-- The convolution identity of the binomial series. -/
theorem coef_conv (θ η : ℝ) (m : ℕ) :
    ∑ p ∈ antidiagonal m, coef θ p.1 * coef η p.2 = coef (θ + η) m := by
  induction m with
  | zero => simp [coef]
  | succ m ih =>
    have h0 : (m : ℝ) + 1 ≠ 0 := by positivity
    apply mul_left_cancel₀ h0
    rw [coef_succ, ← ih, mul_sum, mul_sum]
    have e1 : ∀ p ∈ antidiagonal (m + 1), ((m : ℝ) + 1) * (coef θ p.1 * coef η p.2)
        = (p.1 * coef θ p.1) * coef η p.2 + coef θ p.1 * (p.2 * coef η p.2) := by
      intro p hp
      have : (p.1 : ℝ) + p.2 = m + 1 := by exact_mod_cast mem_antidiagonal.1 hp
      rw [← this]; ring
    rw [sum_congr rfl e1, sum_add_distrib, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ' (n := m)
        (f := fun p => coef θ p.1 * ((p.2 : ℝ) * coef η p.2))]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.cast_add, Nat.cast_one]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have : (p.1 : ℝ) + p.2 = m := by exact_mod_cast mem_antidiagonal.1 hp
    rw [coef_succ, coef_succ, ← this]; ring

theorem coef_conv_range (θ η : ℝ) (m : ℕ) :
    ∑ s ∈ range (m + 1), coef θ (m - s) * coef η s = coef (θ + η) m := by
  rw [← coef_conv]
  refine Eq.trans ?_
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coef θ i * coef η j) m).symm
  refine Eq.trans ?_ (sum_range_reflect (fun i => coef θ i * coef η (m - i)) (m + 1))
  refine sum_congr rfl fun s hs => ?_
  have := mem_range.1 hs
  change _ = coef θ (m + 1 - 1 - s) * coef η (m - (m + 1 - 1 - s))
  rw [show m + 1 - 1 - s = m - s by omega, show m - (m - s) = s by omega]

/-- The truncated convolution of the coefficients with parameters `θ` and `-θ`. -/
theorem coef_partial_conv (θ : ℝ) (q p : ℕ) :
    ((p : ℝ) + q) * ∑ s ∈ range (q + 1), coef θ (p + q - s) * coef (-θ) s
      = p * coef θ p * coef (1 - θ) q := by
  induction q generalizing p with
  | zero => simp [coef]
  | succ q ih =>
    rw [sum_range_succ]
    have e : ∑ s ∈ range (q + 1), coef θ (p + (q + 1) - s) * coef (-θ) s
        = ∑ s ∈ range (q + 1), coef θ (p + 1 + q - s) * coef (-θ) s :=
      sum_congr rfl fun s _ => by rw [show p + (q + 1) - s = p + 1 + q - s by omega]
    have h := ih (p + 1)
    have h1 := coef_succ θ p
    have h2 := coef_shift (-θ) q
    have h3 := coef_succ (1 - θ) q
    rw [show (1 : ℝ) + -θ = 1 - θ by ring] at h2
    have h0 : (q : ℝ) + 1 ≠ 0 := by positivity
    rw [e, show p + (q + 1) - (q + 1) = p by omega]
    push_cast at h ⊢
    rw [show (p : ℝ) + (q + 1) = p + 1 + q by ring, mul_add, h]
    apply mul_left_cancel₀ h0
    linear_combination ((q : ℝ) + 1) * coef (1 - θ) q * h1 + ((p : ℝ) + 1 + q) * coef θ p * h2
      - p * coef θ p * h3

/-- The coefficients in terms of the Gamma function. -/
theorem coef_eq_Gamma {s : ℝ} (hs : 0 < s) (r : ℕ) :
    coef s r = Real.Gamma (r + s) / (Real.Gamma s * Real.Gamma (r + 1)) := by
  have hG := (Real.Gamma_pos_of_pos hs).ne'
  induction r with
  | zero => simp [coef, hG]
  | succ r ih =>
    have h1 : Real.Gamma (((r + 1 : ℕ) : ℝ) + s) = (r + s) * Real.Gamma (r + s) := by
      rw [← Real.Gamma_add_one (by positivity)]; congr 1; push_cast; ring
    have h2 : Real.Gamma (((r + 1 : ℕ) : ℝ) + 1) = (r + 1) * Real.Gamma (r + 1) := by
      rw [← Real.Gamma_add_one (by positivity)]; congr 1; push_cast; ring
    have h3 := (Real.Gamma_pos_of_pos (show (0 : ℝ) < r + 1 by positivity)).ne'
    have h4 : (r : ℝ) + 1 ≠ 0 := by positivity
    rw [h1, h2]
    simp only [coef]
    rw [ih]
    field_simp
    ring

/-- A truncated Beta integral: partial sums of `∑ coef s q / (p + 1 + q)`. -/
theorem sum_coef_div_le {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (N p : ℕ) :
    ∑ q ∈ range N, coef s q / ((p : ℝ) + 1 + q)
      ≤ Real.Gamma (p + 1) * Real.Gamma (1 - s) / Real.Gamma (p + 2 - s) := by
  induction p with
  | zero =>
    have key : ∀ N : ℕ, (1 - s) * ∑ q ∈ range N, coef s q / (((0 : ℕ) : ℝ) + 1 + q)
        = 1 - coef s N := by
      intro N
      induction N with
      | zero => simp [coef]
      | succ N ih =>
        have h0 : (N : ℝ) + 1 ≠ 0 := by positivity
        rw [sum_range_succ, mul_add, ih]
        have h := coef_succ s N
        have h' : coef s (N + 1) = (s + N) * coef s N / (N + 1) := by
          rw [← h]; field_simp
        rw [h']
        push_cast
        rw [show (0 : ℝ) + 1 + N = N + 1 by ring]
        field_simp
        ring
    have h1 : 0 < 1 - s := by linarith
    have h2 := (Real.Gamma_pos_of_pos h1).ne'
    have h3 : Real.Gamma (((0 : ℕ) : ℝ) + 2 - s) = (1 - s) * Real.Gamma (1 - s) := by
      rw [← Real.Gamma_add_one h1.ne']; congr 1; push_cast; ring
    rw [h3]
    have h4 : Real.Gamma (((0 : ℕ) : ℝ) + 1) = 1 := by simp
    rw [h4, one_mul, show Real.Gamma (1 - s) / ((1 - s) * Real.Gamma (1 - s)) = 1 / (1 - s) by
      field_simp, le_div_iff₀ h1, mul_comm, key N]
    linarith [coef_pos hs N]
  | succ p ih =>
    have key : ∀ N : ℕ, ((p : ℝ) + 2 - s) * ∑ q ∈ range N, coef s q / (((p + 1 : ℕ) : ℝ) + 1 + q)
        = ((p : ℝ) + 1) * ∑ q ∈ range N, coef s q / ((p : ℝ) + 1 + q)
          - N * coef s N / (p + 1 + N) := by
      intro N
      induction N with
      | zero => simp
      | succ N ihN =>
        have h := coef_succ s N
        have h1 : (p : ℝ) + 1 + N ≠ 0 := by positivity
        have h2 : (p : ℝ) + 1 + 1 + N ≠ 0 := by positivity
        rw [sum_range_succ, sum_range_succ, mul_add, mul_add, ihN]
        push_cast
        rw [show (p : ℝ) + 1 + (N + 1) = p + 1 + 1 + N by ring, h]
        field_simp
        ring
    have h1 : 0 < (p : ℝ) + 2 - s := by have : (0 : ℝ) ≤ p := p.cast_nonneg; linarith
    have h2 : 0 < (p : ℝ) + 1 := by positivity
    have hG := Real.Gamma_pos_of_pos h1
    have e1 : Real.Gamma (((p + 1 : ℕ) : ℝ) + 2 - s) = (p + 2 - s) * Real.Gamma (p + 2 - s) := by
      rw [← Real.Gamma_add_one h1.ne']; congr 1; push_cast; ring
    have e2 : Real.Gamma (((p + 1 : ℕ) : ℝ) + 1) = (p + 1) * Real.Gamma (p + 1) := by
      rw [← Real.Gamma_add_one h2.ne']; congr 1; push_cast; ring
    have hN : 0 ≤ (N : ℝ) * coef s N / (p + 1 + N) := by
      have := coef_pos hs N
      positivity
    rw [e1, e2]
    have h3 : ((p : ℝ) + 1) * Real.Gamma (p + 1) * Real.Gamma (1 - s)
        / ((p + 2 - s) * Real.Gamma (p + 2 - s))
        = ((p : ℝ) + 1) * (Real.Gamma (p + 1) * Real.Gamma (1 - s) / Real.Gamma (p + 2 - s))
          / (p + 2 - s) := by
      field_simp
    rw [h3, le_div_iff₀ h1, mul_comm, key N]
    have := mul_le_mul_of_nonneg_left ih h2.le
    linarith

/-- The midpoint form of the logarithmic convexity of the Gamma function. -/
theorem Gamma_sq_le {x : ℝ} (hx : 1 / 2 < x) :
    Real.Gamma x * Real.Gamma x ≤ Real.Gamma (x - 1 / 2) * Real.Gamma (x + 1 / 2) := by
  have h1 : 0 < x - 1 / 2 := by linarith
  have h2 : 0 < x + 1 / 2 := by linarith
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma h1 h2
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [show 1 / 2 * (x - 1 / 2) + 1 / 2 * (x + 1 / 2) = x by ring] at h
  have g0 := (Real.Gamma_pos_of_pos (show 0 < x by linarith)).le
  have g1 := (Real.Gamma_pos_of_pos h1).le
  have g2 := (Real.Gamma_pos_of_pos h2).le
  calc _ ≤ _ := mul_le_mul h h g0 (by positivity)
    _ = (Real.Gamma (x - 1 / 2) ^ (1 / 2 : ℝ) * Real.Gamma (x - 1 / 2) ^ (1 / 2 : ℝ))
        * (Real.Gamma (x + 1 / 2) ^ (1 / 2 : ℝ) * Real.Gamma (x + 1 / 2) ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.mul_self_sqrt g1, Real.mul_self_sqrt g2]

/-- A telescoping bound for the square sum of the coefficients of positive index. -/
theorem sum_coef_sq_le {θ : ℝ} (h1 : -(1 / 2) < θ) (h2 : θ < 1 / 2) (N : ℕ) :
    ∑ r ∈ range N, coef θ (r + 1) ^ 2 ≤ 2 * θ ^ 2 / ((1 + θ) * (1 - 2 * θ)) := by
  have h3 : 0 < 1 - 2 * θ := by linarith
  have h4 : 0 < 1 + θ := by linarith
  have key : ∀ N : ℕ, (1 - 2 * θ) * ∑ r ∈ range N, coef θ (r + 1) ^ 2
      ≤ 2 * θ ^ 2 / (1 + θ)
        - (((N : ℝ) + 1) * coef θ (N + 1)) ^ 2 / ((N : ℝ) + 1 - (1 - θ) / 2) := by
    intro N
    induction N with
    | zero =>
      have : coef θ 1 = θ := by simp [coef]
      simp only [range_zero, sum_empty, mul_zero, zero_add, this, Nat.cast_zero, one_mul]
      apply le_of_eq
      rw [show (1 : ℝ) - (1 - θ) / 2 = (1 + θ) / 2 by ring]
      field_simp
      ring
    | succ N ih =>
      have hN : (0 : ℝ) ≤ N := N.cast_nonneg
      have d1 : 0 < (N : ℝ) + 1 - (1 - θ) / 2 := by linarith
      have d2 : 0 < (N : ℝ) + 1 + 1 - (1 - θ) / 2 := by linarith
      have hs := coef_succ θ (N + 1)
      rw [sum_range_succ, mul_add]
      push_cast at hs ⊢
      rw [hs]
      have e : (((N : ℝ) + 1) * coef θ (N + 1)) ^ 2 / ((N : ℝ) + 1 - (1 - θ) / 2)
          - ((θ + (N + 1)) * coef θ (N + 1)) ^ 2 / ((N : ℝ) + 1 + 1 - (1 - θ) / 2)
          - (1 - 2 * θ) * coef θ (N + 1) ^ 2
          = coef θ (N + 1) ^ 2 * ((1 - θ) / 2) ^ 2
            / (((N : ℝ) + 1 - (1 - θ) / 2) * ((N : ℝ) + 1 + 1 - (1 - θ) / 2)) := by
        have d1' := d1.ne'
        have d2' := d2.ne'
        rw [div_sub_div _ _ d1' d2', sub_eq_iff_eq_add, div_add' _ _ _ (mul_ne_zero d1' d2')]
        congr 1
        ring
      have p : 0 ≤ coef θ (N + 1) ^ 2 * ((1 - θ) / 2) ^ 2
            / (((N : ℝ) + 1 - (1 - θ) / 2) * ((N : ℝ) + 1 + 1 - (1 - θ) / 2)) := by positivity
      linarith
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have d1 : 0 < (N : ℝ) + 1 - (1 - θ) / 2 := by linarith
  have p : 0 ≤ (((N : ℝ) + 1) * coef θ (N + 1)) ^ 2 / ((N : ℝ) + 1 - (1 - θ) / 2) := by positivity
  have h := key N
  rw [← div_div, le_div_iff₀ h3, mul_comm]
  linarith

end HilbertInverseGenerator
