import HilbertInverseGenerator.BlockCalculus

/-!
# The doubly exponential sequence and the variation of the exponentials

`y 0 = 1`, `y (k+1) = y k ^ 2 + 1`; the eigenvalues are `ev k = (-1 + i y (k+1))⁻¹`.
The variation of `k ↦ exp (t (ev k + 1 / y (2N+1)))`, `k < 2N`, is at most `4` for all `t ≥ 0`.
-/

namespace HilbertInverseGenerator

open Finset

/-- The doubly exponential sequence `1, 2, 5, 26, 677, …`. -/
def y : ℕ → ℕ
  | 0 => 1
  | k + 1 => y k ^ 2 + 1

theorem y_succ (k : ℕ) : ((y (k + 1) : ℕ) : ℝ) = (y k : ℝ) ^ 2 + 1 := by simp [y]

theorem y_pos (k : ℕ) : 0 < (y k : ℝ) := by
  cases k with
  | zero => simp [y]
  | succ k => rw [y_succ]; positivity

theorem y_le_succ (k : ℕ) : (y k : ℝ) ≤ y (k + 1) := by
  rw [y_succ]; nlinarith [sq_nonneg ((y k : ℝ) - 1)]

theorem y_mono {i j : ℕ} (h : i ≤ j) : (y i : ℝ) ≤ y j :=
  monotone_nat_of_le_succ (f := fun k => (y k : ℝ)) y_le_succ h

theorem two_le_y (k : ℕ) : (2 : ℝ) ≤ y (k + 1) := by
  have := y_mono (show 1 ≤ k + 1 by omega)
  have h : (y 1 : ℝ) = 2 := by norm_num [y]
  linarith

theorem five_le_y (k : ℕ) : (5 : ℝ) ≤ y (k + 2) := by
  have := y_mono (show 2 ≤ k + 2 by omega)
  have h : (y 2 : ℝ) = 5 := by norm_num [y]
  linarith

theorem pow_five_mul_le (k j : ℕ) : (5 : ℝ) ^ j * y (k + 2) ≤ y (k + 2 + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := five_le_y (k + j)
    rw [show k + j + 2 = k + 2 + j by ring] at h
    rw [show k + 2 + (j + 1) = (k + 2 + j) + 1 by ring, y_succ (k + 2 + j), pow_succ]
    nlinarith

/-- Eigenvalues of the inverse of a block. -/
noncomputable def mu (k : ℕ) : ℂ := -1 + Complex.I * (y (k + 1) : ℂ)

/-- Eigenvalues of a block. -/
noncomputable def ev (k : ℕ) : ℂ := (mu k)⁻¹

theorem mu_re (k : ℕ) : (mu k).re = -1 := by simp [mu]

theorem mu_im (k : ℕ) : (mu k).im = y (k + 1) := by simp [mu]

theorem mu_ne_zero (k : ℕ) : mu k ≠ 0 := fun h => by
  have := mu_re k
  rw [h] at this
  norm_num at this

theorem ev_mul_mu (k : ℕ) : ev k * mu k = 1 := inv_mul_cancel₀ (mu_ne_zero k)

theorem norm_mu_sq (k : ℕ) : ‖mu k‖ ^ 2 = y (k + 2) := by
  have h : (y (k + 2) : ℝ) = (y (k + 1) : ℝ) ^ 2 + 1 := y_succ (k + 1)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mu_re, mu_im, h]; ring

theorem ev_re (k : ℕ) : (ev k).re = -(1 / (y (k + 2) : ℝ)) := by
  rw [ev, Complex.inv_re, mu_re, Complex.normSq_eq_norm_sq, norm_mu_sq]; ring

theorem y_le_norm_mu (k : ℕ) : (y (k + 1) : ℝ) ≤ ‖mu k‖ := by
  have h := Complex.abs_im_le_norm (mu k)
  rwa [mu_im, abs_of_pos (y_pos _)] at h

theorem norm_mu_sub (k : ℕ) : ‖mu k - mu (k + 1)‖ = y (k + 2) - y (k + 1) := by
  have h : mu k - mu (k + 1) = ((((y (k + 1) : ℝ) - y (k + 2)) : ℝ) : ℂ) * Complex.I := by
    simp only [mu]; push_cast; ring
  have := y_le_succ (k + 1)
  rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (by linarith)]
  ring

theorem norm_ev_sub_le (k : ℕ) :
    ‖ev k - ev (k + 1)‖ ≤ 1 / (y (k + 1) : ℝ) - 1 / (y (k + 2) : ℝ) := by
  have a := mu_ne_zero k
  have b := mu_ne_zero (k + 1)
  have h : ev k - ev (k + 1) = -(mu k - mu (k + 1)) / (mu k * mu (k + 1)) := by
    simp only [ev]; field_simp; ring
  have p1 := y_pos (k + 1)
  have p2 := y_pos (k + 2)
  have hy := y_le_succ (k + 1)
  rw [h, norm_div, norm_neg, norm_mul, norm_mu_sub]
  calc _ ≤ ((y (k + 2) : ℝ) - y (k + 1)) / (y (k + 1) * y (k + 2)) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity)
          (mul_le_mul (y_le_norm_mu k) (y_le_norm_mu (k + 1)) p2.le (norm_nonneg _))
    _ = _ := by field_simp

theorem variation_ev_le (m : ℕ) : variation ev m ≤ 1 / 2 := by
  calc _ ≤ ∑ k ∈ range m, (1 / (y (k + 1) : ℝ) - 1 / (y (k + 1 + 1) : ℝ)) :=
        sum_le_sum fun k _ => norm_ev_sub_le k
    _ = 1 / (y 1 : ℝ) - 1 / (y (m + 1) : ℝ) :=
        Finset.sum_range_sub' (fun k => 1 / (y (k + 1) : ℝ)) m
    _ ≤ _ := by
        have := y_pos (m + 1)
        have h : (y 1 : ℝ) = 2 := by norm_num [y]
        rw [h]
        have : 0 < 1 / (y (m + 1) : ℝ) := by positivity
        linarith

theorem norm_ev_le_one (k : ℕ) : ‖ev k‖ ≤ 1 := by
  rw [ev, norm_inv]
  exact inv_le_one_of_one_le₀ (by linarith [y_le_norm_mu k, two_le_y k])

theorem variation_mu (m : ℕ) : variation mu m = y (m + 1) - y 1 := by
  simp only [variation, norm_mu_sub]
  exact Finset.sum_range_sub (fun k => (y (k + 1) : ℝ)) m

/-- The exponential is `1`-Lipschitz on the closed left half-plane. -/
theorem norm_exp_sub_exp_le {a b : ℂ} (ha : a.re ≤ 0) (hb : b.re ≤ 0) :
    ‖Complex.exp a - Complex.exp b‖ ≤ ‖a - b‖ := by
  have hconv : Convex ℝ {z : ℂ | z.re ≤ 0} := convex_halfSpace_re_le 0
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Complex.exp)
    (f' := Complex.exp) (C := 1) (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.2 hz)
    (show b ∈ {z : ℂ | z.re ≤ 0} from hb) (show a ∈ {z : ℂ | z.re ≤ 0} from ha)
  simpa using h

/-- The shifted exponential sequence of the block with `2N` eigenvalues. -/
noncomputable def shiftedExp (N : ℕ) (t : ℝ) (k : ℕ) : ℂ :=
  Complex.exp ((t : ℂ) * (ev k + ((1 / (y (2 * N + 1) : ℝ) : ℝ) : ℂ)))

/-- Moduli of the shifted exponentials. -/
noncomputable def modulus (N : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(t * (1 / (y (k + 2) : ℝ) - 1 / (y (2 * N + 1) : ℝ))))

theorem norm_shiftedExp (N : ℕ) (t : ℝ) (k : ℕ) : ‖shiftedExp N t k‖ = modulus N t k := by
  rw [shiftedExp, Complex.norm_exp, modulus, Complex.re_ofReal_mul, Complex.add_re, ev_re,
    Complex.ofReal_re]
  congr 1; ring

theorem gap_nonneg {N k : ℕ} (hk : k < 2 * N) :
    0 ≤ 1 / (y (k + 2) : ℝ) - 1 / (y (2 * N + 1) : ℝ) :=
  sub_nonneg.2 (one_div_le_one_div_of_le (y_pos _) (y_mono (by omega)))

theorem modulus_le_one {N k : ℕ} (hk : k < 2 * N) {t : ℝ} (ht : 0 ≤ t) : modulus N t k ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht (gap_nonneg hk)))

theorem modulus_pos (N : ℕ) (t : ℝ) (k : ℕ) : 0 < modulus N t k := Real.exp_pos _

theorem norm_shiftedExp_sub_le_add (N : ℕ) (t : ℝ) (k : ℕ) :
    ‖shiftedExp N t k - shiftedExp N t (k + 1)‖ ≤ modulus N t k + modulus N t (k + 1) := by
  rw [← norm_shiftedExp, ← norm_shiftedExp]; exact norm_sub_le _ _

theorem norm_shiftedExp_sub_le_lip {N k : ℕ} (hk : k + 1 < 2 * N) {t : ℝ} (ht : 0 ≤ t) :
    ‖shiftedExp N t k - shiftedExp N t (k + 1)‖
      ≤ t * (1 / (y (k + 1) : ℝ)) - t * (1 / (y (k + 1 + 1) : ℝ)) := by
  have re : ∀ j, j < 2 * N →
      ((t : ℂ) * (ev j + ((1 / (y (2 * N + 1) : ℝ) : ℝ) : ℂ))).re ≤ 0 := by
    intro j hj
    rw [Complex.re_ofReal_mul, Complex.add_re, ev_re, Complex.ofReal_re]
    nlinarith [gap_nonneg hj]
  refine (norm_exp_sub_exp_le (re k (by omega)) (re (k + 1) hk)).trans ?_
  rw [← mul_sub, add_sub_add_right_eq_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (norm_ev_sub_le k) ht

/-- The part of the sequence that has already decayed contributes at most `1/2`. -/
theorem sum_modulus_le {N P : ℕ} (hP : P + 1 ≤ 2 * N) {t : ℝ} (ht : (y (P + 1) : ℝ) ≤ t) :
    ∑ k ∈ range P, modulus N t k ≤ 1 / 2 := by
  have e0 : Real.exp (-(4 / 5)) ≤ 0.4582 := by
    have a : (1.05 : ℝ) ^ 16 ≤ Real.exp (4 / 5) := by
      have h := Real.add_one_le_exp (1 / 20 : ℝ)
      calc (1.05 : ℝ) ^ 16 ≤ Real.exp (1 / 20) ^ 16 := by
            apply pow_le_pow_left₀ (by norm_num); linarith
        _ = Real.exp (4 / 5) := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg]
    refine (inv_anti₀ (by norm_num) a).trans ?_
    norm_num
  have e4 : Real.exp (-4) ≤ 1 / 16 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    have a : (16 : ℝ) ≤ Real.exp 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ Real.exp 1 ^ 4 := by apply pow_le_pow_left₀ (by norm_num); linarith
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) a
  have term : ∀ j k, k + j + 1 = P → modulus N t k ≤ 0.4582 * (1 / 16) ^ j := by
    intro j k hjk
    have p1 := y_pos (k + 2)
    have p2 := y_pos (2 * N + 1)
    have h1 : (5 : ℝ) ^ j * y (k + 2) ≤ y (P + 1) := by
      have := pow_five_mul_le k j
      rwa [show k + 2 + j = P + 1 by omega] at this
    have hgap := gap_nonneg (show k < 2 * N by omega)
    have h2 : (y (P + 1) : ℝ) * (1 / (y (2 * N + 1) : ℝ)) ≤ 1 / 5 := by
      have a := y_mono hP
      have b := y_succ (2 * N)
      have c : (5 : ℝ) ≤ y (2 * N) := by
        have := five_le_y (2 * N - 2)
        rwa [show 2 * N - 2 + 2 = 2 * N by omega] at this
      rw [mul_one_div, div_le_iff₀ p2]
      nlinarith
    have h3 : (5 : ℝ) ^ j ≤ y (P + 1) * (1 / (y (k + 2) : ℝ)) := by
      rw [mul_one_div, le_div_iff₀ p1]; exact h1
    have h4 : 1 + 4 * (j : ℝ) ≤ 5 ^ j := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 4 by norm_num) j
      norm_num at this; linarith
    have h5 : 4 / 5 + 4 * (j : ℝ) ≤ t * (1 / (y (k + 2) : ℝ) - 1 / (y (2 * N + 1) : ℝ)) := by
      have := mul_le_mul_of_nonneg_right ht hgap
      rw [mul_sub] at this
      linarith
    calc modulus N t k ≤ Real.exp (-(4 / 5) + j * (-4)) := by
          rw [modulus]; apply Real.exp_le_exp.2; linarith
      _ = Real.exp (-(4 / 5)) * Real.exp (-4) ^ j := by rw [Real.exp_add, Real.exp_nat_mul]
      _ ≤ _ := by gcongr
  rw [← sum_range_reflect]
  calc _ ≤ ∑ j ∈ range P, 0.4582 * (1 / 16 : ℝ) ^ j := by
        refine sum_le_sum fun j hj => term j _ ?_
        have := mem_range.1 hj
        omega
    _ = 0.4582 * ∑ j ∈ range P, (1 / 16 : ℝ) ^ j := by rw [mul_sum]
    _ ≤ 0.4582 * (16 / 15) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [geom_sum_eq (by norm_num)]
        have : (0 : ℝ) < (1 / 16) ^ P := by positivity
        have e : ((1 / 16 : ℝ) ^ P - 1) / (1 / 16 - 1) = 16 / 15 * (1 - (1 / 16) ^ P) := by
          rw [div_eq_iff (by norm_num)]; ring
        rw [e]
        linarith
    _ ≤ 1 / 2 := by norm_num

/-- **Variation estimate** with the constant `4`, uniformly in `N` and `t ≥ 0`. -/
theorem variation_shiftedExp_le (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    variation (shiftedExp N t) (2 * N - 1) ≤ 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [variation]
  -- sums over an initial segment
  have head : ∀ p, p ≤ 2 * N - 1 → ∑ k ∈ range p, ‖shiftedExp N t k - shiftedExp N t (k + 1)‖
      ≤ ∑ k ∈ range p, modulus N t k + ∑ k ∈ range p, modulus N t (k + 1) := by
    intro p _
    rw [← sum_add_distrib]
    exact sum_le_sum fun k _ => norm_shiftedExp_sub_le_add N t k
  have shift : ∀ p, ∑ k ∈ range p, modulus N t (k + 1) ≤ ∑ k ∈ range p, modulus N t k
      + modulus N t p := by
    intro p
    have h := Finset.sum_range_succ' (modulus N t) p
    rw [sum_range_succ] at h
    linarith [modulus_pos N t 0]
  -- the first index at which `y` exceeds `t`
  by_cases hex : ∃ k, k ≤ 2 * N - 1 ∧ t < y (k + 1)
  · classical
    let p := Nat.find hex
    obtain ⟨hp, hpt⟩ : p ≤ 2 * N - 1 ∧ t < y (p + 1) := Nat.find_spec hex
    have hmin : ∀ k < p, (y (k + 1) : ℝ) ≤ t := by
      intro k hk
      have := Nat.find_min hex hk
      by_contra hh
      exact this ⟨by omega, lt_of_not_ge hh⟩
    have hsplit : variation (shiftedExp N t) (2 * N - 1)
        = ∑ k ∈ range p, ‖shiftedExp N t k - shiftedExp N t (k + 1)‖
          + ∑ k ∈ range (2 * N - 1 - p),
            ‖shiftedExp N t (p + k) - shiftedExp N t (p + k + 1)‖ := by
      rw [variation, ← Finset.sum_range_add, show p + (2 * N - 1 - p) = 2 * N - 1 by omega]
    have tail : ∑ k ∈ range (2 * N - 1 - p),
        ‖shiftedExp N t (p + k) - shiftedExp N t (p + k + 1)‖
          ≤ t * (1 / (y (p + 1) : ℝ) - 1 / (y (2 * N + 1) : ℝ)) := by
      calc _ ≤ ∑ k ∈ range (2 * N - 1 - p),
            (t * (1 / (y (p + k + 1) : ℝ)) - t * (1 / (y (p + (k + 1) + 1) : ℝ))) := by
              refine sum_le_sum fun k hk => ?_
              have := mem_range.1 hk
              exact norm_shiftedExp_sub_le_lip (by omega) ht
        _ = t * (1 / (y (p + 0 + 1) : ℝ)) - t * (1 / (y (p + (2 * N - 1 - p) + 1) : ℝ)) :=
              Finset.sum_range_sub' (fun k => t * (1 / (y (p + k + 1) : ℝ))) _
        _ ≤ _ := by
              rw [show p + (2 * N - 1 - p) + 1 = 2 * N by omega, add_zero, mul_sub]
              have := one_div_le_one_div_of_le (y_pos (2 * N)) (y_le_succ (2 * N))
              have := mul_le_mul_of_nonneg_left this ht
              linarith
    rw [hsplit]
    rcases Nat.eq_zero_or_pos p with h0 | hp0
    · -- nothing has decayed yet
      have ty : t * (1 / (y (p + 1) : ℝ)) ≤ 1 := by
        rw [mul_one_div, div_le_one (y_pos _)]; exact hpt.le
      have : 0 ≤ t * (1 / (y (2 * N + 1) : ℝ)) := by have := y_pos (2 * N + 1); positivity
      rw [mul_sub] at tail
      have hz : ∑ k ∈ range p, ‖shiftedExp N t k - shiftedExp N t (k + 1)‖ = 0 := by
        rw [h0]; simp
      rw [hz]; linarith
    · obtain ⟨P, hP⟩ : ∃ P, p = P + 1 := ⟨p - 1, by omega⟩
      have small := sum_modulus_le (N := N) (P := P) (by omega) (hmin P (by omega))
      have h1 := head p hp
      have h2 := shift p
      have h3 := modulus_le_one (N := N) (k := p) (by omega) ht
      have h4 : ∑ k ∈ range p, modulus N t k = ∑ k ∈ range P, modulus N t k + modulus N t P := by
        rw [hP, sum_range_succ]
      -- `x + 2 exp(-x) ≤ 2` on `[0,1]`
      set x := t * (1 / (y (p + 1) : ℝ) - 1 / (y (2 * N + 1) : ℝ)) with hx
      have hx0 : 0 ≤ x := by
        have := gap_nonneg (N := N) (k := P) (by omega)
        rw [show P + 2 = p + 1 by omega] at this
        exact mul_nonneg ht this
      have hx1 : x ≤ 1 := by
        have ty : t * (1 / (y (p + 1) : ℝ)) ≤ 1 := by
          rw [mul_one_div, div_le_one (y_pos _)]; exact hpt.le
        have : 0 ≤ t * (1 / (y (2 * N + 1) : ℝ)) := by have := y_pos (2 * N + 1); positivity
        rw [hx, mul_sub]; linarith
      have hmod : modulus N t P = Real.exp (-x) := by
        rw [modulus, show P + 2 = p + 1 by omega]
      have hexp : x + 2 * Real.exp (-x) ≤ 2 := by
        have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
          (show 0 ≤ 1 - x by linarith) hx0 (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at hc
        have h1e : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        nlinarith
      rw [hmod] at h4
      linarith
  · -- the whole sequence but its last term has decayed
    have hall : (y (2 * N - 1 + 1) : ℝ) ≤ t := by
      by_contra hh
      exact hex ⟨2 * N - 1, le_rfl, lt_of_not_ge hh⟩
    have small := sum_modulus_le (N := N) (P := 2 * N - 1) (by omega) hall
    have h1 := head (2 * N - 1) le_rfl
    have h2 := shift (2 * N - 1)
    have h3 := modulus_le_one (N := N) (k := 2 * N - 1) (by omega) ht
    rw [variation]
    linarith

end HilbertInverseGenerator
