import HilbertInverseGenerator.BinomialCoefficients

/-!
# Toeplitz fractional powers and the prefix projections

The weighted Schur test with quotients of Gamma values as weights gives
`‖T(θ) Π T(-θ) - Π‖ ≤ |tan (π θ)|` for `|θ| < 1/2` and every coordinate prefix `Π`. The bound is
classical; it reformulates the exact norm of the Riesz projection on a power-weighted `L²`-space.
-/

namespace HilbertInverseGenerator

open Finset Matrix
open scoped Matrix.Norms.L2Operator

/-- A pointwise criterion for the `ℓ²` operator norm. -/
theorem l2_norm_le_of_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x : ι → ℂ, ∑ i, ‖(M *ᵥ x) i‖ ^ 2 ≤ c ^ 2 * ∑ i, ‖x i‖ ^ 2) : ‖M‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℂ)]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact h x.ofLp

/-- The weighted Schur test. -/
theorem schur_test {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {c : ℝ} (hc : 0 ≤ c)
    (u v : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 < v j)
    (hrow : ∀ i, ∑ j, ‖M i j‖ * v j ≤ c * u i) (hcol : ∀ j, ∑ i, ‖M i j‖ * u i ≤ c * v j) :
    ‖M‖ ≤ c := by
  refine l2_norm_le_of_sq M hc fun x => ?_
  have h1 : ∀ i, ‖(M *ᵥ x) i‖ ^ 2 ≤ c * u i * ∑ j, ‖M i j‖ * (‖x j‖ ^ 2 / v j) := by
    intro i
    have a : ‖(M *ᵥ x) i‖ ≤ ∑ j, ‖M i j‖ * ‖x j‖ := by
      rw [Matrix.mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    have b : (∑ j, ‖M i j‖ * ‖x j‖) ^ 2
        ≤ (∑ j, ‖M i j‖ * v j) * ∑ j, ‖M i j‖ * (‖x j‖ ^ 2 / v j) := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun j _ => ?_) (fun j _ => ?_)
        fun j _ => ?_
      · exact mul_nonneg (norm_nonneg _) (hv j).le
      · have := hv j; positivity
      · have := (hv j).ne'; field_simp
    calc _ ≤ (∑ j, ‖M i j‖ * ‖x j‖) ^ 2 := by gcongr
      _ ≤ _ := b
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow i)
        (sum_nonneg fun j _ => by have := hv j; positivity)
  calc _ ≤ ∑ i, c * u i * ∑ j, ‖M i j‖ * (‖x j‖ ^ 2 / v j) := sum_le_sum fun i _ => h1 i
    _ = c * ∑ j, (∑ i, ‖M i j‖ * u i) * (‖x j‖ ^ 2 / v j) := by
      simp_rw [mul_sum, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    _ ≤ c * ∑ j, (c * v j) * (‖x j‖ ^ 2 / v j) := by
      gcongr with j _
      · have := hv j; positivity
      · exact hcol j
    _ = _ := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have := (hv j).ne'
      field_simp

/-- The lower triangular Toeplitz matrix `(I - R)^(-θ)`, `R` the shift on `ℂⁿ`. -/
noncomputable def toep (n : ℕ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if (j : ℕ) ≤ i then ((coef θ (i - j) : ℝ) : ℂ) else 0

theorem toep_apply (n : ℕ) (θ : ℝ) (i j : Fin n) :
    toep n θ i j = if (j : ℕ) ≤ i then ((coef θ (i - j) : ℝ) : ℂ) else 0 := rfl

/-- The coordinate projection onto the first `k` coordinates. -/
def prefixProj (n k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => if (i : ℕ) < k then 1 else 0

/-- Entries of a truncated product of two Toeplitz matrices. -/
theorem toep_prefix_toep (n k : ℕ) (θ η : ℝ) (i j : Fin n) :
    (toep n θ * prefixProj n k * toep n η) i j
      = ((∑ s ∈ range (min ((i : ℕ) + 1) k - (j : ℕ)), coef θ ((i : ℕ) - j - s) * coef η s : ℝ) : ℂ) := by
  rw [prefixProj, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, toep_apply]
  rw [Fin.sum_univ_eq_sum_range (fun l => ((if l ≤ (i : ℕ) then ((coef θ (i - l) : ℝ) : ℂ) else 0)
      * (if l < k then 1 else 0)) * (if (j : ℕ) ≤ l then ((coef η (l - j) : ℝ) : ℂ) else 0)) n]
  have hi := i.isLt
  have hsub : Ico (j : ℕ) (min ((i : ℕ) + 1) k) ⊆ range n := by
    intro l hl
    simp only [mem_Ico, mem_range] at hl ⊢
    omega
  rw [← sum_subset hsub]
  · rw [sum_Ico_eq_sum_range]
    push_cast
    refine sum_congr rfl fun s hs => ?_
    have hs' := mem_range.1 hs
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      show (j : ℕ) + s - j = s by omega, show (i : ℕ) - (j + s) = i - j - s by omega]
    ring
  · intro l _ hl
    simp only [mem_Ico, not_and, not_lt] at hl
    by_cases h1 : (j : ℕ) ≤ l
    · have h2 := hl h1
      by_cases h3 : l ≤ (i : ℕ)
      · rw [ite_eq_right (show ¬ l < k by omega)]; simp
      · rw [ite_eq_right h3]; simp
    · rw [ite_eq_right h1]; simp

theorem prefixProj_self (n : ℕ) : prefixProj n n = 1 := by
  rw [prefixProj, ← Matrix.diagonal_one]
  congr 1
  funext i
  simp

/-- The semigroup law for the fractional powers. -/
theorem toep_mul (n : ℕ) (θ η : ℝ) : toep n θ * toep n η = toep n (θ + η) := by
  have h : toep n θ * toep n η = toep n θ * prefixProj n n * toep n η := by
    rw [prefixProj_self, mul_one]
  rw [h]
  ext i j
  rw [toep_prefix_toep, toep_apply]
  have hi := i.isLt
  by_cases hij : (j : ℕ) ≤ i
  · rw [ite_eq_left hij, show min ((i : ℕ) + 1) n - j = (i - j) + 1 by omega, coef_conv_range]
  · rw [ite_eq_right hij, show min ((i : ℕ) + 1) n - j = 0 by omega]; simp

theorem toep_zero (n : ℕ) : toep n 0 = 1 := by
  ext i j
  rw [toep_apply, Matrix.one_apply]
  rcases lt_trichotomy (j : ℕ) i with h | h | h
  · rw [ite_eq_left h.le, ite_eq_right (by intro e; simp [e] at h)]
    obtain ⟨r, hr⟩ : ∃ r, (i : ℕ) - j = r + 1 := ⟨i - j - 1, by omega⟩
    rw [hr, coef_zero_param]; simp
  · rw [ite_eq_left h.le, ite_eq_left (Fin.ext h.symm), h]; simp [coef]
  · rw [ite_eq_right (by omega), ite_eq_right (by intro e; simp [e] at h)]

/-- Entries of the difference between the oblique and the orthogonal prefix projection. -/
theorem prefix_entry (n k : ℕ) (θ : ℝ) (i j : Fin n) :
    (toep n θ * prefixProj n k * toep n (-θ) - prefixProj n k) i j
      = if (j : ℕ) < k ∧ k ≤ (i : ℕ) then
          ((((i - k : ℕ) + 1 : ℝ) * coef θ (i - k + 1) * coef (1 - θ) (k - 1 - j)
            / (((k - 1 - j : ℕ) : ℝ) + 1 + (i - k : ℕ)) : ℝ) : ℂ) else 0 := by
  rw [Matrix.sub_apply, toep_prefix_toep, prefixProj, Matrix.diagonal_apply]
  by_cases h : (j : ℕ) < k ∧ k ≤ (i : ℕ)
  · obtain ⟨h1, h2⟩ := h
    have hne : i ≠ j := by rintro rfl; omega
    rw [ite_eq_right hne, ite_eq_left ⟨h1, h2⟩, sub_zero,
      show min ((i : ℕ) + 1) k - j = (k - 1 - j) + 1 by omega]
    have hc := coef_partial_conv θ (k - 1 - j) (i - k + 1)
    rw [show (i : ℕ) - k + 1 + (k - 1 - j) = i - j by omega] at hc
    have h0 : ((k - 1 - j : ℕ) : ℝ) + 1 + (i - k : ℕ) ≠ 0 := by positivity
    congr 1
    rw [eq_div_iff h0]
    push_cast [Nat.cast_add] at hc ⊢
    linear_combination hc
  · rw [ite_eq_right h]
    by_cases hj : (j : ℕ) < k
    · have hi : (i : ℕ) < k := by by_contra hh; exact h ⟨hj, by omega⟩
      by_cases hij : (j : ℕ) ≤ i
      · rw [show min ((i : ℕ) + 1) k - j = (i - j) + 1 by omega, coef_conv_range,
          show θ + -θ = 0 by ring]
        by_cases e : i = j
        · subst e; simp [hi, coef]
        · have : (i : ℕ) ≠ j := fun hh => e (Fin.ext hh)
          obtain ⟨r, hr⟩ : ∃ r, (i : ℕ) - j = r + 1 := ⟨i - j - 1, by omega⟩
          rw [hr, coef_zero_param, ite_eq_right e]; simp
      · rw [show min ((i : ℕ) + 1) k - j = 0 by omega, ite_eq_right (by rintro rfl; omega)]; simp
    · rw [show min ((i : ℕ) + 1) k - j = 0 by omega]
      by_cases e : i = j
      · subst e; simp [hj]
      · rw [ite_eq_right e]; simp

/-- The constant of the Schur test, evaluated by the reflection formula. -/
theorem gamma_quotient_eq_tan {θ : ℝ} (h1 : -(1 / 2) < θ) (h2 : θ < 1 / 2) :
    |θ| * Real.Gamma (1 / 2 - θ) * Real.Gamma (1 / 2 + θ)
      / (Real.Gamma (1 + θ) * Real.Gamma (1 - θ)) = |Real.tan (Real.pi * θ)| := by
  rcases eq_or_ne θ 0 with rfl | h0
  · simp
  have r1 := Real.Gamma_mul_Gamma_one_sub θ
  have r2 := Real.Gamma_mul_Gamma_one_sub (1 / 2 + θ)
  rw [show (1 : ℝ) - (1 / 2 + θ) = 1 / 2 - θ by ring,
    show Real.pi * (1 / 2 + θ) = Real.pi * θ + Real.pi / 2 by ring, Real.sin_add_pi_div_two] at r2
  have hpi := Real.pi_pos
  have hcos : 0 < Real.cos (Real.pi * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hsin : Real.sin (Real.pi * θ) ≠ 0 := by
    intro h
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).1 h
    exact h0 (by simpa [hpi.ne'] using this)
  have g1 := Real.Gamma_pos_of_pos (show 0 < 1 + θ by linarith)
  have g2 := Real.Gamma_pos_of_pos (show 0 < 1 - θ by linarith)
  have e : Real.Gamma (1 + θ) = θ * Real.Gamma θ := by rw [add_comm, Real.Gamma_add_one h0]
  have e2 : Real.Gamma (1 + θ) * Real.Gamma (1 - θ)
      = θ * (Real.pi / Real.sin (Real.pi * θ)) := by rw [e, mul_assoc, r1]
  have pos : 0 < θ * (Real.pi / Real.sin (Real.pi * θ)) := by rw [← e2]; positivity
  have h3 : |θ| * Real.Gamma (1 / 2 - θ) * Real.Gamma (1 / 2 + θ)
      = |θ| * (Real.pi / Real.cos (Real.pi * θ)) := by rw [← r2]; ring
  rw [h3, e2, ← abs_of_pos pos, abs_mul θ, mul_div_mul_left _ _ (abs_ne_zero.2 h0),
    abs_div, Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hpi, abs_of_pos hcos]
  have := abs_ne_zero.2 hsin
  field_simp

/-- **Prefix estimate**, with the classical sharp constant. It is equivalent to the exact norm
`1 / cos (π θ)` of the Riesz projection on `L²` of the circle with the weight `|1 - ζ| ^ (-2 θ)`
(Krupnik and Verbitskii, 1977); the proof here is an elementary Schur test. -/
theorem prefix_bound (n k : ℕ) {θ : ℝ} (h1 : -(1 / 2) < θ) (h2 : θ < 1 / 2) :
    ‖toep n θ * prefixProj n k * toep n (-θ) - prefixProj n k‖ ≤ |Real.tan (Real.pi * θ)| := by
  have g : ∀ x : ℝ, 0 < x → 0 < Real.Gamma x := fun x hx => Real.Gamma_pos_of_pos hx
  set c := |Real.tan (Real.pi * θ)| with hcdef
  have hc : 0 ≤ c := abs_nonneg _
  have hcG := gamma_quotient_eq_tan h1 h2
  rw [← hcdef] at hcG
  -- the two weights
  let U : ℕ → ℝ := fun r => Real.Gamma (r + 1 / 2 + θ) / Real.Gamma (r + 1 + θ)
  let V : ℕ → ℝ := fun q => Real.Gamma (q + 1 / 2 - θ) / Real.Gamma (q + 1 - θ)
  have hU : ∀ r, 0 < U r := fun r => by
    have : (0 : ℝ) ≤ r := r.cast_nonneg
    exact div_pos (g _ (by linarith)) (g _ (by linarith))
  have hV : ∀ q, 0 < V q := fun q => by
    have : (0 : ℝ) ≤ q := q.cast_nonneg
    exact div_pos (g _ (by linarith)) (g _ (by linarith))
  -- the kernel
  let K : ℕ → ℕ → ℝ := fun r q =>
    ((r : ℝ) + 1) * coef θ (r + 1) * coef (1 - θ) q / ((q : ℝ) + 1 + r)
  have hKabs : ∀ r q, |K r q| = |θ| * coef (1 + θ) r * coef (1 - θ) q / ((q : ℝ) + 1 + r) := by
    intro r q
    have a := coef_pos (show 0 < 1 + θ by linarith) r
    have b := coef_pos (show 0 < 1 - θ by linarith) q
    have d : (0 : ℝ) < (q : ℝ) + 1 + r := by positivity
    simp only [K]
    rw [coef_shift, abs_div, abs_mul, abs_mul, abs_of_pos a, abs_of_pos b, abs_of_pos d]
  have g1 := g (1 + θ) (by linarith)
  have g2 := g (1 - θ) (by linarith)
  have g3 := g (1 / 2 - θ) (by linarith)
  have g4 := g (1 / 2 + θ) (by linarith)
  -- row sums
  have row : ∀ r N : ℕ, ∑ q ∈ range N, |K r q| * V q ≤ c * U r := by
    intro r N
    have hr : (0 : ℝ) ≤ r := r.cast_nonneg
    have e : ∀ q ∈ range N, |K r q| * V q
        = |θ| * coef (1 + θ) r * (Real.Gamma (1 / 2 - θ) / Real.Gamma (1 - θ))
          * (coef (1 / 2 - θ) q / ((r : ℝ) + 1 + q)) := by
      intro q _
      have hq : (0 : ℝ) ≤ q := q.cast_nonneg
      have f1 := (g (q + 1 - θ) (by linarith)).ne'
      have f2 := (g (q + 1) (by linarith)).ne'
      rw [hKabs, coef_eq_Gamma (show 0 < 1 - θ by linarith),
        coef_eq_Gamma (show 0 < 1 / 2 - θ by linarith)]
      simp only [V]
      rw [show (q : ℝ) + (1 - θ) = q + 1 - θ by ring,
        show (q : ℝ) + (1 / 2 - θ) = q + 1 / 2 - θ by ring,
        show (q : ℝ) + 1 + r = r + 1 + q by ring]
      field_simp
      exact (mul_div_cancel_right₀ _ (g _ (by linarith)).ne').symm
    rw [sum_congr rfl e, ← mul_sum]
    have a := coef_pos (show 0 < 1 + θ by linarith) r
    have b := sum_coef_div_le (show 0 < 1 / 2 - θ by linarith) (by linarith) N r
    rw [show (1 : ℝ) - (1 / 2 - θ) = 1 / 2 + θ by ring,
      show (r : ℝ) + 2 - (1 / 2 - θ) = r + 1 + θ + 1 / 2 by ring] at b
    have lc := Gamma_sq_le (show 1 / 2 < (r : ℝ) + 1 + θ by linarith)
    rw [show (r : ℝ) + 1 + θ - 1 / 2 = r + 1 / 2 + θ by ring] at lc
    have f1 := g (r + 1 + θ) (by linarith)
    have f2 := g (r + 1 + θ + 1 / 2) (by linarith)
    have f3 := g (r + 1) (by linarith)
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
    rw [coef_eq_Gamma (show 0 < 1 + θ by linarith), ← hcG,
      show (r : ℝ) + (1 + θ) = r + 1 + θ by ring]
    have e2 : |θ| * (Real.Gamma (r + 1 + θ) / (Real.Gamma (1 + θ) * Real.Gamma (r + 1)))
          * (Real.Gamma (1 / 2 - θ) / Real.Gamma (1 - θ))
          * (Real.Gamma (r + 1) * Real.Gamma (1 / 2 + θ) / Real.Gamma (r + 1 + θ + 1 / 2))
        = |θ| * Real.Gamma (1 / 2 - θ) * Real.Gamma (1 / 2 + θ)
            / (Real.Gamma (1 + θ) * Real.Gamma (1 - θ))
          * (Real.Gamma (r + 1 + θ) / Real.Gamma (r + 1 + θ + 1 / 2)) := by
      field_simp
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [U]
    rw [div_le_div_iff₀ f2 f1]
    exact lc
  -- column sums
  have col : ∀ q N : ℕ, ∑ r ∈ range N, |K r q| * U r ≤ c * V q := by
    intro q N
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    have e : ∀ r ∈ range N, |K r q| * U r
        = |θ| * coef (1 - θ) q * (Real.Gamma (1 / 2 + θ) / Real.Gamma (1 + θ))
          * (coef (1 / 2 + θ) r / ((q : ℝ) + 1 + r)) := by
      intro r _
      have hr : (0 : ℝ) ≤ r := r.cast_nonneg
      have f1 := (g (r + 1 + θ) (by linarith)).ne'
      have f2 := (g (r + 1) (by linarith)).ne'
      rw [hKabs, coef_eq_Gamma (show 0 < 1 + θ by linarith),
        coef_eq_Gamma (show 0 < 1 / 2 + θ by linarith)]
      simp only [U]
      rw [show (r : ℝ) + (1 + θ) = r + 1 + θ by ring,
        show (r : ℝ) + (1 / 2 + θ) = r + 1 / 2 + θ by ring]
      field_simp
      exact (mul_div_cancel_right₀ _ (g _ (by linarith)).ne').symm
    rw [sum_congr rfl e, ← mul_sum]
    have a := coef_pos (show 0 < 1 - θ by linarith) q
    have b := sum_coef_div_le (show 0 < 1 / 2 + θ by linarith) (by linarith) N q
    rw [show (1 : ℝ) - (1 / 2 + θ) = 1 / 2 - θ by ring,
      show (q : ℝ) + 2 - (1 / 2 + θ) = q + 1 - θ + 1 / 2 by ring] at b
    have lc := Gamma_sq_le (show 1 / 2 < (q : ℝ) + 1 - θ by linarith)
    rw [show (q : ℝ) + 1 - θ - 1 / 2 = q + 1 / 2 - θ by ring] at lc
    have f1 := g (q + 1 - θ) (by linarith)
    have f2 := g (q + 1 - θ + 1 / 2) (by linarith)
    have f3 := g (q + 1) (by linarith)
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
    rw [coef_eq_Gamma (show 0 < 1 - θ by linarith), ← hcG,
      show (q : ℝ) + (1 - θ) = q + 1 - θ by ring]
    have e2 : |θ| * (Real.Gamma (q + 1 - θ) / (Real.Gamma (1 - θ) * Real.Gamma (q + 1)))
          * (Real.Gamma (1 / 2 + θ) / Real.Gamma (1 + θ))
          * (Real.Gamma (q + 1) * Real.Gamma (1 / 2 - θ) / Real.Gamma (q + 1 - θ + 1 / 2))
        = |θ| * Real.Gamma (1 / 2 - θ) * Real.Gamma (1 / 2 + θ)
            / (Real.Gamma (1 + θ) * Real.Gamma (1 - θ))
          * (Real.Gamma (q + 1 - θ) / Real.Gamma (q + 1 - θ + 1 / 2)) := by
      field_simp
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [V]
    rw [div_le_div_iff₀ f2 f1]
    exact lc
  -- entries
  have ent : ∀ i j : Fin n,
      ‖(toep n θ * prefixProj n k * toep n (-θ) - prefixProj n k) i j‖
        = if (j : ℕ) < k ∧ k ≤ (i : ℕ) then |K (i - k) (k - 1 - j)| else 0 := by
    intro i j
    rw [prefix_entry]
    split_ifs with h
    · rw [Complex.norm_real, Real.norm_eq_abs]
    · simp
  refine schur_test _ hc (fun i => if k ≤ (i : ℕ) then U (i - k) else 1)
    (fun j => if (j : ℕ) < k then V (k - 1 - j) else 1) (fun i => ?_) (fun j => ?_)
    (fun i => ?_) (fun j => ?_)
  · split_ifs
    · exact (hU _).le
    · exact zero_le_one
  · split_ifs
    · exact hV _
    · exact one_pos
  · simp only [ent]
    by_cases hi : k ≤ (i : ℕ)
    · have hin := i.isLt
      rw [ite_eq_left hi, Fin.sum_univ_eq_sum_range (fun j =>
        (if j < k ∧ k ≤ (i : ℕ) then |K (i - k) (k - 1 - j)| else 0)
          * (if j < k then V (k - 1 - j) else 1)) n]
      rw [← sum_subset (show range k ⊆ range n from range_subset_range.2 (by omega))]
      · refine le_trans (le_of_eq ?_) (row (i - k) k)
        rw [← sum_range_reflect (fun q => |K (i - k) q| * V q) k]
        refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range.1 hj
        rw [ite_eq_left ⟨hj', hi⟩, ite_eq_left hj']
      · intro j _ hj
        rw [ite_eq_right (fun h => hj (mem_range.2 h.1)), zero_mul]
    · rw [ite_eq_right hi, mul_one]
      refine le_trans (le_of_eq (sum_eq_zero fun j _ => ?_)) hc
      rw [ite_eq_right (fun h => hi h.2), zero_mul]
  · simp only [ent]
    by_cases hj : (j : ℕ) < k
    · rw [ite_eq_left hj, Fin.sum_univ_eq_sum_range (fun i =>
        (if (j : ℕ) < k ∧ k ≤ i then |K (i - k) (k - 1 - j)| else 0)
          * (if k ≤ i then U (i - k) else 1)) n]
      have hsub : Ico k n ⊆ range n := fun i hi => mem_range.2 (mem_Ico.1 hi).2
      rw [← sum_subset hsub]
      · rw [sum_Ico_eq_sum_range]
        refine le_trans (le_of_eq ?_) (col (k - 1 - j) (n - k))
        refine sum_congr rfl fun r _ => ?_
        rw [ite_eq_left ⟨hj, by omega⟩, ite_eq_left (by omega), show k + r - k = r by omega]
      · intro i hi hi'
        have : ¬ k ≤ i := fun h => hi' (mem_Ico.2 ⟨h, mem_range.1 hi⟩)
        rw [ite_eq_right (fun h => this h.2), zero_mul]
    · rw [ite_eq_right hj, mul_one]
      refine le_trans (le_of_eq (sum_eq_zero fun i _ => ?_)) hc
      rw [ite_eq_right (fun h => hj h.1), zero_mul]

end HilbertInverseGenerator
