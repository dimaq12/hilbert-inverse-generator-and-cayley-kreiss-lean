import HilbertInverseGenerator.DoublyLogarithmicGrowth

/-!
# Failure of strong Kreiss boundedness for all Cayley transforms of one generator
-/

namespace HilbertInverseGenerator

open Finset Matrix Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal

section Kreiss

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Power boundedness. -/
def IsPowerBounded (T : X →L[ℂ] X) : Prop := ∃ K : ℝ, ∀ n : ℕ, ‖T ^ n‖ ≤ K

/-- Strong Kreiss boundedness: `‖(z - T)^{-m}‖ ≤ K (|z| - 1)^{-m}` for `|z| > 1` and all `m`. -/
def IsStronglyKreissBounded (T : X →L[ℂ] X) : Prop :=
  ∃ K : ℝ, ∀ z : ℂ, 1 < ‖z‖ → IsUnit (z • (1 : X →L[ℂ] X) - T) ∧
    ∀ m : ℕ, ‖Ring.inverse (z • (1 : X →L[ℂ] X) - T) ^ m‖ ≤ K / (‖z‖ - 1) ^ m

/-- Kreiss boundedness: `‖(z - T)^{-1}‖ ≤ K (|z| - 1)^{-1}` for `|z| > 1`. -/
def IsKreissBounded (T : X →L[ℂ] X) : Prop :=
  ∃ K : ℝ, ∀ z : ℂ, 1 < ‖z‖ → IsUnit (z • (1 : X →L[ℂ] X) - T) ∧
    ‖Ring.inverse (z • (1 : X →L[ℂ] X) - T)‖ ≤ K / (‖z‖ - 1)

theorem IsStronglyKreissBounded.isKreissBounded {T : X →L[ℂ] X} (h : IsStronglyKreissBounded T) :
    IsKreissBounded T := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun z hz => ⟨(hK z hz).1, by simpa using (hK z hz).2 1⟩⟩

theorem IsPowerBounded.isStronglyKreissBounded [CompleteSpace X] {T : X →L[ℂ] X}
    (h : IsPowerBounded T) : IsStronglyKreissBounded T := by
  obtain ⟨K, hK⟩ := h
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨K, fun z hz => ?_⟩
  have hz1 : 0 < ‖z‖ - 1 := by linarith
  have hunit : IsUnit (z • (1 : X →L[ℂ] X) - T) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    by_contra hn
    have hmem : z ∈ spectrum ℂ T := hn
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hz).eventually_gt_atTop
      (K * ‖(1 : X →L[ℂ] X)‖)).exists
    have a := spectrum.norm_le_norm_mul_of_mem (spectrum.pow_mem_pow T n hmem)
    rw [norm_pow] at a
    have b := mul_le_mul_of_nonneg_right (hK n) (norm_nonneg (1 : X →L[ℂ] X))
    linarith
  refine ⟨hunit, fun m => ?_⟩
  set R := Ring.inverse (z • (1 : X →L[ℂ] X) - T) with hR
  -- the equivalent norm for which `T` is a contraction
  let p : X → ℝ := fun x => ⨆ k : ℕ, ‖(T ^ k) x‖
  have bdd : ∀ x, BddAbove (Set.range fun k : ℕ => ‖(T ^ k) x‖) := fun x =>
    ⟨K * ‖x‖, by rintro _ ⟨k, rfl⟩; exact (T ^ k).le_of_opNorm_le (hK k) x⟩
  have le_p : ∀ x (k : ℕ), ‖(T ^ k) x‖ ≤ p x := fun x k => le_ciSup (bdd x) k
  have p_le : ∀ x, p x ≤ K * ‖x‖ := fun x =>
    ciSup_le fun k => (T ^ k).le_of_opNorm_le (hK k) x
  have step : ∀ x, p (R x) ≤ p x / (‖z‖ - 1) := by
    intro x
    have hx : z • R x - T (R x) = x := by
      have := congrArg (fun F : X →L[ℂ] X => F x) (Ring.mul_inverse_cancel _ hunit)
      simpa using this
    have hk : ∀ k : ℕ, ‖z‖ * ‖(T ^ k) (R x)‖ ≤ p x + p (R x) := by
      intro k
      have e : z • (T ^ k) (R x) = (T ^ k) x + (T ^ (k + 1)) (R x) := by
        conv_rhs => rw [← hx]
        rw [map_sub, map_smul, pow_succ, ContinuousLinearMap.mul_apply]
        simp only [hx]
        abel
      rw [← norm_smul, e]
      exact (norm_add_le _ _).trans (add_le_add (le_p x k) (le_p (R x) (k + 1)))
    have hz0 : 0 < ‖z‖ := by linarith
    have hs : p (R x) ≤ (p x + p (R x)) / ‖z‖ :=
      ciSup_le fun k => by rw [le_div_iff₀ hz0, mul_comm]; exact hk k
    rw [le_div_iff₀ hz0] at hs
    rw [le_div_iff₀ hz1]
    linarith
  have iter : ∀ m : ℕ, ∀ x, p ((R ^ m) x) ≤ p x / (‖z‖ - 1) ^ m := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      refine (step _).trans ?_
      rw [pow_succ, ← div_div]
      exact div_le_div_of_nonneg_right (ih x) hz1.le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have a : ‖(R ^ m) x‖ ≤ p ((R ^ m) x) := by simpa using le_p ((R ^ m) x) 0
  calc _ ≤ p x / (‖z‖ - 1) ^ m := a.trans (iter m x)
    _ ≤ K * ‖x‖ / (‖z‖ - 1) ^ m := by gcongr; exact p_le x
    _ = _ := by ring

/-- `C` is the Cayley transform `(I + (h/2) A)(I - (h/2) A)⁻¹` of the operator `A` with graph
`G`. -/
def IsCayleyTransform (h : ℝ) (G : Set (X × X)) (C : X →L[ℂ] X) : Prop :=
  (∀ p ∈ G, C (p.1 - ((h / 2 : ℝ) : ℂ) • p.2) = p.1 + ((h / 2 : ℝ) : ℂ) • p.2) ∧
    ∀ w, ∃ p ∈ G, p.1 - ((h / 2 : ℝ) : ℂ) • p.2 = w

theorem IsCayleyTransform.unique {h : ℝ} {G : Set (X × X)} {C D : X →L[ℂ] X}
    (hC : IsCayleyTransform h G C) (hD : IsCayleyTransform h G D) : C = D := by
  ext1 w
  obtain ⟨p, hp, rfl⟩ := hC.2 w
  rw [hC.1 p hp, hD.1 p hp]

end Kreiss

/-! ### The Cayley transforms of the block sum -/

/-- The eigenvalues of the Cayley transform, `κ = h q / 2`. -/
noncomputable def cayEv (κ : ℝ) (k : ℕ) : ℂ := (mu k + κ) / (mu k - κ)

theorem mu_sub_ne_zero {κ : ℝ} (hκ : 0 < κ) (k : ℕ) : mu k - κ ≠ 0 := fun h => by
  have := congrArg Complex.re h
  rw [Complex.sub_re, mu_re, Complex.ofReal_re, Complex.zero_re] at this
  linarith

theorem norm_cayEv_le {κ : ℝ} (hκ : 0 < κ) (k : ℕ) : ‖cayEv κ k‖ ≤ 1 := by
  rw [cayEv, norm_div, div_le_one (norm_pos_iff.2 (mu_sub_ne_zero hκ k))]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, mu_re,
    Complex.ofReal_re, Complex.ofReal_im]
  nlinarith

theorem norm_cayEv_sub_le {κ : ℝ} (hκ : 0 < κ) (k : ℕ) :
    ‖cayEv κ k - cayEv κ (k + 1)‖
      ≤ 4 * κ * (1 / (1 + κ + y (k + 1))) - 4 * κ * (1 / (1 + κ + y (k + 1 + 1))) := by
  have a := mu_sub_ne_zero hκ k
  have b := mu_sub_ne_zero hκ (k + 1)
  have e : cayEv κ k - cayEv κ (k + 1)
      = -((2 * κ : ℝ) : ℂ) * (mu k - mu (k + 1)) / ((mu k - κ) * (mu (k + 1) - κ)) := by
    simp only [cayEv]
    rw [div_sub_div _ _ a b]
    congr 1
    push_cast; ring
  have sq : ∀ j, (1 + κ + y (j + 1)) ^ 2 ≤ 2 * ‖mu j - κ‖ ^ 2 := by
    intro j
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, mu_re,
      mu_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [sq_nonneg (1 + κ - y (j + 1))]
  set u := 1 + κ + (y (k + 1) : ℝ) with hu
  set v := 1 + κ + (y (k + 1 + 1) : ℝ) with hv
  have hup : 0 < u := by have := y_pos (k + 1); positivity
  have hvp : 0 < v := by have := y_pos (k + 1 + 1); positivity
  have prod : u * v ≤ 2 * (‖mu k - κ‖ * ‖mu (k + 1) - κ‖) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (u * v) ^ 2 = u ^ 2 * v ^ 2 := by ring
      _ ≤ (2 * ‖mu k - κ‖ ^ 2) * (2 * ‖mu (k + 1) - κ‖ ^ 2) :=
          mul_le_mul (sq k) (sq (k + 1)) (by positivity) (by positivity)
      _ = _ := by ring
  have hd := y_le_succ (k + 1)
  have hn : ‖(((2 * κ : ℝ)) : ℂ)‖ = 2 * κ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [e, norm_div, norm_mul, norm_neg, hn, norm_mu_sub, norm_mul]
  calc _ ≤ 2 * κ * ((y (k + 2) : ℝ) - y (k + 1)) / (u * v / 2) :=
        div_le_div_of_nonneg_left (mul_nonneg (by positivity) (by linarith)) (by positivity)
          (by linarith)
    _ = _ := by
        have : (y (k + 2) : ℝ) - y (k + 1) = v - u := by rw [hu, hv]; ring
        rw [this]
        field_simp
        ring

theorem norm_fiberOp_cayEv_le {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (n : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ‖fiberOp n α (cayEv κ)‖ ≤ 1 + 8 * (α / (1 - α)) := by
  have hb := norm_blockCalc_le n h0 h1 (cayEv κ) zero_le_one (fun k _ => norm_cayEv_le hκ k)
  have hv : variation (cayEv κ) (2 * n - 1) ≤ 4 := by
    calc _ ≤ ∑ k ∈ range (2 * n - 1), (4 * κ * (1 / (1 + κ + y (k + 1)))
          - 4 * κ * (1 / (1 + κ + y (k + 1 + 1)))) :=
          sum_le_sum fun k _ => norm_cayEv_sub_le hκ k
      _ = 4 * κ * (1 / (1 + κ + y (0 + 1))) - 4 * κ * (1 / (1 + κ + y (2 * n - 1 + 1))) :=
          Finset.sum_range_sub' (fun k => 4 * κ * (1 / (1 + κ + (y (k + 1) : ℝ)))) _
      _ ≤ 4 * κ * (1 / (1 + κ + y (0 + 1))) := by
          have := y_pos (2 * n - 1 + 1)
          have : 0 ≤ 4 * κ * (1 / (1 + κ + (y (2 * n - 1 + 1) : ℝ))) := by positivity
          linarith
      _ ≤ 4 := by
          have := y_pos (0 + 1)
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith
  have hρ : 0 < α / (1 - α) := div_pos h0 (by linarith)
  rw [norm_fiberOp]
  refine hb.trans ?_
  nlinarith

theorem half_scale_pos {h : ℝ} (hh : 0 < h) (i : ℕ × ℚ) : 0 < h / 2 * scale i :=
  mul_pos (by linarith) (scale_pos i)

/-- The Cayley transform with step size `h` of the generator of `growthSemi`. -/
noncomputable def growthCayley (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (h : ℝ) (hh : 0 < h) :
    GrowthSpace →L[ℂ] GrowthSpace :=
  blockOp (fun i => fiberOp (i.1 + 1) α (cayEv (h / 2 * scale i))) (bound_pos h0 h1).le
    (fun i => norm_fiberOp_cayEv_le h0 h1 (i.1 + 1) (half_scale_pos hh i))

theorem fiberOp_add_const (n : ℕ) (α : ℝ) (ξ : ℕ → ℂ) (c : ℂ) :
    fiberOp n α ξ + c • (1 : Fiber n →L[ℂ] Fiber n) = fiberOp n α (fun k => ξ k + c) := by
  rw [← fiberOp_one n α]
  simp only [fiberOp_eq_sum, Finset.smul_sum, smul_smul, mul_one, add_smul, sum_add_distrib]

theorem cayEv_relation {h : ℝ} (hh : 0 < h) (i : ℕ × ℚ) (k : ℕ) :
    cayEv (h / 2 * scale i) k * (invEv i k + -((h / 2 : ℝ) : ℂ)) = invEv i k + ((h / 2 : ℝ) : ℂ) ∧
    (invEv i k + -((h / 2 : ℝ) : ℂ)) * (cayEv (h / 2 * scale i) k + -1) = (h : ℂ) := by
  have hs : (scale i : ℂ) ≠ 0 := by exact_mod_cast (scale_pos i).ne'
  have hne := mu_sub_ne_zero (half_scale_pos hh i) k
  have e1 : invEv i k + -((h / 2 : ℝ) : ℂ)
      = (mu k - ((h / 2 * scale i : ℝ) : ℂ)) / (scale i : ℂ) := by
    rw [invEv]; push_cast; field_simp; ring
  have e2 : invEv i k + ((h / 2 : ℝ) : ℂ)
      = (mu k + ((h / 2 * scale i : ℝ) : ℂ)) / (scale i : ℂ) := by
    rw [invEv]; push_cast; field_simp
  have e3 : cayEv (h / 2 * scale i) k + -1
      = ((h * scale i : ℝ) : ℂ) / (mu k - ((h / 2 * scale i : ℝ) : ℂ)) := by
    rw [cayEv, eq_div_iff hne, add_mul, div_mul_cancel₀ _ hne]; push_cast; ring
  constructor
  · rw [e1, e2, cayEv, div_mul_div_comm, mul_comm (mu k + _), mul_div_mul_left _ _ hne]
  · rw [e1, e3, div_mul_div_comm, mul_comm (scale i : ℂ), mul_div_mul_left _ _ hne]
    push_cast
    field_simp

theorem growthCayley_isCayleyTransform {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {h : ℝ} (hh : 0 < h) :
    IsCayleyTransform h (generatorGraph (growthSemi α h0 h1)) (growthCayley α h0 h1 h hh) := by
  rw [generatorGraph_growthSemi]
  set c : ℂ := ((h / 2 : ℝ) : ℂ) with hc
  set B := growthInv α h0 h1 with hB
  set C := growthCayley α h0 h1 h hh with hC
  have r1 : C * (B + (-c) • 1) = B + c • 1 := ext_blocks fun i a => by
    have f : fiberOp (i.1 + 1) α (cayEv (h / 2 * scale i))
        * (fiberOp (i.1 + 1) α (invEv i) + (-c) • 1) = fiberOp (i.1 + 1) α (invEv i) + c • 1 := by
      rw [fiberOp_add_const, fiberOp_add_const, fiberOp_mul]
      exact fiberOp_congr _ _ fun k _ => (cayEv_relation hh i k).1
    have g := congrArg (fun T : Fiber (i.1 + 1) →L[ℂ] Fiber (i.1 + 1) =>
      incl (fun i : ℕ × ℚ => Fiber (i.1 + 1)) i (T a)) f
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, map_add, map_smul] at g ⊢
    rw [hB, hC, growthInv, growthCayley, blockOp_incl, blockOp_incl, blockOp_incl]
    exact g
  have r2 : (B + (-c) • 1) * (C + (-1 : ℂ) • 1) = (h : ℂ) • 1 := ext_blocks fun i a => by
    have f : (fiberOp (i.1 + 1) α (invEv i) + (-c) • 1)
        * (fiberOp (i.1 + 1) α (cayEv (h / 2 * scale i)) + (-1 : ℂ) • 1) = (h : ℂ) • 1 := by
      have z : (h : ℂ) • (1 : Fiber (i.1 + 1) →L[ℂ] Fiber (i.1 + 1))
          = fiberOp (i.1 + 1) α (fun _ => (h : ℂ)) := by
        rw [← fiberOp_one (i.1 + 1) α]
        simp only [fiberOp_eq_sum, Finset.smul_sum, smul_smul, mul_one]
      rw [fiberOp_add_const, fiberOp_add_const, fiberOp_mul, z]
      exact fiberOp_congr _ _ fun k _ => (cayEv_relation hh i k).2
    have g := congrArg (fun T : Fiber (i.1 + 1) →L[ℂ] Fiber (i.1 + 1) =>
      incl (fun i : ℕ × ℚ => Fiber (i.1 + 1)) i (T a)) f
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, map_add, map_smul] at g ⊢
    rw [hB, hC, growthInv, growthCayley, blockOp_incl, blockOp_incl, blockOp_incl]
    exact g
  constructor
  · rintro ⟨x, z⟩ hp
    have hp' : B z = x := hp
    have g := congrArg (fun T : GrowthSpace →L[ℂ] GrowthSpace => T z) r1
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply] at g
    rw [hp', neg_smul, ← sub_eq_add_neg] at g
    exact g
  · intro w
    have hne : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    set z := (h : ℂ)⁻¹ • (C + (-1 : ℂ) • 1) w with hz
    refine ⟨(B z, z), rfl, ?_⟩
    have g := congrArg (fun T : GrowthSpace →L[ℂ] GrowthSpace => (h : ℂ)⁻¹ • T w) r2
    simp only [ContinuousLinearMap.mul_apply] at g
    rw [← map_smul, ← hz] at g
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, neg_smul, ← sub_eq_add_neg, smul_smul,
      inv_mul_cancel₀ hne, one_smul] at g
    exact g

theorem three_add_cayEv_ne_zero {κ : ℝ} (hκ : 0 < κ) (k : ℕ) : (-3 : ℂ) - cayEv κ k ≠ 0 := by
  intro h
  have a := norm_cayEv_le hκ k
  rw [← sub_eq_zero.1 h] at a
  norm_num at a

/-- Powers of the resolvent of the Cayley transform at `-3` on a block. -/
theorem resolvent_pow_incl {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {h : ℝ} (hh : 0 < h)
    (hu : IsUnit ((-3 : ℂ) • (1 : GrowthSpace →L[ℂ] GrowthSpace) - growthCayley α h0 h1 h hh))
    (i : ℕ × ℚ) (N : ℕ) (a : Fiber (i.1 + 1)) :
    (Ring.inverse ((-3 : ℂ) • (1 : GrowthSpace →L[ℂ] GrowthSpace) - growthCayley α h0 h1 h hh) ^ N)
        (incl _ i a)
      = incl (fun i : ℕ × ℚ => Fiber (i.1 + 1)) i
        (fiberOp (i.1 + 1) α (fun k => ((-3 - cayEv (h / 2 * scale i) k)⁻¹) ^ N) a) := by
  set D := (-3 : ℂ) • (1 : GrowthSpace →L[ℂ] GrowthSpace) - growthCayley α h0 h1 h hh with hD
  set c := cayEv (h / 2 * scale i) with hc
  have one : ∀ a : Fiber (i.1 + 1), Ring.inverse D (incl _ i a)
      = incl (fun i : ℕ × ℚ => Fiber (i.1 + 1)) i
        (fiberOp (i.1 + 1) α (fun k => (-3 - c k)⁻¹) a) := by
    intro a
    have f : (-3 : ℂ) • fiberOp (i.1 + 1) α (fun k => (-3 - c k)⁻¹)
        - fiberOp (i.1 + 1) α c * fiberOp (i.1 + 1) α (fun k => (-3 - c k)⁻¹) = 1 := by
      rw [fiberOp_mul, ← fiberOp_one (i.1 + 1) α]
      simp only [fiberOp_eq_sum, Finset.smul_sum, smul_smul, ← sum_sub_distrib, ← sub_smul]
      refine sum_congr rfl fun k _ => ?_
      rw [← sub_mul, mul_inv_cancel₀ (three_add_cayEv_ne_zero (half_scale_pos hh i) k)]
    have e : D (incl _ i (fiberOp (i.1 + 1) α (fun k => (-3 - c k)⁻¹) a))
        = incl (fun i : ℕ × ℚ => Fiber (i.1 + 1)) i a := by
      have g := congrArg (fun T : Fiber (i.1 + 1) →L[ℂ] Fiber (i.1 + 1) =>
        incl (fun i : ℕ × ℚ => Fiber (i.1 + 1)) i (T a)) f
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, map_sub, map_smul] at g
      rw [hD, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, growthCayley, blockOp_incl]
      exact g
    have g := congrArg (fun T : GrowthSpace →L[ℂ] GrowthSpace =>
      T (incl _ i (fiberOp (i.1 + 1) α (fun k => (-3 - c k)⁻¹) a))) (Ring.inverse_mul_cancel D hu)
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, e] at g
    exact g
  induction N generalizing a with
  | zero => simp [fiberOp_one]
  | succ N ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply, one, ih, ← ContinuousLinearMap.mul_apply,
      fiberOp_mul]
    simp only [pow_succ]

/-- The scalar limit behind the failure of strong Kreiss boundedness. -/
theorem tendsto_resolvent_symbol {h : ℝ} (hh : 0 < h) (n k : ℕ) :
    Tendsto (fun N : ℕ => ((-2 : ℂ) * (-3 - cayEv
        (h / 2 * scale (n, ((⌈2 / (Real.pi * h) * (N : ℝ)⌉₊ : ℕ) : ℚ))) k)⁻¹) ^ N)
      atTop (𝓝 (Complex.exp (Real.pi * mu k))) := by
  have hpi := Real.pi_pos
  set a : ℝ := 2 / (Real.pi * h) with ha
  have hap : 0 < a := by positivity
  set Q : ℕ → ℝ := fun N => scale (n, ((⌈a * (N : ℝ)⌉₊ : ℕ) : ℚ)) with hQ
  have hQpos : ∀ N, 0 < Q N := fun N => scale_pos _
  have ceil_top : Tendsto (fun N : ℕ => ((⌈a * (N : ℝ)⌉₊ : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hap))
  have Qeq : ∀ᶠ N : ℕ in atTop, ((⌈a * (N : ℝ)⌉₊ : ℕ) : ℝ) = Q N := by
    filter_upwards [ceil_top.eventually_ge_atTop (y (2 * (n + 1) + 1) : ℝ)] with N hN
    simp only [hQ, scale]
    rw [Rat.cast_natCast, max_eq_right hN]
  have Qtop : Tendsto Q atTop atTop := ceil_top.congr' Qeq
  have ratio : Tendsto (fun N : ℕ => (N : ℝ) / Q N) atTop (𝓝 a⁻¹) := by
    have b := ((tendsto_nat_ceil_mul_div_atTop hap.le).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).inv₀ hap.ne'
    refine b.congr' ?_
    filter_upwards [Qeq] with N hN
    simp only [Function.comp_apply]
    rw [hN, inv_div]
  have ratioC : Tendsto (fun N : ℕ => (((N : ℝ) / Q N : ℝ) : ℂ)) atTop (𝓝 ((a⁻¹ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ratio
  have invC : Tendsto (fun N : ℕ => (((Q N)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_inv_atTop_zero.comp Qtop)
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  let g : ℕ → ℂ := fun N => 2 * mu k / ((h : ℂ) * Q N - 4 * mu k)
  have den : ∀ N, (h : ℂ) * Q N - 4 * mu k ≠ 0 := by
    intro N hz
    have := congrArg Complex.re hz
    have hr : ((h : ℂ) * Q N - 4 * mu k).re = h * Q N + 4 := by
      rw [Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re,
        show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, mu_re]
      ring
    rw [hr, Complex.zero_re] at this
    have := mul_pos hh (hQpos N)
    linarith
  have lim : Tendsto (fun N : ℕ => (N : ℂ) * g N) atTop (𝓝 (Real.pi * mu k)) := by
    have l1 := ratioC.mul_const (2 * mu k)
    have l2 : Tendsto (fun N : ℕ => (h : ℂ) - 4 * mu k * (((Q N)⁻¹ : ℝ) : ℂ)) atTop
        (𝓝 (h : ℂ)) := by
      simpa using (tendsto_const_nhds (x := (h : ℂ))).sub (invC.const_mul (4 * mu k))
    have l3 := l1.div l2 hhC
    have e : ((a⁻¹ : ℝ) : ℂ) * (2 * mu k) / h = Real.pi * mu k := by
      rw [ha]; push_cast; field_simp
    rw [e] at l3
    refine l3.congr fun N => ?_
    have q0 : (Q N : ℂ) ≠ 0 := by exact_mod_cast (hQpos N).ne'
    have d := den N
    have d2 : (h : ℂ) - 4 * mu k * (((Q N)⁻¹ : ℝ) : ℂ) = ((h : ℂ) * Q N - 4 * mu k) / Q N := by
      push_cast; field_simp
    simp only [g, Pi.div_apply]
    rw [d2]
    push_cast
    field_simp
  refine (Complex.tendsto_one_add_pow_exp_of_tendsto lim).congr fun N => ?_
  congr 1
  have hκ : 0 < h / 2 * Q N := mul_pos (by linarith) (hQpos N)
  have hne := mu_sub_ne_zero hκ k
  have h3 := three_add_cayEv_ne_zero hκ k
  have d := den N
  change 1 + g N = -2 * (-3 - cayEv (h / 2 * Q N) k)⁻¹
  have e : (-3 : ℂ) - cayEv (h / 2 * Q N) k
      = ((h : ℂ) * Q N - 4 * mu k) / (mu k - ((h / 2 * Q N : ℝ) : ℂ)) := by
    rw [cayEv, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]; push_cast; ring
  rw [e, inv_div]
  simp only [g]
  rw [mul_div_assoc', eq_div_iff d, add_mul, div_mul_cancel₀ _ d]
  push_cast
  ring

/-- No Cayley transform of the block sum is strongly Kreiss bounded. -/
theorem growthCayley_not_stronglyKreiss {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {h : ℝ} (hh : 0 < h) :
    ¬ IsStronglyKreissBounded (growthCayley α h0 h1 h hh) := by
  rintro ⟨K, hK⟩
  obtain ⟨hu, hp⟩ := hK (-3) (by norm_num)
  obtain ⟨m, hm⟩ := exists_large_fiber h0 h1 K
  refine absurd ?_ (not_le.2 hm)
  have lim := (tendsto_fiberOp (l := atTop) (m + 1) α
    fun k => tendsto_resolvent_symbol hh m k).norm
  refine le_of_tendsto lim (Eventually.of_forall fun N => ?_)
  set i : ℕ × ℚ := (m, ((⌈2 / (Real.pi * h) * (N : ℝ)⌉₊ : ℕ) : ℚ)) with hi
  have hb := norm_block_le (E := fun i : ℕ × ℚ => Fiber (i.1 + 1)) (i := i)
    (T := fiberOp (i.1 + 1) α (fun k => ((-3 - cayEv (h / 2 * scale i) k)⁻¹) ^ N))
    (fun a => resolvent_pow_incl h0 h1 hh hu i N a)
  have b := hb.trans (hp N)
  have e : fiberOp (m + 1) α (fun k => ((-2 : ℂ) * (-3 - cayEv (h / 2 * scale i) k)⁻¹) ^ N)
      = ((-2 : ℂ) ^ N) • fiberOp (m + 1) α (fun k => ((-3 - cayEv (h / 2 * scale i) k)⁻¹) ^ N) := by
    simp only [fiberOp_eq_sum, Finset.smul_sum, smul_smul, mul_pow]
  have n3 : ‖(-3 : ℂ)‖ - 1 = 2 := by norm_num
  rw [n3] at b
  have n2 : ‖(-2 : ℂ) ^ N‖ = 2 ^ N := by rw [norm_pow]; norm_num
  rw [e, norm_smul, n2]
  calc _ ≤ (2 : ℝ) ^ N * (K / 2 ^ N) := mul_le_mul_of_nonneg_left b (by positivity)
    _ = K := by field_simp

/-- **One exponentially stable semigroup on a Hilbert space all of whose Cayley transforms fail
to be strongly Kreiss bounded, and hence to be power bounded.** -/
theorem cayley_strong_kreiss_failure (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    IsC0Semigroup (growthSemi α h0 h1) ∧
    (∀ t : ℝ, 0 ≤ t → ‖growthSemi α h0 h1 t‖ ≤ (1 + 8 * (α / (1 - α))) * Real.exp (-t)) ∧
    ∀ h : ℝ, 0 < h → ∃ C : GrowthSpace →L[ℂ] GrowthSpace,
      IsCayleyTransform h (generatorGraph (growthSemi α h0 h1)) C ∧
      ¬ IsStronglyKreissBounded C ∧ ¬ IsPowerBounded C :=
  ⟨growthSemi_isC0Semigroup h0 h1, fun _ ht => norm_growthSemi_le h0 h1 ht, fun h hh =>
    ⟨growthCayley α h0 h1 h hh, growthCayley_isCayleyTransform h0 h1 hh,
      growthCayley_not_stronglyKreiss h0 h1 hh,
      fun hp => growthCayley_not_stronglyKreiss h0 h1 hh hp.isStronglyKreissBounded⟩⟩

/-- The same statement with the semigroup bound `(1 + ε) e^{-t}`. -/
theorem cayley_strong_kreiss_failure_eps (ε : ℝ) (hε : 0 < ε) :
    ∃ S : ℝ → GrowthSpace →L[ℂ] GrowthSpace, IsC0Semigroup S ∧
      (∀ t : ℝ, 0 ≤ t → ‖S t‖ ≤ (1 + ε) * Real.exp (-t)) ∧
      ∀ h : ℝ, 0 < h → ∃ C : GrowthSpace →L[ℂ] GrowthSpace,
        IsCayleyTransform h (generatorGraph S) C ∧
        ¬ IsStronglyKreissBounded C ∧ ¬ IsPowerBounded C := by
  obtain ⟨h0, h1, he⟩ := exponent_spec hε
  have h := cayley_strong_kreiss_failure (ε / (ε + 8)) h0 h1
  rw [he] at h
  exact ⟨_, h⟩

end HilbertInverseGenerator
