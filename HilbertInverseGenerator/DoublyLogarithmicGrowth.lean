import HilbertInverseGenerator.StronglyStableInverseFailure

/-!
# An exponentially stable semigroup with doubly logarithmic growth of the inverse semigroup

The blocks are `q • A_{n+1}`, where `q = max (y (2n+3)) r` and `(n, r)` runs through `ℕ × ℚ`.
The unbounded generator is handled through its bounded inverse.
-/

namespace HilbertInverseGenerator

open Finset Matrix Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal

/-- The scaling factor of the block with index `(n, r)`. -/
noncomputable def scale (i : ℕ × ℚ) : ℝ := max (y (2 * (i.1 + 1) + 1) : ℝ) (i.2 : ℝ)

theorem y_le_scale (i : ℕ × ℚ) : (y (2 * (i.1 + 1) + 1) : ℝ) ≤ scale i := le_max_left _ _

theorem scale_pos (i : ℕ × ℚ) : 0 < scale i := (y_pos _).trans_le (y_le_scale i)

/-- The space `⊕_{(n, r)} ℂ^{2(n+1)}` over `ℕ × ℚ` (`ℓ²`-direct sum). -/
abbrev GrowthSpace : Type := lp (fun i : ℕ × ℚ => Fiber (i.1 + 1)) 2

theorem hasDerivAt_fiberOp (n : ℕ) (α : ℝ) {ξ : ℝ → ℕ → ℂ} {ξ' : ℕ → ℂ} {s : ℝ}
    (h : ∀ k, HasDerivAt (fun t => ξ t k) (ξ' k) s) :
    HasDerivAt (fun t => fiberOp n α (ξ t)) (fiberOp n α ξ') s := by
  simp only [fiberOp_eq_sum]
  exact HasDerivAt.fun_sum fun k _ => (h k).smul_const _

/-- The eigenvalues of the semigroup on the block with index `i`. -/
noncomputable def semiEv (t : ℝ) (i : ℕ × ℚ) (k : ℕ) : ℂ :=
  Complex.exp (((max t 0 * scale i : ℝ) : ℂ) * ev k)

/-- The eigenvalues of the inverse generator on the block with index `i`. -/
noncomputable def invEv (i : ℕ × ℚ) (k : ℕ) : ℂ := mu k / (scale i : ℂ)

theorem norm_semi_le_exp {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (t : ℝ) (i : ℕ × ℚ) :
    ‖fiberOp (i.1 + 1) α (semiEv t i)‖
      ≤ (1 + 8 * (α / (1 - α))) * Real.exp (-(max t 0)) := by
  have hm : 0 ≤ max t 0 := le_max_right _ _
  have hs := scale_pos i
  refine (norm_fiberOp_exp_le (i.1 + 1) h0 h1 (mul_nonneg hm hs.le)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (bound_pos h0 h1).le
  have hy := y_pos (2 * (i.1 + 1) + 1)
  have : 1 ≤ scale i / y (2 * (i.1 + 1) + 1) := (one_le_div hy).2 (y_le_scale i)
  calc max t 0 = max t 0 * 1 := (mul_one _).symm
    _ ≤ max t 0 * (scale i / y (2 * (i.1 + 1) + 1)) := mul_le_mul_of_nonneg_left this hm
    _ = _ := by ring

theorem norm_semi_le {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (t : ℝ) (i : ℕ × ℚ) :
    ‖fiberOp (i.1 + 1) α (semiEv t i)‖ ≤ 1 + 8 * (α / (1 - α)) :=
  (norm_semi_le_exp h0 h1 t i).trans (mul_le_of_le_one_right (bound_pos h0 h1).le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (le_max_right _ _))))

theorem norm_invEv_le {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (i : ℕ × ℚ) :
    ‖fiberOp (i.1 + 1) α (invEv i)‖ ≤ 1 + 2 * (α / (1 - α)) := by
  have hs := scale_pos i
  have hρ : 0 < α / (1 - α) := div_pos h0 (by linarith)
  have hq : ‖(scale i : ℂ)‖ = scale i := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hsq : Real.sqrt (y (2 * (i.1 + 1) + 1)) ≤ y (2 * (i.1 + 1) + 1) := by
    refine Real.sqrt_le_iff.2 ⟨(y_pos _).le, ?_⟩
    have := two_le_y (2 * (i.1 + 1))
    nlinarith
  have hb := norm_blockCalc_le (i.1 + 1) h0 h1 (invEv i) zero_le_one (fun k hk => by
    rw [invEv, norm_div, hq, div_le_one hs]
    exact (norm_mu_le_sqrt hk).trans (hsq.trans (y_le_scale i)))
  have hv : variation (invEv i) (2 * (i.1 + 1) - 1) ≤ 1 := by
    have e : variation (invEv i) (2 * (i.1 + 1) - 1)
        = variation mu (2 * (i.1 + 1) - 1) / scale i := by
      simp only [variation, invEv, ← sub_div, norm_div, hq, Finset.sum_div]
    rw [e, variation_mu, div_le_one hs, show 2 * (i.1 + 1) - 1 + 1 = 2 * (i.1 + 1) by omega]
    linarith [y_le_scale i, y_le_succ (2 * (i.1 + 1)), y_pos 1]
  rw [norm_fiberOp]
  refine hb.trans ?_
  nlinarith

theorem inv_bound_nonneg {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 0 ≤ 1 + 2 * (α / (1 - α)) := by
  have : 0 < α / (1 - α) := div_pos h0 (by linarith)
  linarith

/-- The semigroup `⊕ exp (t q A_{n+1})`. -/
noncomputable def growthSemi (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (t : ℝ) :
    GrowthSpace →L[ℂ] GrowthSpace :=
  blockOp (fun i => fiberOp (i.1 + 1) α (semiEv t i)) (bound_pos h0 h1).le (norm_semi_le h0 h1 t)

/-- The bounded inverse `⊕ q⁻¹ A_{n+1}⁻¹` of the generator. -/
noncomputable def growthInv (α : ℝ) (h0 : 0 < α) (h1 : α < 1) : GrowthSpace →L[ℂ] GrowthSpace :=
  blockOp (fun i => fiberOp (i.1 + 1) α (invEv i)) (inv_bound_nonneg h0 h1) (norm_invEv_le h0 h1)

theorem norm_growthSemi_le {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖growthSemi α h0 h1 t‖ ≤ (1 + 8 * (α / (1 - α))) * Real.exp (-t) := by
  have hb : ∀ i : ℕ × ℚ, ‖fiberOp (i.1 + 1) α (semiEv t i)‖
      ≤ (1 + 8 * (α / (1 - α))) * Real.exp (-t) := fun i => by
    have := norm_semi_le_exp h0 h1 t i
    rwa [max_eq_left ht] at this
  exact norm_blockOp_le (fun i : ℕ × ℚ => fiberOp (i.1 + 1) α (semiEv t i))
    (mul_nonneg (bound_pos h0 h1).le (Real.exp_pos _).le) hb

theorem continuous_semiEv (i : ℕ × ℚ) (k : ℕ) : Continuous fun t : ℝ => semiEv t i k := by
  unfold semiEv
  fun_prop

set_option maxHeartbeats 2000000 in
theorem growthSemi_isC0Semigroup {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    IsC0Semigroup (growthSemi α h0 h1) where
  zero := ext_blocks fun i a => by
    rw [growthSemi, blockOp_incl, ContinuousLinearMap.one_apply]
    have : fiberOp (i.1 + 1) α (semiEv 0 i) = 1 := by
      rw [← fiberOp_one (i.1 + 1) α]
      exact fiberOp_congr _ _ fun k _ => by simp [semiEv]
    rw [this, ContinuousLinearMap.one_apply]
  add s t hs ht := ext_blocks fun i a => by
    rw [ContinuousLinearMap.mul_apply, growthSemi, growthSemi, growthSemi, blockOp_incl,
      blockOp_incl, blockOp_incl]
    have : fiberOp (i.1 + 1) α (semiEv (s + t) i)
        = fiberOp (i.1 + 1) α (semiEv s i) * fiberOp (i.1 + 1) α (semiEv t i) := by
      rw [fiberOp_mul]
      refine fiberOp_congr _ _ fun k _ => ?_
      rw [semiEv, semiEv, semiEv, ← Complex.exp_add, max_eq_left hs, max_eq_left ht,
        max_eq_left (add_nonneg hs ht)]
      congr 1; push_cast; ring
    rw [this, ContinuousLinearMap.mul_apply]
  cont x := by
    refine Continuous.continuousOn (continuous_iff_continuousAt.2 fun s => ?_)
    refine tendsto_of_blocks (F := growthSemi α h0 h1) (G := growthSemi α h0 h1 s)
      (K := 1 + 8 * (α / (1 - α)))
      (Eventually.of_forall fun t => norm_blockOp_le _ _ _) (fun i a => ?_) x
    have hF : Tendsto (fun t => fiberOp (i.1 + 1) α (semiEv t i)) (𝓝 s)
        (𝓝 (fiberOp (i.1 + 1) α (semiEv s i))) :=
      tendsto_fiberOp (i.1 + 1) α fun k => (continuous_semiEv i k).tendsto s
    have hL := tendsto_map_apply hF (incl (fun i : ℕ × ℚ => Fiber (i.1 + 1)) i) a
    have hS : ∀ t, growthSemi α h0 h1 t (incl (fun i : ℕ × ℚ => Fiber (i.1 + 1)) i a)
        = incl (fun i : ℕ × ℚ => Fiber (i.1 + 1)) i (fiberOp (i.1 + 1) α (semiEv t i) a) :=
      fun t => by rw [growthSemi, blockOp_incl]
    rw [hS s]
    exact hL.congr fun t => (hS t).symm

theorem invEv_mul (i : ℕ × ℚ) (k : ℕ) : (scale i : ℂ) * ev k * invEv i k = 1 := by
  have hs : (scale i : ℂ) ≠ 0 := by exact_mod_cast (scale_pos i).ne'
  rw [invEv]
  field_simp
  exact ev_mul_mu k

/-- On each block the orbit of an element of the range of the inverse is differentiable. -/
theorem block_orbit_hasDerivAt (α : ℝ) (i : ℕ × ℚ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => fiberOp (i.1 + 1) α
        (fun k => Complex.exp (((t * scale i : ℝ) : ℂ) * ev k) * invEv i k))
      (fiberOp (i.1 + 1) α (fun k => Complex.exp (((s * scale i : ℝ) : ℂ) * ev k))) s := by
  refine hasDerivAt_fiberOp _ _ fun k => ?_
  have a : HasDerivAt (fun t : ℝ => ((t * scale i : ℝ) : ℂ) * ev k) ((scale i : ℂ) * ev k) s := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (scale i : ℂ)).mul_const (ev k)
    simpa using this
  have b := a.cexp.mul_const (invEv i k)
  have e : Complex.exp (((s * scale i : ℝ) : ℂ) * ev k) * ((scale i : ℂ) * ev k) * invEv i k
      = Complex.exp (((s * scale i : ℝ) : ℂ) * ev k) := by
    rw [mul_assoc, invEv_mul, mul_one]
  rwa [e] at b

set_option maxHeartbeats 1000000 in
/-- The range of the inverse lies in the domain of the generator. -/
theorem growthInv_mem_graph {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (x : GrowthSpace) :
    (growthInv α h0 h1 x, x) ∈ generatorGraph (growthSemi α h0 h1) := by
  set M := 1 + 8 * (α / (1 - α)) with hM
  set S := growthSemi α h0 h1 with hS
  set B := growthInv α h0 h1 with hB
  let f : (i : ℕ × ℚ) → ℝ → Fiber (i.1 + 1) →L[ℂ] Fiber (i.1 + 1) := fun i t =>
    fiberOp (i.1 + 1) α (fun k => Complex.exp (((t * scale i : ℝ) : ℂ) * ev k) * invEv i k)
  have f0 : ∀ i, f i 0 = fiberOp (i.1 + 1) α (invEv i) := fun i =>
    fiberOp_congr _ _ fun k _ => by simp
  have fblock : ∀ i, ∀ t : ℝ, 0 ≤ t → ∀ a, S t (B (incl _ i a))
      = incl (fun i : ℕ × ℚ => Fiber (i.1 + 1)) i (f i t a) := by
    intro i t ht a
    rw [hS, hB, growthInv, growthSemi, blockOp_incl, blockOp_incl]
    refine congrArg (incl (fun i : ℕ × ℚ => Fiber (i.1 + 1)) i) ?_
    have : f i t = fiberOp (i.1 + 1) α (semiEv t i) * fiberOp (i.1 + 1) α (invEv i) := by
      rw [fiberOp_mul]
      exact fiberOp_congr _ _ fun k _ => by rw [semiEv, max_eq_left ht]
    rw [this, ContinuousLinearMap.mul_apply]
  have fbound : ∀ i, ∀ t : ℝ, 0 ≤ t → ‖f i t - f i 0‖ ≤ M * t := by
    intro i t ht
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := f i) (a := 0) (b := t) (C := M)
      (fun s _ => (block_orbit_hasDerivAt α i s).hasDerivWithinAt) (fun s hs => by
        have := norm_semi_le h0 h1 s i
        have e : fiberOp (i.1 + 1) α (semiEv s i)
            = fiberOp (i.1 + 1) α (fun k => Complex.exp (((s * scale i : ℝ) : ℂ) * ev k)) :=
          fiberOp_congr _ _ fun k _ => by rw [semiEv, max_eq_left hs.1]
        rwa [e] at this) t ⟨ht, le_rfl⟩
    simpa using h
  have hMp : 0 < M := bound_pos h0 h1
  have key := tendsto_of_blocks (l := 𝓝[>] (0 : ℝ))
    (F := fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (S t * B - B)) (G := 1) (K := M) ?_ ?_ x
  · rw [ContinuousLinearMap.one_apply] at key
    refine mem_generatorGraph_of_tendsto (growthSemi_isC0Semigroup h0 h1).zero ?_
    refine key.congr fun t => ?_
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.mul_apply]
    rfl
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have e : S t * B - B = blockOp (fun i => f i t - f i 0) (mul_nonneg hMp.le ht'.le)
        (fun i => fbound i t ht'.le) := ext_blocks fun i a => by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, fblock i t ht'.le,
        blockOp_incl, hB, growthInv, blockOp_incl, ContinuousLinearMap.sub_apply, map_sub, f0]
    rw [norm_smul, e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht')]
    calc _ ≤ t⁻¹ * (M * t) :=
          mul_le_mul_of_nonneg_left (norm_blockOp_le _ _ _) (inv_pos.2 ht').le
      _ = M := by field_simp
  · intro i a
    have d := block_orbit_hasDerivAt α i 0
    have one : fiberOp (i.1 + 1) α (fun k => Complex.exp (((0 * scale i : ℝ) : ℂ) * ev k)) = 1 := by
      rw [← fiberOp_one (i.1 + 1) α]
      exact fiberOp_congr _ _ fun k _ => by simp
    rw [one, hasDerivAt_iff_tendsto_slope_zero] at d
    have d1 : Tendsto (fun t : ℝ => t⁻¹ • (f i t - f i 0)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      refine (d.mono_left (nhdsWithin_mono _ fun t ht => (Set.mem_Ioi.1 ht).ne')).congr
        fun t => ?_
      rw [zero_add]
    have hc : ∀ t : ℝ, t⁻¹ • (f i t - f i 0) = ((t⁻¹ : ℝ) : ℂ) • (f i t - f i 0) :=
      fun t => (Complex.coe_smul _ _).symm
    simp only [hc] at d1
    have d2 : Tendsto (fun t : ℝ => (((t⁻¹ : ℝ) : ℂ) • (f i t - f i 0)) a) (𝓝[>] (0 : ℝ)) (𝓝 a) :=
      ((ContinuousLinearMap.apply ℂ (Fiber (i.1 + 1)) a).continuous.tendsto _).comp d1
    have d3 := ((incl (fun i : ℕ × ℚ => Fiber (i.1 + 1)) i).continuous.tendsto _).comp d2
    refine Tendsto.congr' ?_ d3
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hB' : B (incl _ i a) = incl (fun i : ℕ × ℚ => Fiber (i.1 + 1)) i (f i 0 a) := by
      rw [hB, growthInv, blockOp_incl, f0]
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.mul_apply, fblock i t ht'.le, hB', ← map_sub, ← map_smul]
    simp only [Function.comp_apply]
    refine congrArg (incl (fun i : ℕ × ℚ => Fiber (i.1 + 1)) i) ?_
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply]

set_option maxHeartbeats 1000000 in
theorem growthInv_comm {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (t : ℝ) (x : GrowthSpace) :
    growthSemi α h0 h1 t (growthInv α h0 h1 x) = growthInv α h0 h1 (growthSemi α h0 h1 t x) := by
  have h : growthSemi α h0 h1 t * growthInv α h0 h1
      = growthInv α h0 h1 * growthSemi α h0 h1 t := ext_blocks fun i a => by
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, growthInv, growthSemi,
      blockOp_incl, blockOp_incl, blockOp_incl, blockOp_incl]
    refine congrArg (incl (fun i : ℕ × ℚ => Fiber (i.1 + 1)) i) ?_
    have e : fiberOp (i.1 + 1) α (semiEv t i) * fiberOp (i.1 + 1) α (invEv i)
        = fiberOp (i.1 + 1) α (invEv i) * fiberOp (i.1 + 1) α (semiEv t i) := by
      rw [fiberOp_mul, fiberOp_mul]
      exact fiberOp_congr _ _ fun k _ => mul_comm _ _
    exact congrArg (fun T : Fiber (i.1 + 1) →L[ℂ] Fiber (i.1 + 1) => T a) e
  exact congrArg (fun T : GrowthSpace →L[ℂ] GrowthSpace => T x) h

/-- The generator of `growthSemi` is the (unbounded) inverse of the injective operator
`growthInv`. -/
theorem generatorGraph_growthSemi {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    generatorGraph (growthSemi α h0 h1)
      = {p : GrowthSpace × GrowthSpace | growthInv α h0 h1 p.2 = p.1} := by
  ext ⟨x, z⟩
  constructor
  · intro h
    have hx : HasDerivWithinAt (fun t => growthSemi α h0 h1 t x) z (Set.Ici 0) 0 := h
    have a := (((growthInv α h0 h1).restrictScalars ℝ).hasFDerivAt
      (x := growthSemi α h0 h1 0 x)).comp_hasDerivWithinAt (0 : ℝ) hx
    have b : HasDerivWithinAt (fun t => growthSemi α h0 h1 t (growthInv α h0 h1 x)) x
        (Set.Ici 0) 0 := growthInv_mem_graph h0 h1 x
    have a' : HasDerivWithinAt (fun t => growthSemi α h0 h1 t (growthInv α h0 h1 x))
        (growthInv α h0 h1 z) (Set.Ici 0) 0 := by
      refine a.congr (fun t _ => ?_) ?_
      · exact growthInv_comm h0 h1 t x
      · exact growthInv_comm h0 h1 0 x
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ a' b
  · intro h
    have h' : growthInv α h0 h1 z = x := h
    rw [← h']
    exact growthInv_mem_graph h0 h1 z

theorem exp_growthInv_incl {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (t : ℝ) (i : ℕ × ℚ)
    (a : Fiber (i.1 + 1)) :
    NormedSpace.exp ((t : ℂ) • growthInv α h0 h1) (incl _ i a)
      = incl (fun i : ℕ × ℚ => Fiber (i.1 + 1)) i
        (fiberOp (i.1 + 1) α (fun k => Complex.exp (t * invEv i k)) a) := by
  rw [← exp_smul_fiberOp]
  refine exp_intertwine (fun a => ?_) a
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, growthInv, blockOp_incl,
    map_smul]

/-- By density of the rationals every real scaling factor is seen by the direct sum. -/
theorem norm_scaled_block_le {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (t : ℝ) (n : ℕ) {r : ℝ}
    (hr : (y (2 * n + 3) : ℝ) ≤ r) :
    ‖fiberOp (n + 1) α (fun k => Complex.exp (t * (mu k / (r : ℂ))))‖
      ≤ ‖NormedSpace.exp ((t : ℂ) • growthInv α h0 h1)‖ := by
  set Y : ℝ := (y (2 * n + 3) : ℝ) with hY
  have hYp : 0 < Y := y_pos _
  let g : ℝ → ℝ := fun r =>
    ‖fiberOp (n + 1) α (fun k => Complex.exp (t * (mu k / ((max Y r : ℝ) : ℂ))))‖
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.2 fun s => (tendsto_fiberOp (n + 1) α fun k => ?_).norm
    have hne : ((max Y s : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (lt_of_lt_of_le hYp (le_max_left _ _)).ne'
    have c1 : Continuous fun r : ℝ => ((max Y r : ℝ) : ℂ) := by fun_prop
    exact (Complex.continuous_exp.tendsto _).comp
      ((tendsto_const_nhds.div (c1.tendsto s) hne).const_mul _)
  have hall : ∀ r : ℝ, g r ≤ ‖NormedSpace.exp ((t : ℂ) • growthInv α h0 h1)‖ := by
    intro r
    refine Rat.denseRange_cast.induction_on (p := fun r : ℝ =>
      g r ≤ ‖NormedSpace.exp ((t : ℂ) • growthInv α h0 h1)‖) r
      (isClosed_le hg continuous_const) fun q => ?_
    exact norm_block_le (i := ((n, q) : ℕ × ℚ)) fun a => exp_growthInv_incl h0 h1 t (n, q) a
  have := hall r
  simp only [g, max_eq_right hr] at this
  exact this

theorem exp_exp_one_le : Real.exp (Real.exp 1) ≤ 16 := by
  have a : Real.exp 1 ≤ 68 / 25 := by linarith [Real.exp_one_lt_d9]
  refine (Real.exp_le_exp.2 a).trans ?_
  refine le_of_pow_le_pow_left₀ (n := 25) (by norm_num) (by norm_num) ?_
  calc Real.exp (68 / 25) ^ 25 = Real.exp 1 ^ 68 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    _ ≤ 2.7183 ^ 68 := by
        apply pow_le_pow_left₀ (Real.exp_pos _).le; linarith [Real.exp_one_lt_d9]
    _ ≤ 16 ^ 25 := by norm_num

theorem nat_le_y (k : ℕ) : (k : ℝ) ≤ y k := by
  induction k with
  | zero => simp [y]
  | succ k ih =>
    rw [y_succ]; push_cast
    have h : (y k : ℝ) ≤ (y k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero (y k)
    linarith

/-- The iterated logarithm at time `t`, controlled by the block index. -/
theorem loglog_le {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : t < Real.pi * y (2 * n + 3)) :
    Real.log (Real.log (t + Real.exp (Real.exp 1))) ≤ 2 * n + 2 := by
  have e1 := Real.exp_pos (Real.exp 1)
  have hy := y_pos (2 * n + 3)
  have hle : t + Real.exp (Real.exp 1) ≤ Real.exp (Real.exp (2 * n + 2)) := by
    refine le_trans ?_ (y_upper n)
    nlinarith [exp_exp_one_le, Real.pi_lt_four]
  have l1 : Real.log (t + Real.exp (Real.exp 1)) ≤ Real.exp (2 * n + 2) :=
    (Real.log_le_iff_le_exp (by linarith)).2 hle
  have l0 : 0 < Real.log (t + Real.exp (Real.exp 1)) :=
    lt_of_lt_of_le (Real.exp_pos 1) ((Real.le_log_iff_exp_le (by linarith)).2 (by linarith))
  exact (Real.log_le_iff_le_exp l0).2 l1

theorem loglog_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Real.log (Real.log (t + Real.exp (Real.exp 1))) := by
  have e1 := Real.exp_pos (Real.exp 1)
  refine Real.log_nonneg ?_
  have h : Real.exp 1 ≤ Real.log (t + Real.exp (Real.exp 1)) :=
    (Real.le_log_iff_exp_le (by linarith)).2 (by linarith)
  linarith [Real.add_one_le_exp (1 : ℝ)]

theorem one_le_norm_exp_growthInv {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (t : ℝ) :
    1 ≤ ‖NormedSpace.exp ((t : ℂ) • growthInv α h0 h1)‖ := by
  have lim : Tendsto (fun r : ℝ => ‖fiberOp (0 + 1) α
      (fun k => Complex.exp (t * (mu k / (r : ℂ))))‖) atTop (𝓝 1) := by
    have h := (tendsto_fiberOp (l := atTop) (0 + 1) α (η := fun _ => 1)
      (ξ := fun (r : ℝ) k => Complex.exp (t * (mu k / (r : ℂ)))) fun k => ?_).norm
    · have one : ‖(1 : Fiber (0 + 1) →L[ℂ] Fiber (0 + 1))‖ = 1 := norm_one
      rwa [fiberOp_one, one] at h
    · have a : Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
      have b : Tendsto (fun r : ℝ => (t : ℂ) * (mu k * ((r⁻¹ : ℝ) : ℂ))) atTop (𝓝 0) := by
        simpa using (a.const_mul (mu k)).const_mul (t : ℂ)
      have c := (Complex.continuous_exp.tendsto 0).comp b
      rw [Complex.exp_zero] at c
      refine c.congr fun r => ?_
      simp [div_eq_mul_inv]
  exact le_of_tendsto lim ((eventually_ge_atTop (y (2 * 0 + 3) : ℝ)).mono fun r hr =>
    norm_scaled_block_le h0 h1 t 0 hr)

/-- **Doubly logarithmic lower bound for all times.** -/
theorem inverse_semigroup_growth {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-Real.pi) / 4 * Real.log (Real.log (t + Real.exp (Real.exp 1))) ^ α
      ≤ ‖NormedSpace.exp ((t : ℂ) • growthInv α h0 h1)‖ := by
  set L := Real.log (Real.log (t + Real.exp (Real.exp 1))) with hL
  have hL0 : 0 ≤ L := loglog_nonneg ht
  have hpi := Real.pi_pos
  have quarter : 1 / 4 * L ^ α ≤ (L / 4) ^ α := by
    rw [Real.div_rpow hL0 (by norm_num), one_div, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine inv_anti₀ (by positivity) ?_
    calc (4 : ℝ) ^ α ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
      _ = 4 := Real.rpow_one 4
  have main : Real.exp (-Real.pi) * (L / 4) ^ α
      ≤ ‖NormedSpace.exp ((t : ℂ) • growthInv α h0 h1)‖ := by
    rcases lt_or_ge t (Real.pi * y (2 * 0 + 3)) with hsmall | hlarge
    · have hl := loglog_le ht hsmall
      rw [← hL] at hl
      norm_num at hl
      refine le_trans ?_ (one_le_norm_exp_growthInv h0 h1 t)
      have a : (L / 4) ^ α ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) h0.le
      have b : Real.exp (-Real.pi) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      calc _ ≤ (1 : ℝ) * 1 := mul_le_mul b a (by positivity) zero_le_one
        _ = 1 := one_mul 1
    · classical
      have hex : ∃ n : ℕ, t < Real.pi * y (2 * (n + 1) + 3) := by
        obtain ⟨n, hn⟩ := exists_nat_gt t
        refine ⟨n, hn.trans_le ?_⟩
        have a := nat_le_y (2 * (n + 1) + 3)
        push_cast at a
        have := (n.cast_nonneg : (0 : ℝ) ≤ n)
        nlinarith [Real.pi_gt_three]
      let n := Nat.find hex
      have hn1 : t < Real.pi * y (2 * (n + 1) + 3) := Nat.find_spec hex
      have hn0 : Real.pi * y (2 * n + 3) ≤ t := by
        rcases Nat.eq_zero_or_pos n with h | h
        · rw [h]; exact hlarge
        · have := Nat.find_min hex (m := n - 1) (by omega)
          rw [show n - 1 + 1 = n by omega] at this
          exact not_lt.1 this
      have hl := loglog_le ht hn1
      rw [← hL] at hl
      push_cast at hl
      have hr : (y (2 * n + 3) : ℝ) ≤ t / Real.pi := by
        rw [le_div_iff₀ hpi]; linarith
      have hrp : 0 < t / Real.pi := (y_pos _).trans_le hr
      have htp : 0 < t := by
        have := mul_pos hrp hpi
        rwa [div_mul_cancel₀ _ hpi.ne'] at this
      have b := norm_scaled_block_le h0 h1 t n hr
      have e : (fun k => Complex.exp (t * (mu k / ((t / Real.pi : ℝ) : ℂ))))
          = fun k => Complex.exp (Real.pi * mu k) := by
        funext k
        congr 1
        have : (t : ℂ) ≠ 0 := by exact_mod_cast htp.ne'
        have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
        push_cast
        field_simp
      rw [e] at b
      refine le_trans ?_ ((le_norm_fiberOp_pi n h0 h1).trans b)
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact Real.rpow_le_rpow (by positivity) (by linarith) h0.le
  refine le_trans ?_ main
  have := mul_le_mul_of_nonneg_left quarter (Real.exp_pos (-Real.pi)).le
  linarith

/-- **An exponentially stable semigroup on a Hilbert space with bounded inverse generator whose
inverse semigroup grows at least like a power of the iterated logarithm.** -/
theorem doubly_logarithmic_growth (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    IsC0Semigroup (growthSemi α h0 h1) ∧
    (∀ t : ℝ, 0 ≤ t → ‖growthSemi α h0 h1 t‖ ≤ (1 + 8 * (α / (1 - α))) * Real.exp (-t)) ∧
    generatorGraph (growthSemi α h0 h1)
      = {p : GrowthSpace × GrowthSpace | growthInv α h0 h1 p.2 = p.1} ∧
    ∀ t : ℝ, 0 ≤ t →
      Real.exp (-Real.pi) / 4 * Real.log (Real.log (t + Real.exp (Real.exp 1))) ^ α
        ≤ ‖NormedSpace.exp ((t : ℂ) • growthInv α h0 h1)‖ :=
  ⟨growthSemi_isC0Semigroup h0 h1, fun _ ht => norm_growthSemi_le h0 h1 ht,
    generatorGraph_growthSemi h0 h1, fun _ ht => inverse_semigroup_growth h0 h1 ht⟩

/-- The same statement with the semigroup bound `(1 + ε) e^{-t}` and the exponent
`ε / (ε + 8)`. -/
theorem doubly_logarithmic_growth_eps (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : ℝ → GrowthSpace →L[ℂ] GrowthSpace) (B : GrowthSpace →L[ℂ] GrowthSpace),
      IsC0Semigroup S ∧ (∀ t : ℝ, 0 ≤ t → ‖S t‖ ≤ (1 + ε) * Real.exp (-t)) ∧
      generatorGraph S = {p : GrowthSpace × GrowthSpace | B p.2 = p.1} ∧
      ∀ t : ℝ, 0 ≤ t → Real.exp (-Real.pi) / 4
          * Real.log (Real.log (t + Real.exp (Real.exp 1))) ^ (ε / (ε + 8))
        ≤ ‖NormedSpace.exp ((t : ℂ) • B)‖ := by
  obtain ⟨h0, h1, he⟩ := exponent_spec hε
  have h := doubly_logarithmic_growth (ε / (ε + 8)) h0 h1
  rw [he] at h
  exact ⟨_, _, h⟩

end HilbertInverseGenerator
