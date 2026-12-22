import HilbertInverseGenerator.BlockSums

/-!
# A strongly stable bounded generator whose inverse generates no semigroup
-/

namespace HilbertInverseGenerator

open Finset Matrix Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal

/-- The space `⊕ₙ ℂ^{2(n+1)}` (`ℓ²`-direct sum). -/
abbrev StableSpace : Type := lp (fun n : ℕ => Fiber (n + 1)) 2

theorem norm_fiber_ev_le (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    ‖fiberOp (n + 1) α ev‖ ≤ 1 + α / (1 - α) := by
  rw [norm_fiberOp]; exact norm_gen_le (n + 1) h0 h1

theorem stable_bound_nonneg {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 0 ≤ 1 + α / (1 - α) := by
  have : 0 < α / (1 - α) := div_pos h0 (by linarith)
  linarith

/-- The bounded operator `A = ⊕ₙ A_{n+1}`. -/
noncomputable def stableGen (α : ℝ) (h0 : 0 < α) (h1 : α < 1) : StableSpace →L[ℂ] StableSpace :=
  blockOp (fun n => fiberOp (n + 1) α ev) (stable_bound_nonneg h0 h1) (norm_fiber_ev_le α h0 h1)

theorem exp_stableGen_incl {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (t : ℝ) (n : ℕ) (a : Fiber (n + 1)) :
    NormedSpace.exp ((t : ℂ) • stableGen α h0 h1) (incl _ n a)
      = incl (fun n : ℕ => Fiber (n + 1)) n
        (fiberOp (n + 1) α (fun k => Complex.exp (t * ev k)) a) := by
  rw [← exp_smul_fiberOp]
  refine exp_intertwine (fun a => ?_) a
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, stableGen, blockOp_incl,
    map_smul]

theorem norm_fiber_exp_le {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ‖fiberOp (n + 1) α (fun k => Complex.exp (t * ev k))‖ ≤ 1 + 8 * (α / (1 - α)) := by
  refine (norm_fiberOp_exp_le (n + 1) h0 h1 ht).trans ?_
  refine mul_le_of_le_one_right (bound_pos h0 h1).le (Real.exp_le_one_iff.2 ?_)
  have := y_pos (2 * (n + 1) + 1)
  exact neg_nonpos.2 (by positivity)

theorem norm_exp_stableGen_le {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((t : ℂ) • stableGen α h0 h1)‖ ≤ 1 + 8 * (α / (1 - α)) := by
  have e : NormedSpace.exp ((t : ℂ) • stableGen α h0 h1)
      = blockOp (fun n => fiberOp (n + 1) α (fun k => Complex.exp (t * ev k)))
        (bound_pos h0 h1).le (norm_fiber_exp_le h0 h1 ht) :=
    ext_blocks fun n a => by rw [exp_stableGen_incl, blockOp_incl]
  rw [e]
  exact norm_blockOp_le _ _ _

theorem stableGen_strongly_stable {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (x : StableSpace) :
    Tendsto (fun t : ℝ => NormedSpace.exp ((t : ℂ) • stableGen α h0 h1) x) atTop (𝓝 0) := by
  have h := tendsto_of_blocks (l := atTop)
    (F := fun t : ℝ => NormedSpace.exp ((t : ℂ) • stableGen α h0 h1)) (G := 0)
    (K := 1 + 8 * (α / (1 - α)))
    ((eventually_ge_atTop 0).mono fun t ht => norm_exp_stableGen_le h0 h1 ht) (fun n a => ?_) x
  · simpa using h
  · rw [ContinuousLinearMap.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    have hω : 0 < 1 / (y (2 * (n + 1) + 1) : ℝ) := by have := y_pos (2 * (n + 1) + 1); positivity
    have lim : Tendsto (fun t : ℝ => (1 + 8 * (α / (1 - α)))
        * Real.exp (-(1 / (y (2 * (n + 1) + 1) : ℝ) * t)) * ‖a‖) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hω)).const_mul (1 + 8 * (α / (1 - α)))
      simpa using this.mul_const ‖a‖
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [exp_stableGen_incl, norm_incl]
    exact ContinuousLinearMap.le_of_opNorm_le _ (norm_fiberOp_exp_le (n + 1) h0 h1 ht) a

theorem fiber_ev_mu (n : ℕ) (α : ℝ) (a : Fiber n) :
    fiberOp n α ev (fiberOp n α mu a) = a := by
  have h : fiberOp n α ev * fiberOp n α mu = 1 := by
    rw [fiberOp_mul, ← fiberOp_one n α]
    exact fiberOp_congr n α fun k _ => ev_mul_mu k
  exact congrArg (fun T : Fiber n →L[ℂ] Fiber n => T a) h

theorem fiber_mu_ev (n : ℕ) (α : ℝ) (a : Fiber n) :
    fiberOp n α mu (fiberOp n α ev a) = a := by
  have h : fiberOp n α mu * fiberOp n α ev = 1 := by
    rw [fiberOp_mul, ← fiberOp_one n α]
    exact fiberOp_congr n α fun k _ => by rw [mul_comm]; exact ev_mul_mu k
  exact congrArg (fun T : Fiber n →L[ℂ] Fiber n => T a) h

theorem stableGen_injective {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Function.Injective (stableGen α h0 h1) := by
  intro x z hxz
  apply lp.ext
  funext n
  have h : fiberOp (n + 1) α ev (x n) = fiberOp (n + 1) α ev (z n) :=
    congrArg (fun w : StableSpace => w n) hxz
  rw [← fiber_mu_ev (n + 1) α (x n), h, fiber_mu_ev]

theorem stableGen_denseRange {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    DenseRange (stableGen α h0 h1) := by
  intro x
  refine mem_closure_of_tendsto (hasSum_incl x) (Eventually.of_forall fun s => ?_)
  refine ⟨∑ n ∈ s, incl (fun n : ℕ => Fiber (n + 1)) n (fiberOp (n + 1) α mu (x n)), ?_⟩
  rw [map_sum]
  exact sum_congr rfl fun n _ => by rw [stableGen, blockOp_incl, fiber_ev_mu]

set_option maxHeartbeats 1000000 in
/-- A semigroup whose generator extends `A⁻¹` coincides on every block with the matrix
semigroup. -/
theorem semigroup_on_block {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {S : ℝ → StableSpace →L[ℂ] StableSpace}
    (hS : IsC0Semigroup S)
    (hgen : {p : StableSpace × StableSpace | stableGen α h0 h1 p.2 = p.1} ⊆ generatorGraph S)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (a : Fiber (n + 1)) :
    S t (incl _ n a) = incl (fun n : ℕ => Fiber (n + 1)) n
      (fiberOp (n + 1) α (fun k => Complex.exp (t * mu k)) a) := by
  have hk : ∀ k, stableGen α h0 h1
      (mu k • incl (fun n : ℕ => Fiber (n + 1)) n (fiberProj (n + 1) α k a))
      = incl (fun n : ℕ => Fiber (n + 1)) n (fiberProj (n + 1) α k a) := by
    intro k
    rw [map_smul, stableGen, blockOp_incl, fiberOp_fiberProj, map_smul, smul_smul, mul_comm,
      ev_mul_mu, one_smul]
  have h : ∀ k, S t (incl _ n (fiberProj (n + 1) α k a))
      = incl (fun n : ℕ => Fiber (n + 1)) n
        (fiberOp (n + 1) α (fun k => Complex.exp (t * mu k)) (fiberProj (n + 1) α k a)) := by
    intro k
    rw [fiberOp_fiberProj, map_smul]
    exact semigroup_eigenvector_of_inverse hS hgen (hk k) ht
  conv_lhs => rw [← sum_fiberProj (n + 1) α a]
  conv_rhs => rw [← sum_fiberProj (n + 1) α a]
  simp only [map_sum, h]

/-- **A bounded strongly stable semigroup generator on a Hilbert space whose inverse, a closed
densely defined operator, has no extension generating a strongly continuous semigroup.** -/
theorem strongly_stable_inverse_failure (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    (∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • stableGen α h0 h1)‖ ≤ 1 + 8 * (α / (1 - α))) ∧
    (∀ x, Tendsto (fun t : ℝ => NormedSpace.exp ((t : ℂ) • stableGen α h0 h1) x) atTop (𝓝 0)) ∧
    Function.Injective (stableGen α h0 h1) ∧ DenseRange (stableGen α h0 h1) ∧
    ¬ ∃ S : ℝ → StableSpace →L[ℂ] StableSpace, IsC0Semigroup S ∧
      {p : StableSpace × StableSpace | stableGen α h0 h1 p.2 = p.1} ⊆ generatorGraph S := by
  refine ⟨fun t ht => norm_exp_stableGen_le h0 h1 ht, stableGen_strongly_stable h0 h1,
    stableGen_injective h0 h1, stableGen_denseRange h0 h1, ?_⟩
  rintro ⟨S, hS, hgen⟩
  obtain ⟨m, hm⟩ := exists_large_fiber h0 h1 ‖S Real.pi‖
  have hb := norm_block_le (E := fun n : ℕ => Fiber (n + 1)) (F := S Real.pi) (i := m)
    (T := fiberOp (m + 1) α (fun k => Complex.exp (Real.pi * mu k)))
    (fun a => semigroup_on_block h0 h1 hS hgen Real.pi_pos.le m a)
  exact absurd hb (not_le.2 hm)

/-- The exponent belonging to a prescribed bound `1 + ε`. -/
theorem exponent_spec {ε : ℝ} (hε : 0 < ε) :
    0 < ε / (ε + 8) ∧ ε / (ε + 8) < 1 ∧
      1 + 8 * (ε / (ε + 8) / (1 - ε / (ε + 8))) = 1 + ε := by
  have p : 0 < ε + 8 := by linarith
  refine ⟨by positivity, (div_lt_one p).2 (by linarith), ?_⟩
  have e : 1 - ε / (ε + 8) = 8 / (ε + 8) := by field_simp; ring
  rw [e]
  field_simp

/-- The same statement with the semigroup bound `1 + ε`. -/
theorem strongly_stable_inverse_failure_eps (ε : ℝ) (hε : 0 < ε) :
    ∃ A : StableSpace →L[ℂ] StableSpace,
      (∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ 1 + ε) ∧
      (∀ x, Tendsto (fun t : ℝ => NormedSpace.exp ((t : ℂ) • A) x) atTop (𝓝 0)) ∧
      Function.Injective A ∧ DenseRange A ∧
      ¬ ∃ S : ℝ → StableSpace →L[ℂ] StableSpace, IsC0Semigroup S ∧
        {p : StableSpace × StableSpace | A p.2 = p.1} ⊆ generatorGraph S := by
  obtain ⟨h0, h1, he⟩ := exponent_spec hε
  have h := strongly_stable_inverse_failure (ε / (ε + 8)) h0 h1
  rw [he] at h
  exact ⟨_, h⟩

end HilbertInverseGenerator
