import HilbertInverseGenerator.DecoupledFiniteBlocks

/-!
# Block diagonal operators on `ℓ²`-direct sums and strongly continuous semigroups
-/

namespace HilbertInverseGenerator

open Finset Matrix Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal

/-! ### Strongly continuous semigroups and their generators -/

section Semigroups

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A strongly continuous one-parameter semigroup of bounded operators (only the values at
`t ≥ 0` are relevant). -/
structure IsC0Semigroup (S : ℝ → X →L[ℂ] X) : Prop where
  zero : S 0 = 1
  add : ∀ s t, 0 ≤ s → 0 ≤ t → S (s + t) = S s * S t
  cont : ∀ x, ContinuousOn (fun t => S t x) (Set.Ici 0)

/-- The graph of the infinitesimal generator: the pairs `(x, z)` for which `t ↦ S t x` has right
derivative `z` at `0`. -/
def generatorGraph (S : ℝ → X →L[ℂ] X) : Set (X × X) :=
  {p | HasDerivWithinAt (fun t => S t p.1) p.2 (Set.Ici 0) 0}

/-- On an eigenvector of the generator the semigroup acts by the scalar exponential. -/
theorem semigroup_eigenvector {S : ℝ → X →L[ℂ] X} (hS : IsC0Semigroup S) {x : X} {c : ℂ}
    (hx : (x, c • x) ∈ generatorGraph S) {t : ℝ} (ht : 0 ≤ t) :
    S t x = Complex.exp (t * c) • x := by
  have hx' : HasDerivWithinAt (fun h => S h x) (c • x) (Set.Ici 0) 0 := hx
  have der : ∀ s, 0 ≤ s → HasDerivWithinAt (fun h => S h x) (c • S s x) (Set.Ici s) s := by
    intro s hs
    have inner : HasDerivWithinAt (fun h : ℝ => h - s) 1 (Set.Ici s) s :=
      ((hasDerivAt_id s).sub_const s).hasDerivWithinAt
    have hx0 : HasDerivWithinAt (fun h => S h x) (c • x) (Set.Ici 0) (s - s) := by
      rwa [sub_self]
    have comp := HasDerivWithinAt.scomp (h := fun r : ℝ => r - s) s hx0 inner
      (fun r hr => Set.mem_Ici.2 (sub_nonneg.2 (Set.mem_Ici.1 hr)))
    have lin := HasFDerivAt.comp_hasDerivWithinAt
      (f := (fun h => S h x) ∘ fun r : ℝ => r - s) s
      (((S s).restrictScalars ℝ).hasFDerivAt) comp
    have e : (S s).restrictScalars ℝ ((1 : ℝ) • c • x) = c • S s x := by simp
    rw [e] at lin
    refine lin.congr (fun h hh => ?_) ?_
    · have := hS.add s (h - s) hs (sub_nonneg.2 hh)
      rw [add_sub_cancel] at this
      simp [this]
    · simp [hS.zero]
  have hexp : ∀ s : ℝ, HasDerivAt (fun h : ℝ => Complex.exp (-(h * c)))
      (-c * Complex.exp (-(s * c))) s := by
    intro s
    have a0 : HasDerivAt (fun h : ℝ => (h : ℂ) * c) c s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const c
    have a : HasDerivAt (fun h : ℝ => -((h : ℂ) * c)) (-c) s := a0.neg
    simpa [mul_comm] using a.cexp
  have hconst := constant_of_has_deriv_right_zero (a := (0 : ℝ)) (b := t)
    (f := fun h : ℝ => Complex.exp (-(h * c)) • S h x) ?_ ?_ t ⟨ht, le_rfl⟩
  · simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_smul, hS.zero,
      ContinuousLinearMap.one_apply] at hconst
    calc S t x = Complex.exp (t * c) • (Complex.exp (-(t * c)) • S t x) := by
          rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
      _ = Complex.exp (t * c) • x := by rw [hconst]
  · refine ContinuousOn.smul ?_ ((hS.cont x).mono fun s hs => hs.1)
    exact Continuous.continuousOn (by fun_prop)
  · intro s hs
    have h := (hexp s).hasDerivWithinAt (s := Set.Ici s) |>.smul (der s hs.1)
    have e : Complex.exp (-(s * c)) • c • S s x + (-c * Complex.exp (-(s * c))) • S s x = 0 := by
      rw [smul_smul, ← add_smul, show Complex.exp (-(s * c)) * c + -c * Complex.exp (-(s * c)) = 0
        by ring, zero_smul]
    rwa [e] at h

/-- The eigenvector identity for a semigroup whose generator extends the inverse of `B`. -/
theorem semigroup_eigenvector_of_inverse {S : ℝ → X →L[ℂ] X} (hS : IsC0Semigroup S)
    {B : X →L[ℂ] X} (hgen : {p : X × X | B p.2 = p.1} ⊆ generatorGraph S) {x : X} {c : ℂ}
    (hx : B (c • x) = x) {t : ℝ} (ht : 0 ≤ t) : S t x = Complex.exp (t * c) • x := by
  have hm : (x, c • x) ∈ {p : X × X | B p.2 = p.1} := hx
  exact semigroup_eigenvector hS (hgen hm) ht

/-- Membership in the graph of the generator through the difference quotients. -/
theorem mem_generatorGraph_of_tendsto {S : ℝ → X →L[ℂ] X} (hS : S 0 = 1) {x z : X}
    (h : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (S t x - x)) (𝓝[>] (0 : ℝ)) (𝓝 z)) :
    (x, z) ∈ generatorGraph S := by
  change HasDerivWithinAt (fun t => S t x) z (Set.Ici 0) 0
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine h.congr fun t => ?_
  rw [slope_def_module, sub_zero, hS, ContinuousLinearMap.one_apply, Complex.coe_smul]

end Semigroups

/-! ### Block diagonal operators -/

section Blocks

variable {ι : Type*} [DecidableEq ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℂ (E i)]

/-- The block diagonal operator with uniformly bounded blocks. -/
noncomputable def blockOp (T : ∀ i, E i →L[ℂ] E i) {K : ℝ} (hK : 0 ≤ K) (h : ∀ i, ‖T i‖ ≤ K) :
    lp E 2 →L[ℂ] lp E 2 := lp.mapCLM 2 T hK h

theorem blockOp_apply (T : ∀ i, E i →L[ℂ] E i) {K : ℝ} (hK : 0 ≤ K) (h : ∀ i, ‖T i‖ ≤ K)
    (x : lp E 2) (i : ι) : blockOp T hK h x i = T i (x i) := rfl

theorem norm_blockOp_le (T : ∀ i, E i →L[ℂ] E i) {K : ℝ} (hK : 0 ≤ K) (h : ∀ i, ‖T i‖ ≤ K) :
    ‖blockOp T hK h‖ ≤ K := lp.norm_mapCLM_le 2 T hK h

/-- The inclusion of a block. -/
noncomputable def incl (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    (i : ι) : E i →L[ℂ] lp E 2 := lp.singleContinuousLinearMap ℂ E 2 i

theorem incl_eq (i : ι) (a : E i) : incl E i a = lp.single 2 i a := rfl

theorem norm_incl (i : ι) (a : E i) : ‖incl E i a‖ = ‖a‖ := by
  rw [incl_eq]; exact lp.norm_single (by norm_num) i a

theorem blockOp_incl (T : ∀ i, E i →L[ℂ] E i) {K : ℝ} (hK : 0 ≤ K) (h : ∀ i, ‖T i‖ ≤ K)
    (i : ι) (a : E i) : blockOp T hK h (incl E i a) = incl E i (T i a) := by
  apply lp.ext
  funext j
  rw [blockOp_apply, incl_eq, incl_eq]
  by_cases hj : j = i
  · subst hj; rw [lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ hj, lp.single_apply_ne _ _ _ hj, map_zero]

theorem hasSum_incl (x : lp E 2) : HasSum (fun i => incl E i (x i)) x :=
  lp.hasSum_single (by norm_num) x

/-- Strong convergence of uniformly bounded operators can be tested on the blocks. -/
theorem tendsto_of_blocks {β : Type*} {l : Filter β} {F : β → lp E 2 →L[ℂ] lp E 2}
    {G : lp E 2 →L[ℂ] lp E 2} {K : ℝ} (hF : ∀ᶠ t in l, ‖F t‖ ≤ K)
    (h : ∀ i a, Tendsto (fun t => F t (incl E i a)) l (𝓝 (G (incl E i a)))) (x : lp E 2) :
    Tendsto (fun t => F t x) l (𝓝 (G x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M := |K| + ‖G‖ + 1 with hM
  have hMpos : 0 < M := by positivity
  obtain ⟨s, hs⟩ := ((Metric.tendsto_nhds.1 (hasSum_incl x)) (ε / (2 * M)) (by positivity)).exists
  set z := ∑ i ∈ s, incl E i (x i) with hz
  have hxz : ‖x - z‖ < ε / (2 * M) := by rwa [dist_comm, dist_eq_norm] at hs
  have hfin : Tendsto (fun t => F t z) l (𝓝 (G z)) := by
    simp only [hz, map_sum]
    exact tendsto_finsetSum _ fun i _ => h i (x i)
  filter_upwards [hF, (Metric.tendsto_nhds.1 hfin) (ε / 2) (by positivity)] with t h1 h2
  rw [dist_eq_norm] at h2 ⊢
  have e : F t x - G x = F t (x - z) - G (x - z) + (F t z - G z) := by simp only [map_sub]; abel
  have b1 : ‖F t (x - z)‖ ≤ |K| * ‖x - z‖ :=
    (F t).le_of_opNorm_le (h1.trans (le_abs_self K)) _
  have b2 : ‖G (x - z)‖ ≤ ‖G‖ * ‖x - z‖ := G.le_opNorm _
  have b3 : (|K| + ‖G‖) * ‖x - z‖ ≤ ε / 2 := by
    calc _ ≤ M * ‖x - z‖ := by gcongr; linarith
      _ ≤ M * (ε / (2 * M)) := by gcongr
      _ = ε / 2 := by field_simp
  rw [e]
  calc _ ≤ ‖F t (x - z)‖ + ‖G (x - z)‖ + ‖F t z - G z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ < ε := by linarith

/-- Bounded operators agreeing on the blocks are equal. -/
theorem ext_blocks {F G : lp E 2 →L[ℂ] lp E 2} (h : ∀ i a, F (incl E i a) = G (incl E i a)) :
    F = G := by
  ext1 x
  have a := (hasSum_incl x).mapL F
  have b := (hasSum_incl x).mapL G
  simp only [h] at a
  exact a.unique b

/-- An operator containing `T` as a block is at least as large as `T`. -/
theorem norm_block_le {F : lp E 2 →L[ℂ] lp E 2} {i : ι} {T : E i →L[ℂ] E i}
    (h : ∀ a, F (incl E i a) = incl E i (T a)) : ‖T‖ ≤ ‖F‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a => ?_
  rw [← norm_incl i (T a), ← h, ← norm_incl i a]
  exact F.le_opNorm _

/-- Exponentials respect intertwining relations. -/
theorem exp_intertwine {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z] {F : Y →L[ℂ] Y} {T : Z →L[ℂ] Z}
    {J : Z →L[ℂ] Y} (h : ∀ a, F (J a) = J (T a)) (a : Z) :
    NormedSpace.exp F (J a) = J (NormedSpace.exp T a) := by
  have hp : ∀ n : ℕ, ∀ a, (F ^ n) (J a) = J ((T ^ n) a) := by
    intro n
    induction n with
    | zero => intro a; simp
    | succ n ih => intro a; rw [pow_succ, pow_succ]; simp [h, ih]
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) F).mapL
    (ContinuousLinearMap.apply ℂ Y (J a))
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T).mapL
    (J.comp (ContinuousLinearMap.apply ℂ Z a))
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, hp, map_smul] at h1 h2
  exact h1.unique h2

end Blocks

/-! ### The finite blocks as operators -/

/-- The Hilbert space carrying the block with `2n` eigenvalues. -/
abbrev Fiber (n : ℕ) : Type := EuclideanSpace ℂ (Fin n ⊕ Fin n)

/-- The operator with eigenvalue sequence `ξ` on a fibre. -/
noncomputable def fiberOp (n : ℕ) (α : ℝ) (ξ : ℕ → ℂ) : Fiber n →L[ℂ] Fiber n :=
  Matrix.toEuclideanCLM (n := Fin n ⊕ Fin n) (𝕜 := ℂ) (blockCalc n α ξ)

theorem norm_fiberOp (n : ℕ) (α : ℝ) (ξ : ℕ → ℂ) : ‖fiberOp n α ξ‖ = ‖blockCalc n α ξ‖ :=
  Matrix.l2_opNorm_toEuclideanCLM _

theorem fiberOp_mul (n : ℕ) (α : ℝ) (ξ η : ℕ → ℂ) :
    fiberOp n α ξ * fiberOp n α η = fiberOp n α (fun k => ξ k * η k) := by
  rw [fiberOp, fiberOp, ← map_mul, blockCalc_mul, fiberOp]

theorem fiberOp_one (n : ℕ) (α : ℝ) : fiberOp n α (fun _ => 1) = 1 := by
  rw [fiberOp, blockCalc_one, map_one]

theorem fiberOp_congr (n : ℕ) (α : ℝ) {ξ η : ℕ → ℂ} (h : ∀ k < 2 * n, ξ k = η k) :
    fiberOp n α ξ = fiberOp n α η := by rw [fiberOp, blockCalc_congr n α h, fiberOp]

/-- The spectral projections on a fibre. -/
noncomputable def fiberProj (n : ℕ) (α : ℝ) (k : ℕ) : Fiber n →L[ℂ] Fiber n :=
  fiberOp n α (fun l => if l = k then 1 else 0)

theorem fiberOp_eq_sum (n : ℕ) (α : ℝ) (ξ : ℕ → ℂ) :
    fiberOp n α ξ = ∑ k ∈ range (2 * n), ξ k • fiberProj n α k := by
  rw [fiberOp, blockCalc_eq_sum, map_sum]
  exact sum_congr rfl fun k _ => by rw [map_smul]; rfl

theorem fiberOp_fiberProj (n : ℕ) (α : ℝ) (ξ : ℕ → ℂ) (k : ℕ) (a : Fiber n) :
    fiberOp n α ξ (fiberProj n α k a) = ξ k • fiberProj n α k a := by
  have h : fiberOp n α ξ * fiberProj n α k = ξ k • fiberProj n α k := by
    rw [fiberProj, fiberOp, fiberOp, ← map_mul, ← map_smul]
    congr 1
    exact blockCalc_mul_eigProj n α ξ k
  exact congrArg (fun T : Fiber n →L[ℂ] Fiber n => T a) h

theorem sum_fiberProj (n : ℕ) (α : ℝ) (a : Fiber n) :
    ∑ k ∈ range (2 * n), fiberProj n α k a = a := by
  have h := fiberOp_eq_sum n α (fun _ => 1)
  rw [fiberOp_one] at h
  have h2 := congrArg (fun T : Fiber n →L[ℂ] Fiber n => T a) h
  simpa using h2.symm

/-- Continuity of the calculus in the eigenvalue sequence. -/
theorem tendsto_fiberOp {β : Type*} {l : Filter β} (n : ℕ) (α : ℝ) {ξ : β → ℕ → ℂ} {η : ℕ → ℂ}
    (h : ∀ k, Tendsto (fun t => ξ t k) l (𝓝 (η k))) :
    Tendsto (fun t => fiberOp n α (ξ t)) l (𝓝 (fiberOp n α η)) := by
  simp only [fiberOp_eq_sum]
  exact tendsto_finsetSum _ fun k _ => (h k).smul_const _

/-- Norm convergence of operators gives convergence of the images of a fixed vector. -/
theorem tendsto_map_apply {X Y Z β : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {l : Filter β} {F : β → X →L[ℂ] Y} {G : X →L[ℂ] Y} (h : Tendsto F l (𝓝 G))
    (L : Y →L[ℂ] Z) (a : X) : Tendsto (fun t => L (F t a)) l (𝓝 (L (G a))) :=
  (L.continuous.tendsto _).comp
    (((ContinuousLinearMap.apply ℂ Y a).continuous.tendsto G).comp h)

theorem exp_smul_fiberOp (n : ℕ) (α : ℝ) (c : ℂ) (ξ : ℕ → ℂ) :
    NormedSpace.exp (c • fiberOp n α ξ) = fiberOp n α (fun k => Complex.exp (c * ξ k)) := by
  have hc : Continuous (Matrix.toEuclideanCLM (n := Fin n ⊕ Fin n) (𝕜 := ℂ)) :=
    (AddMonoidHomClass.isometry_of_norm _ fun A => Matrix.l2_opNorm_toEuclideanCLM A).continuous
  rw [fiberOp, ← map_smul, fiberOp, ← exp_smul_blockCalc]
  refine (NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ)
    (Matrix.toEuclideanCLM (n := Fin n ⊕ Fin n) (𝕜 := ℂ)) hc _ ?_).symm
  rw [NormedSpace.expSeries_radius_eq_top]
  exact edist_lt_top _ _

/-- The value at time `π` of the inverse semigroup on a fibre, bounded from below. -/
theorem le_norm_fiberOp_pi (m : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Real.exp (-Real.pi) * (((m : ℝ) + 2) / 2) ^ α
      ≤ ‖fiberOp (m + 1) α (fun k => Complex.exp (Real.pi * mu k))‖ := by
  rw [norm_fiberOp, ← exp_smul_blockCalc]
  exact le_norm_exp_pi_genInv m h0 h1

/-- The lower bounds at time `π` are unbounded in the block index. -/
theorem exists_large_fiber {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (K : ℝ) :
    ∃ m : ℕ, K < ‖fiberOp (m + 1) α (fun k => Complex.exp (Real.pi * mu k))‖ := by
  have hp := Real.exp_pos (-Real.pi)
  have t1 : Tendsto (fun m : ℕ => ((m : ℝ) + 2) / 2) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have t2 := ((tendsto_rpow_atTop h0).comp t1).const_mul_atTop hp
  obtain ⟨m, hm⟩ := (t2.eventually_gt_atTop K).exists
  exact ⟨m, lt_of_lt_of_le hm (le_norm_fiberOp_pi m h0 h1)⟩

/-- The semigroup bound on a fibre. -/
theorem norm_fiberOp_exp_le (n : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖fiberOp n α (fun k => Complex.exp (t * ev k))‖
      ≤ (1 + 8 * (α / (1 - α))) * Real.exp (-(1 / (y (2 * n + 1) : ℝ) * t)) := by
  rw [norm_fiberOp, ← exp_smul_blockCalc]
  exact norm_exp_gen_le n h0 h1 ht

theorem bound_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 0 < 1 + 8 * (α / (1 - α)) := by
  have : 0 < α / (1 - α) := div_pos h0 (by linarith)
  linarith

end HilbertInverseGenerator
