import HilbertInverseGenerator.Variation

/-!
# The finite-dimensional blocks with separated constants

`gen n α` is the `2n × 2n` matrix with eigenvalues `ev 0, …, ev (2n-1)` in the block basis and
`genInv n α` is its inverse.
-/

namespace HilbertInverseGenerator

open Finset Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

/-- The block `A_n`. -/
noncomputable def gen (n : ℕ) (α : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  blockCalc n α ev

/-- The inverse of the block `A_n`. -/
noncomputable def genInv (n : ℕ) (α : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  blockCalc n α mu

theorem gen_mul_genInv (n : ℕ) (α : ℝ) : gen n α * genInv n α = 1 := by
  rw [gen, genInv, blockCalc_mul, ← blockCalc_one n α]
  exact blockCalc_congr n α fun k _ => ev_mul_mu k

theorem genInv_mul_gen (n : ℕ) (α : ℝ) : genInv n α * gen n α = 1 :=
  mul_eq_one_comm.1 (gen_mul_genInv n α)

theorem genInv_eq_inv (n : ℕ) (α : ℝ) : genInv n α = (gen n α)⁻¹ :=
  (Matrix.inv_eq_right_inv (gen_mul_genInv n α)).symm

theorem exp_smul_blockCalc (n : ℕ) (α : ℝ) (c : ℂ) (ξ : ℕ → ℂ) :
    NormedSpace.exp (c • blockCalc n α ξ) = blockCalc n α (fun k => Complex.exp (c * ξ k)) := by
  rw [blockCalc_smul, exp_blockCalc]

/-- **Semigroup bound** with `C₁ = 8 = 2 · 4`. -/
theorem norm_exp_gen_le (n : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((t : ℂ) • gen n α)‖
      ≤ (1 + 8 * (α / (1 - α))) * Real.exp (-(1 / (y (2 * n + 1) : ℝ) * t)) := by
  set ω : ℝ := 1 / (y (2 * n + 1) : ℝ) with hω
  have e : NormedSpace.exp ((t : ℂ) • gen n α)
      = ((Real.exp (-(ω * t)) : ℝ) : ℂ) • blockCalc n α (shiftedExp n t) := by
    rw [gen, exp_smul_blockCalc, blockCalc_smul]
    refine blockCalc_congr n α fun k _ => ?_
    rw [shiftedExp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [← hω]; push_cast; ring
  have hb := norm_blockCalc_le n h0 h1 (shiftedExp n t) zero_le_one
    (fun k hk => by rw [norm_shiftedExp]; exact modulus_le_one hk ht)
  have hv := variation_shiftedExp_le n ht
  have hρ : 0 < α / (1 - α) := div_pos h0 (by linarith)
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  refine mul_le_mul_of_nonneg_right (hb.trans ?_) (Real.exp_pos _).le
  nlinarith

theorem norm_gen_le (n : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ‖gen n α‖ ≤ 1 + α / (1 - α) := by
  have hb := norm_blockCalc_le n h0 h1 ev zero_le_one (fun k _ => norm_ev_le_one k)
  have hv := variation_ev_le (2 * n - 1)
  have hρ : 0 < α / (1 - α) := div_pos h0 (by linarith)
  refine hb.trans ?_
  nlinarith

theorem norm_mu_le_sqrt {n k : ℕ} (hk : k < 2 * n) : ‖mu k‖ ≤ Real.sqrt (y (2 * n + 1)) := by
  apply Real.le_sqrt_of_sq_le
  rw [norm_mu_sq]
  exact y_mono (by omega)

theorem norm_genInv_le (n : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ‖genInv n α‖ ≤ Real.sqrt (y (2 * n + 1)) * (1 + 2 * (α / (1 - α))) := by
  have hb := norm_blockCalc_le n h0 h1 mu (Real.sqrt_nonneg (y (2 * n + 1)))
    (fun k hk => norm_mu_le_sqrt hk)
  have hv : variation mu (2 * n - 1) ≤ Real.sqrt (y (2 * n + 1)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [variation]
    rw [variation_mu, show 2 * n - 1 + 1 = 2 * n by omega]
    have a : (y (2 * n) : ℝ) ≤ Real.sqrt (y (2 * n + 1)) := by
      apply Real.le_sqrt_of_sq_le
      rw [y_succ]; linarith
    linarith [y_pos 1]
  have hρ : 0 < α / (1 - α) := div_pos h0 (by linarith)
  refine hb.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hv hρ.le]

/-- The spectrum of a matrix in the block calculus. -/
theorem spectrum_blockCalc_subset (n : ℕ) (α : ℝ) (ξ : ℕ → ℂ) :
    spectrum ℂ (blockCalc n α ξ) ⊆ {z | ∃ k < 2 * n, z = ξ k} := by
  intro z hz
  by_contra hne
  simp only [Set.mem_ofPred_eq, not_exists, not_and] at hne
  apply hz
  have e : algebraMap ℂ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) z - blockCalc n α ξ
      = blockCalc n α (fun k => z - ξ k) := by
    rw [Algebra.algebraMap_eq_smul_one, ← blockCalc_one n α, blockCalc_smul, sub_eq_iff_eq_add,
      blockCalc_add]
    exact blockCalc_congr n α fun k _ => by ring
  rw [spectrum.mem_resolventSet_iff, e]
  have hm : blockCalc n α (fun k => z - ξ k) * blockCalc n α (fun k => (z - ξ k)⁻¹) = 1 := by
    rw [blockCalc_mul, ← blockCalc_one n α]
    exact blockCalc_congr n α fun k hk => mul_inv_cancel₀ (sub_ne_zero.2 (hne k hk))
  exact IsUnit.of_mul_eq_one _ hm

theorem spectrum_gen_subset (n : ℕ) (α : ℝ) :
    spectrum ℂ (gen n α) ⊆ {z | z.re ≤ -(1 / (y (2 * n + 1) : ℝ)) ∧
      1 / Real.sqrt (y (2 * n + 1)) ≤ ‖z‖} := by
  intro z hz
  obtain ⟨k, hk, rfl⟩ := spectrum_blockCalc_subset n α ev hz
  refine ⟨?_, ?_⟩
  · rw [ev_re]
    exact neg_le_neg (one_div_le_one_div_of_le (y_pos _) (y_mono (by omega)))
  · rw [ev, norm_inv, ← one_div]
    exact one_div_le_one_div_of_le (norm_pos_iff.2 (mu_ne_zero k)) (norm_mu_le_sqrt hk)

/-! ### The value at `t = π` -/

theorem exp_pi_mu (k : ℕ) :
    Complex.exp ((Real.pi : ℂ) * mu k) = ((Real.exp (-Real.pi) : ℝ) : ℂ) * (-1) ^ y (k + 1) := by
  have : (Real.pi : ℂ) * mu k = ((-Real.pi : ℝ) : ℂ) + (y (k + 1) : ℂ) * (Real.pi * Complex.I) := by
    simp only [mu]; push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, Complex.ofReal_exp]

theorem y_parity (j : ℕ) : Odd (y (2 * j)) ∧ Even (y (2 * j + 1)) := by
  induction j with
  | zero => exact ⟨by decide, by decide⟩
  | succ j ih =>
    have a : Odd (y (2 * j + 1 + 1)) := by
      simp only [y]; exact (ih.2.pow_of_ne_zero two_ne_zero).add_one
    refine ⟨a, ?_⟩
    have b : Even (y (2 * j + 1 + 1) ^ 2 + 1) := (a.pow).add_one
    exact b

/-- The exponential of the inverse block at time `π`. -/
theorem exp_pi_genInv (n : ℕ) (α : ℝ) :
    NormedSpace.exp ((Real.pi : ℂ) • genInv n α)
      = ((Real.exp (-Real.pi) : ℝ) : ℂ) • fromBlocks 0 (toep n α) (toep n (-α)) 0 := by
  have e : NormedSpace.exp ((Real.pi : ℂ) • genInv n α)
      = ((Real.exp (-Real.pi) : ℝ) : ℂ) • blockCalc n α (fun k => (-1) ^ y (k + 1)) := by
    rw [genInv, exp_smul_blockCalc, blockCalc_smul]
    exact blockCalc_congr n α fun k _ => exp_pi_mu k
  have ev1 : ∀ j : ℕ, ((-1 : ℂ)) ^ y (2 * j + 1) = 1 := fun j => (y_parity j).2.neg_one_pow
  have od1 : ∀ j : ℕ, ((-1 : ℂ)) ^ y (2 * j + 1 + 1) = -1 :=
    fun j => (y_parity (j + 1)).1.neg_one_pow
  rw [e, blockCalc_eq_fromBlocks]
  simp only [ev1, od1]
  norm_num
  rw [toep_mul, toep_mul, add_halves, ← neg_add, add_halves]
  exact ⟨rfl, rfl⟩

/-! ### Growth of the Toeplitz powers -/

theorem coef_growth {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (m : ℕ) :
    ((m : ℝ) + 1) * (((m : ℝ) + 2) / 2) ^ α ≤ coef (1 + (1 + α)) m := by
  induction m with
  | zero => simp [coef]
  | succ m ih =>
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hs := coef_succ (1 + (1 + α)) m
    have p1 : (0 : ℝ) < m + 1 := by positivity
    have p2 : (0 : ℝ) < m + 2 := by positivity
    have e : (((m : ℝ) + 3) / 2) = ((m : ℝ) + 2) / 2 * (1 + 1 / (m + 2)) := by field_simp; ring
    have bern := _root_.rpow_one_add_le_one_add_mul_self (s := 1 / ((m : ℝ) + 2)) (p := α)
      (by have : 0 < 1 / ((m : ℝ) + 2) := by positivity
          linarith) h0.le h1.le
    have hpow : (((m : ℝ) + 3) / 2) ^ α ≤ ((m + 2) / 2 : ℝ) ^ α * (1 + α * (1 / (m + 2))) := by
      rw [e, Real.mul_rpow (by positivity) (by positivity)]
      gcongr
    have hr : 0 ≤ ((m + 2) / 2 : ℝ) ^ α := by positivity
    push_cast
    rw [show (m : ℝ) + 1 + 1 = m + 2 by ring, show (m : ℝ) + 1 + 2 = m + 3 by ring]
    refine (mul_le_mul_of_nonneg_left hpow p2.le).trans ?_
    have e3 : ((m : ℝ) + 2) * (((m + 2) / 2 : ℝ) ^ α * (1 + α * (1 / (m + 2))))
        = (m + 2 + α) * ((m + 2) / 2 : ℝ) ^ α := by field_simp
    rw [e3]
    refine le_of_mul_le_mul_left ?_ p1
    rw [hs]
    have := mul_le_mul_of_nonneg_left ih (show 0 ≤ (m : ℝ) + 2 + α by linarith)
    calc _ = (m + 2 + α) * ((m + 1) * ((m + 2) / 2 : ℝ) ^ α) := by ring
      _ ≤ _ := this
      _ = _ := by ring

theorem sum_toep_entries (m : ℕ) (α : ℝ) :
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), toep (m + 1) α i j
      = ((coef (1 + (1 + α)) m : ℝ) : ℂ) := by
  have row : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), toep (m + 1) α i j
      = ((coef (1 + α) i : ℝ) : ℂ) := by
    intro i
    simp only [toep_apply]
    rw [Fin.sum_univ_eq_sum_range
      (fun j => if j ≤ (i : ℕ) then ((coef α (i - j) : ℝ) : ℂ) else 0) (m + 1),
      ← sum_subset (show range ((i : ℕ) + 1) ⊆ range (m + 1) from
        range_subset_range.2 (by have := i.isLt; omega)), ← sum_coef,
      ← sum_range_reflect (coef α) ((i : ℕ) + 1), Complex.ofReal_sum]
    · refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      rw [ite_eq_left (by omega), show (i : ℕ) + 1 - 1 - j = i - j by omega]
    · intro j _ hj
      rw [ite_eq_right (fun h => hj (mem_range.2 (by omega)))]
  simp only [row]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((coef (1 + α) i : ℝ) : ℂ)) (m + 1), ← Complex.ofReal_sum,
    sum_coef]

/-- Testing the norm of a corner block with the constant vectors. -/
theorem corner_sum_le {m : ℕ} (Y Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    ‖∑ i, ∑ j, Y i j‖ ≤ ((m : ℝ) + 1) * ‖fromBlocks 0 Y Z 0‖ := by
  have h := norm_mulVec_sq_le (fromBlocks 0 Y Z 0) le_rfl
    (Sum.elim (fun _ : Fin (m + 1) => (0 : ℂ)) (fun _ : Fin (m + 1) => (1 : ℂ)))
  rw [fromBlocks_mulVec, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec,
    add_zero, zero_add] at h
  have e : ∀ i, (Y *ᵥ fun _ => (1 : ℂ)) i = ∑ j, Y i j := fun i => by
    simp [Matrix.mulVec, dotProduct]
  simp only [e] at h
  have c : ∑ x : Fin (m + 1), ‖(1 : ℂ)‖ ^ 2 = (m : ℝ) + 1 := by simp
  have c0 : ∑ x : Fin (m + 1), ‖(0 : ℂ)‖ ^ 2 = 0 := by simp
  rw [c, c0, zero_add] at h
  have p : 0 ≤ ∑ i, ‖(Z *ᵥ fun _ : Fin (m + 1) => (0 : ℂ)) i‖ ^ 2 :=
    sum_nonneg fun _ _ => by positivity
  have cs : (∑ i, ‖∑ j, Y i j‖) ^ 2 ≤ ((m : ℝ) + 1) * ∑ i, ‖∑ j, Y i j‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (m + 1))))
      (f := fun i => ‖∑ j, Y i j‖)
    simpa using this
  have t : ‖∑ i, ∑ j, Y i j‖ ≤ ∑ i, ‖∑ j, Y i j‖ := norm_sum_le _ _
  refine t.trans (le_of_sq_le_sq ?_ (by positivity))
  calc _ ≤ ((m : ℝ) + 1) * ∑ i, ‖∑ j, Y i j‖ ^ 2 := cs
    _ ≤ ((m : ℝ) + 1) * (‖fromBlocks 0 Y Z 0‖ ^ 2 * (m + 1)) := by
        gcongr
        linarith
    _ = _ := by ring

/-- **Lower bound for the inverse semigroup at `t = π`**. -/
theorem le_norm_exp_pi_genInv (m : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Real.exp (-Real.pi) * (((m : ℝ) + 2) / 2) ^ α
      ≤ ‖NormedSpace.exp ((Real.pi : ℂ) • genInv (m + 1) α)‖ := by
  rw [exp_pi_genInv, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h := corner_sum_le (toep (m + 1) α) (toep (m + 1) (-α))
  rw [sum_toep_entries, Complex.norm_real, Real.norm_eq_abs] at h
  have g := coef_growth h0 h1 m
  have p : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  exact le_of_mul_le_mul_left (g.trans ((le_abs_self _).trans h)) p

theorem coef_upper {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (m : ℕ) :
    coef (1 + α) m ≤ 2 * ((m : ℝ) + 1) ^ α := by
  have key : ∀ m : ℕ, coef (1 + α) (m + 1) ≤ (1 + α) * ((m : ℝ) + 1) ^ α := by
    intro m
    induction m with
    | zero => simp [coef]
    | succ m ih =>
      have hs := coef_succ (1 + α) (m + 1)
      have p1 : (0 : ℝ) < m + 1 := by positivity
      have p2 : (0 : ℝ) < m + 2 := by positivity
      have bern := _root_.rpow_one_add_le_one_add_mul_self (s := -(1 / ((m : ℝ) + 2))) (p := α)
        (by have : 1 / ((m : ℝ) + 2) ≤ 1 := by
              rw [div_le_one p2]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
            linarith) h0.le h1.le
      have e : ((m : ℝ) + 1) = (m + 2) * (1 + -(1 / ((m : ℝ) + 2))) := by field_simp; ring
      have hpow : ((m : ℝ) + 1) ^ α ≤ ((m : ℝ) + 2) ^ α * (1 + α * -(1 / ((m : ℝ) + 2))) := by
        conv_lhs => rw [e]
        rw [Real.mul_rpow p2.le (by
          have : 1 / ((m : ℝ) + 2) ≤ 1 := by
            rw [div_le_one p2]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
          linarith)]
        gcongr
      have hr : 0 ≤ ((m : ℝ) + 2) ^ α := by positivity
      push_cast at hs ⊢
      rw [show (m : ℝ) + 1 + 1 = m + 2 by ring] at hs ⊢
      refine le_of_mul_le_mul_left ?_ p2
      rw [hs]
      have q : 0 ≤ 1 + α + ((m : ℝ) + 1) := by positivity
      calc _ ≤ (1 + α + ((m : ℝ) + 1)) * ((1 + α) * (((m : ℝ) + 2) ^ α
              * (1 + α * -(1 / ((m : ℝ) + 2))))) := by
            refine mul_le_mul_of_nonneg_left (ih.trans ?_) q
            gcongr
        _ = (1 + α) * ((m : ℝ) + 2) ^ α * (((m : ℝ) + 2) - α ^ 2 / (m + 2)) := by
            field_simp; ring
        _ ≤ (1 + α) * ((m : ℝ) + 2) ^ α * ((m : ℝ) + 2) := by
            gcongr
            have : 0 ≤ α ^ 2 / ((m : ℝ) + 2) := by positivity
            linarith
        _ = _ := by ring
  cases m with
  | zero => simp [coef]
  | succ m =>
    have a : ((m : ℝ) + 1) ^ α ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ α := by
      apply Real.rpow_le_rpow (by positivity) _ h0.le
      push_cast; linarith
    have b : 0 ≤ ((m : ℝ) + 1) ^ α := by positivity
    calc _ ≤ _ := key m
      _ ≤ 2 * ((m : ℝ) + 1) ^ α := by gcongr; linarith
      _ ≤ _ := by gcongr

/-- Row and column sums bound the norm of a Toeplitz matrix. -/
theorem norm_toep_le_sum (m : ℕ) (θ : ℝ) :
    ‖toep (m + 1) θ‖ ≤ ∑ r ∈ range (m + 1), |coef θ r| := by
  have hc : 0 ≤ ∑ r ∈ range (m + 1), |coef θ r| := sum_nonneg fun _ _ => abs_nonneg _
  have ent : ∀ i j : Fin (m + 1), ‖toep (m + 1) θ i j‖
      = if (j : ℕ) ≤ i then |coef θ (i - j)| else 0 := by
    intro i j
    rw [toep_apply]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]
    · simp
  refine schur_test _ hc (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) (fun _ => one_pos)
    (fun i => ?_) fun j => ?_
  · simp only [mul_one, ent]
    have hi := i.isLt
    rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ (i : ℕ) then |coef θ (i - j)| else 0) (m + 1),
      ← sum_subset (show range ((i : ℕ) + 1) ⊆ range (m + 1) from range_subset_range.2 (by omega))]
    · calc _ = ∑ r ∈ range ((i : ℕ) + 1), |coef θ r| := by
            rw [← sum_range_reflect (fun r => |coef θ r|)]
            refine sum_congr rfl fun j hj => ?_
            have := mem_range.1 hj
            rw [ite_eq_left (by omega), show (i : ℕ) + 1 - 1 - j = i - j by omega]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
            fun _ _ _ => abs_nonneg _
    · intro j _ hj
      rw [ite_eq_right (fun h => hj (mem_range.2 (by omega)))]
  · simp only [mul_one, ent]
    have hj := j.isLt
    rw [Fin.sum_univ_eq_sum_range (fun i => if (j : ℕ) ≤ i then |coef θ (i - j)| else 0) (m + 1)]
    have hsub : Ico (j : ℕ) (m + 1) ⊆ range (m + 1) := fun i hi => mem_range.2 (mem_Ico.1 hi).2
    rw [← sum_subset hsub, sum_Ico_eq_sum_range]
    · calc _ = ∑ r ∈ range (m + 1 - j), |coef θ r| := by
            refine sum_congr rfl fun r _ => ?_
            rw [ite_eq_left (by omega), show (j : ℕ) + r - j = r by omega]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
            fun _ _ _ => abs_nonneg _
    · intro i hi hi'
      have h3 := mem_range.1 hi
      rw [ite_eq_right (fun h => hi' (mem_Ico.2 ⟨h, h3⟩))]

theorem sum_abs_coef_neg_le {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (m : ℕ) :
    ∑ r ∈ range (m + 1), |coef (-α) r| ≤ 2 := by
  have np : ∀ r : ℕ, coef (-α) (r + 1) ≤ 0 := by
    intro r
    have a := coef_shift (-α) r
    have b := coef_pos (show 0 < 1 + -α by linarith) r
    have c : (0 : ℝ) < r + 1 := by positivity
    by_contra hh
    have := mul_pos c (lt_of_not_ge hh)
    nlinarith [mul_pos h0 b]
  have s := sum_coef (-α) m
  have p := coef_pos (show 0 < 1 + -α by linarith) m
  rw [sum_range_succ'] at s ⊢
  have e : ∑ r ∈ range m, |coef (-α) (r + 1)| = -∑ r ∈ range m, coef (-α) (r + 1) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun r _ => abs_of_nonpos (np r)
  rw [e]
  simp only [coef_zero, abs_one] at s ⊢
  linarith

theorem norm_exp_pi_genInv_le (m : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ‖NormedSpace.exp ((Real.pi : ℂ) • genInv (m + 1) α)‖
      ≤ 2 * Real.exp (-Real.pi) * ((m : ℝ) + 1) ^ α := by
  rw [exp_pi_genInv, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have one : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ α :=
    Real.one_le_rpow (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]) h0.le
  have a : ‖toep (m + 1) α‖ ≤ 2 * ((m : ℝ) + 1) ^ α := by
    refine (norm_toep_le_sum m α).trans ?_
    rw [sum_congr rfl fun r _ => abs_of_pos (coef_pos h0 r), sum_coef]
    exact coef_upper h0 h1 m
  have b : ‖toep (m + 1) (-α)‖ ≤ 2 * ((m : ℝ) + 1) ^ α :=
    (norm_toep_le_sum m (-α)).trans ((sum_abs_coef_neg_le h0 h1 m).trans (by linarith))
  have := mul_le_mul_of_nonneg_left (norm_fromBlocks_anti_le _ _ a b) (Real.exp_pos (-Real.pi)).le
  linarith

/-- **The finite-dimensional theorem with separated constants** `C₁ = 8` and `C₂ = 2 e^π`. -/
theorem decoupled_finite_blocks {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    gen n α * genInv n α = 1 ∧ genInv n α * gen n α = 1 ∧
    ‖gen n α‖ ≤ 1 + α / (1 - α) ∧
    ‖genInv n α‖ ≤ Real.sqrt (y (2 * n + 1)) * (1 + 2 * (α / (1 - α))) ∧
    (∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • gen n α)‖
      ≤ (1 + 8 * (α / (1 - α))) * Real.exp (-(1 / (y (2 * n + 1) : ℝ) * t))) ∧
    (2 * Real.exp Real.pi)⁻¹ * (n : ℝ) ^ α
      ≤ ‖NormedSpace.exp ((Real.pi : ℂ) • genInv n α)‖ ∧
    ‖NormedSpace.exp ((Real.pi : ℂ) • genInv n α)‖ ≤ (n : ℝ) ^ α := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  refine ⟨gen_mul_genInv _ _, genInv_mul_gen _ _, norm_gen_le _ h0 h1, norm_genInv_le _ h0 h1,
    fun t ht => norm_exp_gen_le _ h0 h1 ht, ?_, ?_⟩
  · refine le_trans ?_ (le_norm_exp_pi_genInv m h0 h1)
    have a : ((m : ℝ) + 1) ^ α ≤ 2 * (((m : ℝ) + 2) / 2) ^ α := by
      calc ((m : ℝ) + 1) ^ α ≤ (2 * (((m : ℝ) + 2) / 2)) ^ α :=
            Real.rpow_le_rpow (by positivity) (by linarith) h0.le
        _ = 2 ^ α * (((m : ℝ) + 2) / 2) ^ α := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ _ := by
            gcongr
            calc (2 : ℝ) ^ α ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
              _ = 2 := by norm_num
    rw [mul_inv, ← Real.exp_neg]
    push_cast
    have := mul_le_mul_of_nonneg_left a (Real.exp_pos (-Real.pi)).le
    linarith
  · refine (norm_exp_pi_genInv_le m h0 h1).trans ?_
    have e : 2 * Real.exp (-Real.pi) ≤ 1 := by
      have : Real.exp (-Real.pi) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num)
          (by linarith [Real.add_one_le_exp Real.pi, Real.pi_gt_three])
      linarith
    push_cast
    exact mul_le_of_le_one_left (by positivity) e

/-- The constant `C₂ = e^π` is not admissible: the lower bound `e^{-π} n^α` fails for `n = 2`,
`α = 9/10`. -/
theorem exp_pi_constant_fails :
    ‖NormedSpace.exp ((Real.pi : ℂ) • genInv 2 (9 / 10))‖
      < Real.exp (-Real.pi) * (2 : ℝ) ^ (9 / 10 : ℝ) := by
  rw [exp_pi_genInv, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  have b : ∀ θ : ℝ, |θ| ≤ 9 / 10 → ‖toep 2 θ‖ ≤ 1.55 := by
    intro θ hθ
    have hsq : θ ^ 2 ≤ 81 / 100 := by nlinarith [abs_nonneg θ, sq_abs θ]
    refine l2_norm_le_of_sq _ (by norm_num) fun x => ?_
    have e0 : (toep 2 θ *ᵥ x) 0 = x 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, toep_apply, coef]
    have e1 : (toep 2 θ *ᵥ x) 1 = θ * x 0 + x 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, toep_apply, coef]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, e0, e1]
    have tri : ‖(θ : ℂ) * x 0 + x 1‖ ≤ 9 / 10 * ‖x 0‖ + ‖x 1‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
    have sq : ‖(θ : ℂ) * x 0 + x 1‖ ^ 2 ≤ (9 / 10 * ‖x 0‖ + ‖x 1‖) ^ 2 := by gcongr
    nlinarith [sq_nonneg (‖x 0‖ - 1.519 * ‖x 1‖), sq_nonneg (‖x 1‖)]
  have hn : ‖fromBlocks 0 (toep 2 (9 / 10)) (toep 2 (-(9 / 10))) 0‖ ≤ 1.55 :=
    norm_fromBlocks_anti_le _ _ (b _ (by rw [abs_of_pos] <;> norm_num))
      (b _ (by rw [abs_neg, abs_of_pos] <;> norm_num))
  refine lt_of_le_of_lt hn ?_
  -- `1.55 < 2^(9/10)` because `1.55^10 < 2^9`
  have h : (1.55 : ℝ) = ((1.55 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : (2 : ℝ) ^ (9 / 10 : ℝ) = ((2 : ℝ) ^ (9 : ℕ)) ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h, h2]
  exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)

/-- The doubly exponential decay rate. -/
theorem y_upper (n : ℕ) : 4 * (y (2 * n + 3) : ℝ) + 16 ≤ Real.exp (Real.exp (2 * n + 2)) := by
  induction n with
  | zero =>
    have e1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have e2 : (7 : ℝ) ≤ Real.exp 2 := by
      calc (7 : ℝ) ≤ 2.7 ^ 2 := by norm_num
        _ ≤ Real.exp 1 ^ 2 := by gcongr
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have y3 : (y (2 * 0 + 3) : ℝ) = 26 := by norm_num [y]
    rw [y3]
    calc (4 * 26 + 16 : ℝ) ≤ 2.7 ^ 7 := by norm_num
      _ ≤ Real.exp 1 ^ 7 := by gcongr
      _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := by
        apply Real.exp_le_exp.2
        simpa using e2
  | succ n ih =>
    set Y : ℝ := (y (2 * n + 3) : ℝ) with hY
    set Z := Real.exp (Real.exp (2 * n + 2)) with hZ
    have hYp : 0 < Y := y_pos _
    have e : (y (2 * (n + 1) + 3) : ℝ) = (Y ^ 2 + 1) ^ 2 + 1 := by
      rw [show 2 * (n + 1) + 3 = (2 * n + 3) + 1 + 1 by ring, y_succ, y_succ]
    have e2 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ Real.exp 1 ^ 2 := by apply pow_le_pow_left₀ (by norm_num); linarith
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have step : Z ^ 4 ≤ Real.exp (Real.exp (2 * ((n + 1 : ℕ) : ℝ) + 2)) := by
      rw [hZ, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      rw [show 2 * ((n + 1 : ℕ) : ℝ) + 2 = 2 + (2 * n + 2) by push_cast; ring,
        Real.exp_add 2]
      push_cast
      gcongr
    rw [e]
    refine le_trans ?_ step
    have : (4 * Y + 16) ^ 4 ≤ Z ^ 4 := by gcongr
    refine le_trans ?_ this
    nlinarith [pow_pos hYp 2, pow_pos hYp 3, pow_pos hYp 4]

end HilbertInverseGenerator
