import HilbertInverseGenerator.PrefixBound

/-!
# The functional calculus of the block basis

For `T = toep n (α/2)` and `T' = toep n (-α/2)` the matrix `Δ ξ` is diagonal, with eigenvalue
sequence `ξ 0, ξ 1, …, ξ (2n-1)`, in the basis whose vectors are the normalised columns of
`[[T, T], [T', -T']]`, taken alternately from the two halves.
-/

namespace HilbertInverseGenerator

open Finset Matrix
open scoped Matrix.Norms.L2Operator

/-- Position of a coordinate in the alternating enumeration of the block basis. -/
def pos {n : ℕ} : Fin n ⊕ Fin n → ℕ
  | Sum.inl j => 2 * j
  | Sum.inr j => 2 * j + 1

theorem pos_lt {n : ℕ} (i : Fin n ⊕ Fin n) : pos i < 2 * n := by
  rcases i with j | j <;> have := j.isLt <;> simp only [pos] <;> omega

/-- The basis matrix (without the normalising factor `1/√2`). -/
noncomputable def basisMat (n : ℕ) (α : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  fromBlocks (toep n (α / 2)) (toep n (α / 2)) (toep n (-(α / 2))) (-toep n (-(α / 2)))

/-- The inverse of `basisMat`. -/
noncomputable def basisInv (n : ℕ) (α : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  (1 / 2 : ℂ) • fromBlocks (toep n (-(α / 2))) (toep n (α / 2)) (toep n (-(α / 2)))
    (-toep n (α / 2))

theorem toep_mul_neg (n : ℕ) (θ : ℝ) : toep n θ * toep n (-θ) = 1 := by
  rw [toep_mul, add_neg_cancel, toep_zero]

theorem toep_neg_mul (n : ℕ) (θ : ℝ) : toep n (-θ) * toep n θ = 1 := by
  rw [toep_mul, neg_add_cancel, toep_zero]

theorem basisMat_mul_basisInv (n : ℕ) (α : ℝ) : basisMat n α * basisInv n α = 1 := by
  rw [basisMat, basisInv, Matrix.mul_smul, fromBlocks_multiply, ← fromBlocks_one]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, toep_mul_neg, toep_neg_mul,
    add_neg_cancel, fromBlocks_smul, smul_zero]
  congr 1 <;> · rw [← two_smul ℂ (1 : Matrix (Fin n) (Fin n) ℂ), smul_smul]; norm_num

theorem basisInv_mul_basisMat (n : ℕ) (α : ℝ) : basisInv n α * basisMat n α = 1 :=
  mul_eq_one_comm.1 (basisMat_mul_basisInv n α)

/-- The matrix with eigenvalue sequence `ξ` in the block basis. -/
noncomputable def blockCalc (n : ℕ) (α : ℝ) (ξ : ℕ → ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  basisMat n α * diagonal (fun i => ξ (pos i)) * basisInv n α

theorem blockCalc_mul (n : ℕ) (α : ℝ) (ξ η : ℕ → ℂ) :
    blockCalc n α ξ * blockCalc n α η = blockCalc n α (fun k => ξ k * η k) := by
  simp only [blockCalc]
  calc _ = basisMat n α * diagonal (fun i => ξ (pos i)) * (basisInv n α * basisMat n α)
        * diagonal (fun i => η (pos i)) * basisInv n α := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [basisInv_mul_basisMat, Matrix.mul_one, Matrix.mul_assoc (basisMat n α),
        diagonal_mul_diagonal]

theorem blockCalc_one (n : ℕ) (α : ℝ) : blockCalc n α (fun _ => 1) = 1 := by
  rw [blockCalc, Matrix.diagonal_one, Matrix.mul_one, basisMat_mul_basisInv]

theorem blockCalc_congr (n : ℕ) (α : ℝ) {ξ η : ℕ → ℂ} (h : ∀ k < 2 * n, ξ k = η k) :
    blockCalc n α ξ = blockCalc n α η := by
  have : (fun i : Fin n ⊕ Fin n => ξ (pos i)) = fun i => η (pos i) :=
    funext fun i => h _ (pos_lt i)
  rw [blockCalc, this, blockCalc]

/-- The spectral projections of the block basis. -/
noncomputable def eigProj (n : ℕ) (α : ℝ) (k : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  blockCalc n α (fun l => if l = k then 1 else 0)

theorem blockCalc_eq_sum (n : ℕ) (α : ℝ) (ξ : ℕ → ℂ) :
    blockCalc n α ξ = ∑ k ∈ range (2 * n), ξ k • eigProj n α k := by
  have h : diagonal (fun i : Fin n ⊕ Fin n => ξ (pos i))
      = ∑ k ∈ range (2 * n), ξ k • diagonal (fun i : Fin n ⊕ Fin n =>
        if pos i = k then (1 : ℂ) else 0) := by
    ext i j
    rw [Matrix.sum_apply]
    by_cases hij : i = j
    · subst hij
      simp [pos_lt i]
    · simp [hij]
  rw [blockCalc, h, Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun k _ => by
    rw [eigProj, blockCalc, Matrix.mul_smul, Matrix.smul_mul]

theorem blockCalc_smul (n : ℕ) (α : ℝ) (c : ℂ) (ξ : ℕ → ℂ) :
    c • blockCalc n α ξ = blockCalc n α (fun k => c * ξ k) := by
  simp only [blockCalc_eq_sum, Finset.smul_sum, smul_smul]

theorem blockCalc_add (n : ℕ) (α : ℝ) (ξ η : ℕ → ℂ) :
    blockCalc n α ξ + blockCalc n α η = blockCalc n α (fun k => ξ k + η k) := by
  simp only [blockCalc_eq_sum, ← sum_add_distrib, add_smul]

theorem blockCalc_mul_eigProj (n : ℕ) (α : ℝ) (ξ : ℕ → ℂ) (k : ℕ) :
    blockCalc n α ξ * eigProj n α k = ξ k • eigProj n α k := by
  rw [eigProj, blockCalc_mul, blockCalc_smul]
  refine blockCalc_congr n α fun l _ => ?_
  by_cases h : l = k
  · subst h; simp
  · simp [h]

/-- The matrix exponential in the block calculus. -/
theorem exp_blockCalc (n : ℕ) (α : ℝ) (ξ : ℕ → ℂ) :
    NormedSpace.exp (blockCalc n α ξ) = blockCalc n α (fun k => Complex.exp (ξ k)) := by
  let U : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ˣ :=
    ⟨basisMat n α, basisInv n α, basisMat_mul_basisInv n α, basisInv_mul_basisMat n α⟩
  have h := Matrix.exp_units_conj U (diagonal (fun i : Fin n ⊕ Fin n => ξ (pos i)))
  have e : NormedSpace.exp (diagonal (fun i : Fin n ⊕ Fin n => ξ (pos i)))
      = diagonal (fun i => Complex.exp (ξ (pos i))) := by
    rw [Matrix.exp_diagonal]
    congr 1
    funext i
    rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  rw [e] at h
  exact h

/-- The two-by-two block form of the calculus. -/
theorem blockCalc_eq_fromBlocks (n : ℕ) (α : ℝ) (ξ : ℕ → ℂ) :
    blockCalc n α ξ = fromBlocks
      (toep n (α / 2) * diagonal (fun j : Fin n => (ξ (2 * j) + ξ (2 * j + 1)) / 2)
        * toep n (-(α / 2)))
      (toep n (α / 2) * diagonal (fun j : Fin n => (ξ (2 * j) - ξ (2 * j + 1)) / 2)
        * toep n (α / 2))
      (toep n (-(α / 2)) * diagonal (fun j : Fin n => (ξ (2 * j) - ξ (2 * j + 1)) / 2)
        * toep n (-(α / 2)))
      (toep n (-(α / 2)) * diagonal (fun j : Fin n => (ξ (2 * j) + ξ (2 * j + 1)) / 2)
        * toep n (α / 2)) := by
  have hd : diagonal (fun i : Fin n ⊕ Fin n => ξ (pos i))
      = fromBlocks (diagonal fun j : Fin n => ξ (2 * j)) 0 0
        (diagonal fun j : Fin n => ξ (2 * j + 1)) := by
    rw [fromBlocks_diagonal]
    congr 1
    funext i
    rcases i with j | j <;> rfl
  have hs : diagonal (fun j : Fin n => (ξ (2 * j) + ξ (2 * j + 1)) / 2)
      = (1 / 2 : ℂ) • ((diagonal fun j : Fin n => ξ (2 * j))
        + diagonal fun j : Fin n => ξ (2 * j + 1)) := by
    rw [diagonal_add, ← diagonal_smul]
    congr 1; funext j; simp; ring
  have ht : diagonal (fun j : Fin n => (ξ (2 * j) - ξ (2 * j + 1)) / 2)
      = (1 / 2 : ℂ) • ((diagonal fun j : Fin n => ξ (2 * j))
        - diagonal fun j : Fin n => ξ (2 * j + 1)) := by
    rw [diagonal_sub, ← diagonal_smul]
    congr 1; funext j; simp; ring
  rw [hs, ht, blockCalc, hd, basisMat, basisInv, Matrix.mul_smul, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_smul]
  congr 1 <;>
  · simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul, sub_eq_add_neg]

/-! ### Norms of block matrices -/

theorem norm_mulVec_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) {c : ℝ}
    (h : ‖M‖ ≤ c) (x : ι → ℂ) : ∑ i, ‖(M *ᵥ x) i‖ ^ 2 ≤ c ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  have a := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 x)
  have b : ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ c * ‖WithLp.toLp 2 x‖ :=
    a.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have d := pow_le_pow_left₀ (norm_nonneg _) b 2
  rwa [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at d

theorem norm_fromBlocks_diag_le {n : ℕ} (X W : Matrix (Fin n) (Fin n) ℂ) {c : ℝ}
    (hX : ‖X‖ ≤ c) (hW : ‖W‖ ≤ c) : ‖fromBlocks X 0 0 W‖ ≤ c := by
  refine l2_norm_le_of_sq _ ((norm_nonneg _).trans hX) fun x => ?_
  rw [fromBlocks_mulVec, Fintype.sum_sum_type, Fintype.sum_sum_type, mul_add]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero, zero_add]
  exact add_le_add (norm_mulVec_sq_le X hX _) (norm_mulVec_sq_le W hW _)

theorem norm_fromBlocks_anti_le {n : ℕ} (Y Z : Matrix (Fin n) (Fin n) ℂ) {c : ℝ}
    (hY : ‖Y‖ ≤ c) (hZ : ‖Z‖ ≤ c) : ‖fromBlocks 0 Y Z 0‖ ≤ c := by
  refine l2_norm_le_of_sq _ ((norm_nonneg _).trans hY) fun x => ?_
  rw [fromBlocks_mulVec, Fintype.sum_sum_type, Fintype.sum_sum_type, mul_add]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero, zero_add]
  rw [add_comm (c ^ 2 * _)]
  exact add_le_add (norm_mulVec_sq_le Y hY _) (norm_mulVec_sq_le Z hZ _)

/-- The orthonormal comparison matrix. -/
theorem norm_orthonormal_part_le {n : ℕ} (ξ : ℕ → ℂ) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ k < 2 * n, ‖ξ k‖ ≤ m) :
    ‖fromBlocks (diagonal fun j : Fin n => (ξ (2 * j) + ξ (2 * j + 1)) / 2)
      (diagonal fun j : Fin n => (ξ (2 * j) - ξ (2 * j + 1)) / 2)
      (diagonal fun j : Fin n => (ξ (2 * j) - ξ (2 * j + 1)) / 2)
      (diagonal fun j : Fin n => (ξ (2 * j) + ξ (2 * j + 1)) / 2)‖ ≤ m := by
  refine l2_norm_le_of_sq _ hm fun x => ?_
  rw [fromBlocks_mulVec, Fintype.sum_sum_type, Fintype.sum_sum_type, ← sum_add_distrib,
    ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, mulVec_diagonal, Function.comp_apply]
  have hj := j.isLt
  set p := ξ (2 * j)
  set q := ξ (2 * j + 1)
  set a := x (Sum.inl j)
  set b := x (Sum.inr j)
  have hp : ‖p‖ ≤ m := h _ (by omega)
  have hq : ‖q‖ ≤ m := h _ (by omega)
  have par : ∀ z w : ℂ, ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 = 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
    intro z w
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have e1 : (p + q) / 2 * a + (p - q) / 2 * b = p * ((a + b) / 2) + q * ((a - b) / 2) := by ring
  have e2 : (p - q) / 2 * a + (p + q) / 2 * b = p * ((a + b) / 2) - q * ((a - b) / 2) := by ring
  rw [e1, e2, par, norm_mul, norm_mul, norm_div, norm_div, mul_pow, mul_pow, div_pow, div_pow]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have i1 : ‖p‖ ^ 2 ≤ m ^ 2 := by gcongr
  have i2 : ‖q‖ ^ 2 ≤ m ^ 2 := by gcongr
  have i3 : ‖p‖ ^ 2 * (‖a + b‖ ^ 2 / 2 ^ 2) ≤ m ^ 2 * (‖a + b‖ ^ 2 / 2 ^ 2) := by gcongr
  have i4 : ‖q‖ ^ 2 * (‖a - b‖ ^ 2 / 2 ^ 2) ≤ m ^ 2 * (‖a - b‖ ^ 2 / 2 ^ 2) := by gcongr
  have := par a b
  calc _ ≤ 2 * (m ^ 2 * (‖a + b‖ ^ 2 / 2 ^ 2) + m ^ 2 * (‖a - b‖ ^ 2 / 2 ^ 2)) := by linarith
    _ = m ^ 2 / 2 * (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) := by ring
    _ = _ := by rw [this]; ring

/-! ### The diagonal blocks -/

/-- Summation by parts for the conjugated diagonal matrices. -/
theorem norm_conj_diagonal_sub_le (n : ℕ) (s : ℕ → ℂ) {θ : ℝ} (h1 : -(1 / 2) < θ)
    (h2 : θ < 1 / 2) :
    ‖toep n θ * diagonal (fun j : Fin n => s j) * toep n (-θ) - diagonal (fun j : Fin n => s j)‖
      ≤ |Real.tan (Real.pi * θ)| * ∑ k ∈ range (n - 1), ‖s k - s (k + 1)‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : toep 0 θ * diagonal (fun j : Fin 0 => s j) * toep 0 (-θ)
        - diagonal (fun j : Fin 0 => s j) = 0 := Subsingleton.elim _ _
    rw [this]; simp
  have tel : ∀ m i : ℕ, i ≤ m →
      s i = s m + ∑ k ∈ range m, (s k - s (k + 1)) * (if i < k + 1 then 1 else 0) := by
    intro m
    induction m with
    | zero => intro i hi; obtain rfl : i = 0 := by omega
              simp
    | succ m ih =>
      intro i hi
      rcases Nat.lt_or_ge m i with h | h
      · obtain rfl : i = m + 1 := by omega
        rw [sum_eq_zero]
        · simp
        · intro k hk
          have := mem_range.1 hk
          rw [ite_eq_right (by omega), mul_zero]
      · rw [sum_range_succ, ite_eq_left (by omega)]
        have := ih i h
        linear_combination this
  have hdiag : diagonal (fun j : Fin n => s j) = s (n - 1) • (1 : Matrix (Fin n) (Fin n) ℂ)
      + ∑ k ∈ range (n - 1), (s k - s (k + 1)) • prefixProj n (k + 1) := by
    ext i j
    rw [Matrix.add_apply, Matrix.sum_apply]
    simp only [Matrix.smul_apply, prefixProj, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, mul_one]
      exact tel (n - 1) i (by have := i.isLt; omega)
    · simp [hij]
  have hsub : toep n θ * diagonal (fun j : Fin n => s j) * toep n (-θ)
      - diagonal (fun j : Fin n => s j)
      = ∑ k ∈ range (n - 1), (s k - s (k + 1)) •
        (toep n θ * prefixProj n (k + 1) * toep n (-θ) - prefixProj n (k + 1)) := by
    rw [hdiag]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      toep_mul_neg, Finset.mul_sum, Finset.sum_mul, smul_sub, sum_sub_distrib]
    abel
  rw [hsub, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (prefix_bound n (k + 1) h1 h2) (norm_nonneg _)

/-! ### The off-diagonal blocks -/

/-- Perturbation of a coordinate rank-one projection. -/
theorem norm_rankOne_sub_le {n : ℕ} (l : Fin n) (c r : Fin n → ℂ) (hc : c l = 1) (hr : r l = 1)
    {g : ℝ} (hg : 0 ≤ g) (hcg : ∑ i ∈ univ.erase l, ‖c i‖ ^ 2 ≤ g ^ 2)
    (hrg : ∑ j ∈ univ.erase l, ‖r j‖ ^ 2 ≤ g ^ 2) :
    ‖Matrix.of (fun i j => c i * r j - if i = l ∧ j = l then 1 else 0)‖ ≤ g + g ^ 2 := by
  refine l2_norm_le_of_sq _ (by positivity) fun x => ?_
  set S' := ∑ j ∈ univ.erase l, r j * x j with hS'
  have hS : ∑ j, r j * x j = x l + S' := by
    rw [← Finset.add_sum_erase _ _ (mem_univ l), hr, one_mul]
  have hy : ∀ i, (Matrix.of (fun i j => c i * r j - if i = l ∧ j = l then 1 else 0) *ᵥ x) i
      = c i * (x l + S') - if i = l then x l else 0 := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, sum_sub_distrib]
    rw [← hS, mul_sum]
    congr 1
    · exact sum_congr rfl fun j _ => by ring
    · by_cases h : i = l
      · simp [h]
      · simp [h]
  rw [← Finset.add_sum_erase _ _ (mem_univ l), hy l, hc, ite_eq_left rfl,
    ← Finset.add_sum_erase univ (fun i => ‖x i‖ ^ 2) (mem_univ l)]
  have hrest : ∑ i ∈ univ.erase l,
      ‖(Matrix.of (fun i j => c i * r j - if i = l ∧ j = l then 1 else 0) *ᵥ x) i‖ ^ 2
      ≤ g ^ 2 * ‖x l + S'‖ ^ 2 := by
    calc _ = ∑ i ∈ univ.erase l, ‖c i‖ ^ 2 * ‖x l + S'‖ ^ 2 := by
          refine sum_congr rfl fun i hi => ?_
          rw [hy i, ite_eq_right (ne_of_mem_erase hi), sub_zero, norm_mul, mul_pow]
      _ ≤ _ := by rw [← sum_mul]; gcongr
  set b2 := ∑ j ∈ univ.erase l, ‖x j‖ ^ 2 with hb2
  have hb0 : 0 ≤ b2 := sum_nonneg fun _ _ => by positivity
  have hS'b : ‖S'‖ ^ 2 ≤ g ^ 2 * b2 := by
    have a : ‖S'‖ ≤ ∑ j ∈ univ.erase l, ‖r j‖ * ‖x j‖ :=
      (norm_sum_le _ _).trans (le_of_eq (by simp))
    calc _ ≤ (∑ j ∈ univ.erase l, ‖r j‖ * ‖x j‖) ^ 2 := by gcongr
      _ ≤ (∑ j ∈ univ.erase l, ‖r j‖ ^ 2) * b2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ _ := by gcongr
  have e : 1 * (x l + S') - x l = S' := by ring
  rw [e]
  have tri : ‖x l + S'‖ ≤ ‖x l‖ + ‖S'‖ := norm_add_le _ _
  set A := ‖x l‖
  set s := ‖S'‖
  have hA : 0 ≤ A := norm_nonneg _
  have hs : 0 ≤ s := norm_nonneg _
  -- `2 A s ≤ g (A² + b²)`
  have cross : 2 * (A * s) ≤ g * (A ^ 2 + b2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have : (2 * (A * s)) ^ 2 ≤ 4 * A ^ 2 * (g ^ 2 * b2) := by nlinarith [sq_nonneg A]
    nlinarith [mul_nonneg (sq_nonneg g) (sq_nonneg (A ^ 2 - b2))]
  have sq : ‖x l + S'‖ ^ 2 ≤ (A + s) ^ 2 := by gcongr
  have total : s ^ 2 + g ^ 2 * (A + s) ^ 2 ≤ (g + g ^ 2) ^ 2 * (A ^ 2 + b2) := by
    have g2 : 0 ≤ g ^ 2 := by positivity
    have i1 : g ^ 2 * (A + s) ^ 2 ≤ g ^ 2 * (A ^ 2 + g * (A ^ 2 + b2) + g ^ 2 * b2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) g2
    have i2 : 0 ≤ g ^ 3 * (A ^ 2 + b2) := by positivity
    have i3 : 0 ≤ g ^ 4 * A ^ 2 := by positivity
    nlinarith
  calc _ ≤ s ^ 2 + g ^ 2 * ‖x l + S'‖ ^ 2 := by linarith [hrest]
    _ ≤ s ^ 2 + g ^ 2 * (A + s) ^ 2 := by gcongr
    _ ≤ _ := total

/-- Off-diagonal square sums of the rows and columns of the Toeplitz matrices. -/
theorem toep_col_sq_le (n : ℕ) {θ : ℝ} (h1 : -(1 / 2) < θ) (h2 : θ < 1 / 2) (l : Fin n) :
    ∑ i ∈ univ.erase l, ‖toep n θ i l‖ ^ 2 ≤ 2 * θ ^ 2 / ((1 + θ) * (1 - 2 * θ)) := by
  refine le_trans (le_of_eq ?_) (sum_coef_sq_le h1 h2 (n - 1 - l))
  have hl := l.isLt
  have e : ∑ i ∈ univ.erase l, ‖toep n θ i l‖ ^ 2
      = ∑ i : Fin n, (if (l : ℕ) < i then coef θ (i - l) ^ 2 else 0) := by
    rw [← Finset.add_sum_erase univ _ (mem_univ l), ite_eq_right (lt_irrefl _), zero_add]
    refine sum_congr rfl fun i hi => ?_
    have : (i : ℕ) ≠ l := fun h => ne_of_mem_erase hi (Fin.ext h)
    rw [toep_apply]
    split_ifs <;> first | omega | simp
  rw [e, Fin.sum_univ_eq_sum_range (fun i => if (l : ℕ) < i then coef θ (i - l) ^ 2 else 0) n]
  have hsub : Ico ((l : ℕ) + 1) n ⊆ range n := fun i hi => mem_range.2 (mem_Ico.1 hi).2
  rw [← sum_subset hsub, sum_Ico_eq_sum_range]
  · rw [show n - ((l : ℕ) + 1) = n - 1 - l by omega]
    refine sum_congr rfl fun r _ => ?_
    rw [ite_eq_left (by omega), show (l : ℕ) + 1 + r - l = r + 1 by omega]
  · intro i hi hi'
    have h3 := mem_range.1 hi
    rw [ite_eq_right (show ¬ (l : ℕ) < i from
      fun h => hi' (mem_Ico.2 ⟨h, h3⟩))]

theorem toep_row_sq_le (n : ℕ) {θ : ℝ} (h1 : -(1 / 2) < θ) (h2 : θ < 1 / 2) (l : Fin n) :
    ∑ j ∈ univ.erase l, ‖toep n θ l j‖ ^ 2 ≤ 2 * θ ^ 2 / ((1 + θ) * (1 - 2 * θ)) := by
  refine le_trans (le_of_eq ?_) (sum_coef_sq_le h1 h2 l)
  have hl := l.isLt
  have e : ∑ j ∈ univ.erase l, ‖toep n θ l j‖ ^ 2
      = ∑ j : Fin n, (if (j : ℕ) < l then coef θ (l - j) ^ 2 else 0) := by
    rw [← Finset.add_sum_erase univ _ (mem_univ l), ite_eq_right (lt_irrefl _), zero_add]
    refine sum_congr rfl fun i hi => ?_
    have : (i : ℕ) ≠ l := fun h => ne_of_mem_erase hi (Fin.ext h)
    rw [toep_apply]
    split_ifs <;> first | omega | simp
  rw [e, Fin.sum_univ_eq_sum_range (fun j => if j < (l : ℕ) then coef θ (l - j) ^ 2 else 0) n,
    ← sum_subset (show range (l : ℕ) ⊆ range n from range_subset_range.2 hl.le),
    ← sum_range_reflect (fun r => coef θ (r + 1) ^ 2) l]
  · refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [ite_eq_left this, show (l : ℕ) - 1 - j + 1 = l - j by omega]
  · intro j _ hj
    rw [ite_eq_right (fun h => hj (mem_range.2 h))]

theorem norm_offDiagonal_sub_le (n : ℕ) (d : ℕ → ℂ) {θ g : ℝ} (h1 : -(1 / 2) < θ)
    (h2 : θ < 1 / 2) (hg : 0 ≤ g) (hgθ : 2 * θ ^ 2 / ((1 + θ) * (1 - 2 * θ)) ≤ g ^ 2) :
    ‖toep n θ * diagonal (fun j : Fin n => d j) * toep n θ - diagonal (fun j : Fin n => d j)‖
      ≤ (g + g ^ 2) * ∑ k ∈ range n, ‖d k‖ := by
  have hsum : toep n θ * diagonal (fun j : Fin n => d j) * toep n θ
      - diagonal (fun j : Fin n => d j)
      = ∑ l : Fin n, d l • Matrix.of (fun i j : Fin n => toep n θ i l * toep n θ l j
        - if i = l ∧ j = l then 1 else 0) := by
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply]
    simp only [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_sub,
      sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun l _ => by ring
    · rw [Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp
      · rw [ite_eq_right h, sum_eq_zero]
        intro l _
        rw [ite_eq_right (by rintro ⟨rfl, rfl⟩; exact h rfl), mul_zero]
  have hone : ∀ l : Fin n, toep n θ l l = 1 := fun l => by simp [toep_apply, coef]
  rw [hsum, mul_sum, ← Fin.sum_univ_eq_sum_range (fun k => (g + g ^ 2) * ‖d k‖) n]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  rw [norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact norm_rankOne_sub_le l (fun i => toep n θ i l) (fun j => toep n θ l j) (hone l) (hone l) hg
    ((toep_col_sq_le n h1 h2 l).trans hgθ) ((toep_row_sq_le n h1 h2 l).trans hgθ)

/-! ### The multiplier estimate -/

/-- The discrete variation of the first `m + 1` terms of a sequence. -/
noncomputable def variation (ξ : ℕ → ℂ) (m : ℕ) : ℝ := ∑ k ∈ range m, ‖ξ k - ξ (k + 1)‖

theorem variation_nonneg (ξ : ℕ → ℂ) (m : ℕ) : 0 ≤ variation ξ m :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem sum_half_diff_le (ξ : ℕ → ℂ) (N : ℕ) :
    ∑ j ∈ range (N + 1), ‖(ξ (2 * j) - ξ (2 * j + 1)) / 2‖ ≤ variation ξ (2 * N + 1) / 2 := by
  have half : ∀ z : ℂ, ‖z / 2‖ = ‖z‖ / 2 := fun z => by simp
  simp only [half, variation]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring, sum_range_succ _ (2 * N + 1 + 1),
      sum_range_succ _ (2 * N + 1), show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
    have := norm_nonneg (ξ (2 * N + 1) - ξ (2 * N + 1 + 1))
    linarith

theorem sum_mean_diff_le (ξ : ℕ → ℂ) (N : ℕ) :
    ∑ j ∈ range N, ‖(ξ (2 * j) + ξ (2 * j + 1)) / 2 - (ξ (2 * (j + 1)) + ξ (2 * (j + 1) + 1)) / 2‖
      + ‖ξ (2 * N) - ξ (2 * N + 1)‖ / 2 ≤ variation ξ (2 * N + 1) := by
  simp only [variation]
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [sum_range_succ, show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring,
      sum_range_succ _ (2 * N + 1 + 1), sum_range_succ _ (2 * N + 1),
      show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
    set a := ξ (2 * N)
    set b := ξ (2 * N + 1)
    set c := ξ (2 * N + 1 + 1)
    set e := ξ (2 * N + 1 + 1 + 1)
    have key : ‖(a + b) / 2 - (c + e) / 2‖ ≤ ‖a - b‖ / 2 + ‖b - c‖ + ‖c - e‖ / 2 := by
      have half : ∀ z : ℂ, ‖z / 2‖ = ‖z‖ / 2 := fun z => by simp
      have : (a + b) / 2 - (c + e) / 2 = (a - b) / 2 + (b - c) + (c - e) / 2 := by ring
      rw [this, ← half, ← half]
      exact norm_add₃_le
    linarith

/-- The elementary constant in front of the variation. -/
theorem multiplier_constant {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∃ g : ℝ, 0 ≤ g ∧ 2 * (α / 2) ^ 2 / ((1 + α / 2) * (1 - 2 * (α / 2))) ≤ g ^ 2 ∧
      2 * (-(α / 2)) ^ 2 / ((1 + -(α / 2)) * (1 - 2 * -(α / 2))) ≤ g ^ 2 ∧
      Real.tan (Real.pi * (α / 2)) + (g + g ^ 2) / 2 ≤ 2 * (α / (1 - α)) := by
  have p1 : 0 < 1 - α := by linarith
  have p2 : 0 < 2 + α := by linarith
  set z := Real.sqrt ((1 - α) / (2 + α)) with hz
  have hz2 : z ^ 2 = (1 - α) / (2 + α) := Real.sq_sqrt (by positivity)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  set ρ := α / (1 - α) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hg2 : (ρ * z) ^ 2 = α ^ 2 / ((2 + α) * (1 - α)) := by
    rw [mul_pow, hz2, hρ]; field_simp
  refine ⟨ρ * z, by positivity, ?_, ?_, ?_⟩
  · rw [hg2]
    apply le_of_eq
    rw [show (1 : ℝ) - 2 * (α / 2) = 1 - α by ring, show 1 + α / 2 = (2 + α) / 2 by ring]
    field_simp
  · rw [hg2, show (1 : ℝ) - 2 * -(α / 2) = 1 + α by ring,
      show 1 + -(α / 2) = (2 - α) / 2 by ring,
      show 2 * (-(α / 2)) ^ 2 / ((2 - α) / 2 * (1 + α)) = α ^ 2 / ((2 - α) * (1 + α)) by
        have : (2 : ℝ) - α ≠ 0 := by linarith
        have : (1 : ℝ) + α ≠ 0 := by linarith
        field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  · -- the tangent
    have hpi := Real.pi_pos
    have hsin : Real.sin (Real.pi * (α / 2)) ≤ Real.pi * (α / 2) := Real.sin_le (by positivity)
    have hcos : 1 - α ≤ Real.cos (Real.pi * (α / 2)) := by
      rw [← Real.sin_pi_div_two_sub]
      have := Real.mul_le_sin (show 0 ≤ Real.pi / 2 - Real.pi * (α / 2) by nlinarith)
        (by nlinarith)
      calc 1 - α = 2 / Real.pi * (Real.pi / 2 - Real.pi * (α / 2)) := by field_simp
        _ ≤ _ := this
    have htan : Real.tan (Real.pi * (α / 2)) ≤ Real.pi / 2 * ρ := by
      rw [Real.tan_eq_sin_div_cos, hρ]
      calc _ ≤ Real.pi * (α / 2) / (1 - α) :=
            div_le_div₀ (by positivity) hsin p1 hcos
        _ = _ := by ring
    -- the rank-one part
    have hz3 : ρ * z ^ 2 = (1 - 2 * z ^ 2) / 3 := by
      rw [hz2, hρ]; field_simp; ring
    have hb : ρ * z + (ρ * z) ^ 2 ≤ ρ * (17 / 24) := by
      have : ρ * z + (ρ * z) ^ 2 = ρ * (z + (1 - 2 * z ^ 2) / 3) := by rw [← hz3]; ring
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ hρ0.le
      nlinarith [sq_nonneg (z - 3 / 4)]
    have h315 := Real.pi_lt_d2
    nlinarith

/-- **Multiplier estimate** with the constant `2`. -/
theorem norm_blockCalc_le (n : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (ξ : ℕ → ℂ) {m : ℝ}
    (hm : 0 ≤ m) (h : ∀ k < 2 * n, ‖ξ k‖ ≤ m) :
    ‖blockCalc n α ξ‖ ≤ m + 2 * (α / (1 - α)) * variation ξ (2 * n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : blockCalc 0 α ξ = 0 := Subsingleton.elim _ _
    rw [this]; simpa [variation] using hm
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨g, hg, hg1, hg2, hconst⟩ := multiplier_constant h0 h1
  set σ : ℕ → ℂ := fun j => (ξ (2 * j) + ξ (2 * j + 1)) / 2 with hσ
  set δ : ℕ → ℂ := fun j => (ξ (2 * j) - ξ (2 * j + 1)) / 2 with hδ
  set τ := Real.tan (Real.pi * (α / 2)) with hτ
  have hτ0 : 0 ≤ τ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity)
    (by nlinarith [Real.pi_pos])
  have t1 : |Real.tan (Real.pi * (α / 2))| = τ := abs_of_nonneg hτ0
  have t2 : |Real.tan (Real.pi * -(α / 2))| = τ := by
    rw [mul_neg, Real.tan_neg, abs_neg, t1]
  set Vs := ∑ k ∈ range N, ‖σ k - σ (k + 1)‖ with hVs
  set Ds := ∑ k ∈ range (N + 1), ‖δ k‖ with hDs
  have b1 := norm_conj_diagonal_sub_le (N + 1) σ (θ := α / 2) (by linarith) (by linarith)
  have b2 := norm_conj_diagonal_sub_le (N + 1) σ (θ := -(α / 2)) (by linarith) (by linarith)
  have b3 := norm_offDiagonal_sub_le (N + 1) δ (θ := α / 2) (by linarith) (by linarith) hg hg1
  have b4 := norm_offDiagonal_sub_le (N + 1) δ (θ := -(α / 2)) (by linarith) (by linarith) hg hg2
  rw [t1, Nat.add_sub_cancel] at b1
  rw [t2, Nat.add_sub_cancel, neg_neg] at b2
  have dec := blockCalc_eq_fromBlocks (N + 1) α ξ
  have split : blockCalc (N + 1) α ξ
      = fromBlocks (diagonal fun j : Fin (N + 1) => σ j) (diagonal fun j : Fin (N + 1) => δ j)
          (diagonal fun j : Fin (N + 1) => δ j) (diagonal fun j : Fin (N + 1) => σ j)
        + fromBlocks
          (toep (N + 1) (α / 2) * diagonal (fun j : Fin (N + 1) => σ j) * toep (N + 1) (-(α / 2))
            - diagonal fun j : Fin (N + 1) => σ j) 0 0
          (toep (N + 1) (-(α / 2)) * diagonal (fun j : Fin (N + 1) => σ j) * toep (N + 1) (α / 2)
            - diagonal fun j : Fin (N + 1) => σ j)
        + fromBlocks 0
          (toep (N + 1) (α / 2) * diagonal (fun j : Fin (N + 1) => δ j) * toep (N + 1) (α / 2)
            - diagonal fun j : Fin (N + 1) => δ j)
          (toep (N + 1) (-(α / 2)) * diagonal (fun j : Fin (N + 1) => δ j)
            * toep (N + 1) (-(α / 2)) - diagonal fun j : Fin (N + 1) => δ j) 0 := by
    rw [dec, fromBlocks_add, fromBlocks_add]
    congr 1 <;> simp [hσ, hδ]
  have hD0 : 0 ≤ Ds := sum_nonneg fun _ _ => norm_nonneg _
  have e1 : 2 * (N + 1) - 1 = 2 * N + 1 := by omega
  have hV := sum_mean_diff_le ξ N
  have hD := sum_half_diff_le ξ N
  have hV' : Vs ≤ variation ξ (2 * N + 1) := by
    have := norm_nonneg (ξ (2 * N) - ξ (2 * N + 1))
    simp only [hVs, hσ]
    linarith
  have hD' : Ds ≤ variation ξ (2 * N + 1) / 2 := hD
  have hvar := variation_nonneg ξ (2 * N + 1)
  rw [e1, split]
  calc _ ≤ m + τ * Vs + (g + g ^ 2) * Ds := by
        refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
        · exact norm_orthonormal_part_le ξ hm h
        · exact norm_fromBlocks_diag_le _ _ b1 b2
        · exact norm_fromBlocks_anti_le _ _ b3 b4
    _ ≤ m + τ * variation ξ (2 * N + 1) + (g + g ^ 2) * (variation ξ (2 * N + 1) / 2) := by
        gcongr
    _ = m + (τ + (g + g ^ 2) / 2) * variation ξ (2 * N + 1) := by ring
    _ ≤ _ := by gcongr

end HilbertInverseGenerator
