import Target

open Finset

def BadScience.sign (x : Bool) : ℝ := if x then 1 else -1

def BadScience.flip {n : ℕ} (j : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) := by
  let f := fun (x : Fin n → Bool) i => if i = j then !(x i) else x i
  have hf : Function.Involutive f := by
    intro x
    funext i
    by_cases h : i = j <;> simp [f, h]
  exact ⟨f, f, hf, hf⟩

theorem BadScience.sum_sign_pair {n : ℕ} (i j : Fin n) :
    (∑ x : Fin n → Bool, sign (x i) * sign (x j)) =
      if i = j then (2 : ℝ) ^ n else 0 := by
  by_cases h : i = j
  · subst j
    have hs (x : Fin n → Bool) : sign (x i) * sign (x i) = 1 := by
      cases hx : x i <;> norm_num [sign, hx]
    simp [hs]
  · let f (x : Fin n → Bool) := sign (x i) * sign (x j)
    have heq : (∑ x, f (flip i x)) = ∑ x, f x := (flip i).sum_comp f
    have hf (x : Fin n → Bool) : f (flip i x) = -f x := by
      dsimp [f, flip]
      have hsign (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]
      simp [ite_eq_right (Ne.symm h), hsign]
    simp only [hf, sum_neg_distrib] at heq
    change (∑ x, f x) = _
    rw [ite_eq_right h]
    linarith

def BadScience.row {n : ℕ} (a : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ j, a j * sign (x j)

theorem BadScience.row_second_moment {n : ℕ} (a : Fin n → ℝ) :
    (∑ x : Fin n → Bool, row a x ^ 2) = 2 ^ n * ∑ j, a j ^ 2 := by
  let f (x : Fin n → Bool) (i j : Fin n) := (a i * a j) * (sign (x i) * sign (x j))
  calc
    (∑ x, row a x ^ 2) = ∑ x, ∑ i, ∑ j, f x i j := by
      apply Finset.sum_congr rfl
      intro x _
      rw [row, pow_two, Fintype.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [f]
      ring
    _ = ∑ i, ∑ j, ∑ x, f x i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      simp only [f]
      simp_rw [← Finset.mul_sum, sum_sign_pair, mul_ite, mul_zero]
      simp [pow_two, Finset.mul_sum, mul_comm]

noncomputable def BadScience.objective {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, max |row (A 0) x| |row (A 1) x|

theorem BadScience.objective_le {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℝ)
    (hA : ∀ i : Fin 2, (∑ j, A i j ^ 2) = 1) : objective A ≤ Real.sqrt 2 := by
  let f (x : Fin n → Bool) := max |row (A 0) x| |row (A 1) x|
  have hpoint (x : Fin n → Bool) : f x ^ 2 ≤ row (A 0) x ^ 2 + row (A 1) x ^ 2 := by
    by_cases h : |row (A 0) x| ≤ |row (A 1) x|
    · dsimp [f]
      rw [max_eq_right h, sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · dsimp [f]
      rw [max_eq_left (le_of_not_ge h), sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hsum : (∑ x, f x ^ 2) ≤ 2 ^ n * 2 := calc
    _ ≤ ∑ x, (row (A 0) x ^ 2 + row (A 1) x ^ 2) :=
      Finset.sum_le_sum fun x _ => hpoint x
    _ = _ := by rw [Finset.sum_add_distrib, row_second_moment, row_second_moment, hA, hA]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin n → Bool)) f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hcs
  have hp : 0 < (2 : ℝ) ^ n := by positivity
  have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hsq : (∑ x, f x) ^ 2 ≤ (2 ^ n * Real.sqrt 2) ^ 2 := calc
    _ ≤ (∑ x, f x ^ 2) * 2 ^ n := hcs
    _ ≤ (2 ^ n * 2) * 2 ^ n := mul_le_mul_of_nonneg_right hsum hp.le
    _ = _ := by rw [mul_pow, hsqrt]; ring
  have hnonneg : 0 ≤ (2 : ℝ) ^ n * Real.sqrt 2 := by positivity
  have hbound := le_of_sq_le_sq hsq hnonneg
  simpa only [objective, f, inv_mul_eq_div] using (div_le_iff₀ hp).2 (by simpa only [mul_comm (Real.sqrt 2)] using hbound)

noncomputable def BadScience.candidate (n : ℕ) : Matrix (Fin 2) (Fin n) ℝ :=
  fun i j => if j.val = 0 then 1 / Real.sqrt 2 else
    if j.val = 1 then (if i.val = 0 then 1 else -1) / Real.sqrt 2 else 0

theorem BadScience.sum_two {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) :
    (∑ j : Fin n, if j.val = 0 then a else if j.val = 1 then b else 0) = a + b := by
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  have h (j : Fin n) :
      (if j.val = 0 then a else if j.val = 1 then b else 0) =
        (if j = j0 then a else 0) + (if j = j1 then b else 0) := by
    simp only [Fin.ext_iff, j0, j1]
    by_cases h0 : j.val = 0
    · simp [h0]
    · simp [h0]
  simp_rw [h]
  simp [Finset.sum_add_distrib]

theorem BadScience.candidate_unit (n : ℕ) (hn : 2 ≤ n) (i : Fin 2) :
    (∑ j, candidate n i j ^ 2) = 1 := by
  let z : ℝ := 1 / Real.sqrt 2
  have hz : z ^ 2 = 1 / 2 := by
    dsimp [z]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h (j : Fin n) :
      candidate n i j ^ 2 = if j.val = 0 then z ^ 2 else if j.val = 1 then z ^ 2 else 0 := by
    unfold candidate
    split
    · rfl
    · split
      · split
        · rfl
        · rw [neg_div, neg_sq]
      · simp
  simp_rw [h]
  rw [sum_two hn, hz]
  norm_num

theorem BadScience.candidate_row (n : ℕ) (hn : 2 ≤ n) (i : Fin 2) (x : Fin n → Bool) :
    row (candidate n i) x =
      (1 / Real.sqrt 2) * sign (x ⟨0, by omega⟩) +
        ((if i.val = 0 then 1 else -1) / Real.sqrt 2) * sign (x ⟨1, by omega⟩) := by
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  have h (j : Fin n) : candidate n i j * sign (x j) =
      if j.val = 0 then (1 / Real.sqrt 2) * sign (x j0)
      else if j.val = 1 then ((if i.val = 0 then 1 else -1) / Real.sqrt 2) * sign (x j1)
      else 0 := by
    unfold candidate
    split
    · rename_i h0
      rw [show j = j0 from Fin.ext h0]
    · split
      · rename_i h1
        rw [show j = j1 from Fin.ext h1]
      · simp
  unfold row
  simp_rw [h]
  exact sum_two hn _ _

theorem BadScience.candidate_objective (n : ℕ) (hn : 2 ≤ n) :
    objective (candidate n) = Real.sqrt 2 := by
  have h (x : Fin n → Bool) :
      max |row (candidate n 0) x| |row (candidate n 1) x| = Real.sqrt 2 := by
    let j0 : Fin n := ⟨0, by omega⟩
    let j1 : Fin n := ⟨1, by omega⟩
    have hval : (1 / Real.sqrt 2 : ℝ) + 1 / Real.sqrt 2 = Real.sqrt 2 := by
      have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      field_simp
      nlinarith
    have h0 : ((0 : Fin 2).val = 0) := rfl
    have h1 : ((1 : Fin 2).val ≠ 0) := by decide
    rw [candidate_row n hn, candidate_row n hn]
    simp only [h0, h1, ite_true, ite_false, neg_div]
    change max |(1 / Real.sqrt 2) * sign (x j0) + (1 / Real.sqrt 2) * sign (x j1)|
      |(1 / Real.sqrt 2) * sign (x j0) + -(1 / Real.sqrt 2) * sign (x j1)| = _
    have hneg : -(1 / Real.sqrt 2 : ℝ) + -(1 / Real.sqrt 2) = -Real.sqrt 2 := by
      linarith
    simp only [one_div] at hval hneg
    cases x j0 <;> cases x j1 <;>
      simp [sign, hval, hneg, Real.sqrt_nonneg]
  simp only [objective, h, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0), one_mul]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  change (∀ i : Fin 2, (∑ j, BadScience.candidate n i j ^ 2) = 1) ∧
    (∀ A : Matrix (Fin 2) (Fin n) ℝ, (∀ i : Fin 2, (∑ j, A i j ^ 2) = 1) →
      BadScience.objective A ≤ BadScience.objective (BadScience.candidate n))
  refine ⟨BadScience.candidate_unit n hn, fun A hA => ?_⟩
  rw [BadScience.candidate_objective n hn]
  exact BadScience.objective_le A hA
