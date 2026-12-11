import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let unitRows (A : Matrix (Fin 2) (Fin n) ℝ) : Prop :=
      ∀ i : Fin 2, Finset.sum Finset.univ (fun j : Fin n => (A i j) ^ 2) = 1
    let beta (A : Matrix (Fin 2) (Fin n) ℝ) : ℝ :=
      ((2 : ℝ) ^ n)⁻¹ *
        Finset.sum (Finset.univ : Finset (Fin n → Bool)) (fun x =>
          let rowValue (i : Fin 2) : ℝ :=
            Finset.sum Finset.univ (fun j : Fin n =>
              A i j * (if x j then 1 else -1))
          max |rowValue 0| |rowValue 1|)
    let candidate : Matrix (Fin 2) (Fin n) ℝ := fun i j =>
      if j.val = 0 then 1 / Real.sqrt 2
      else if j.val = 1 then (if i.val = 0 then 1 else -1) / Real.sqrt 2
      else 0
    unitRows candidate ∧
      ∀ A : Matrix (Fin 2) (Fin n) ℝ, unitRows A → beta A ≤ beta candidate
