import Mathlib

def wishpool_target_prop : Prop :=
  let a : ℕ → ℤ := fun m =>
    Finset.sum (Finset.range (m + 1)) (fun k =>
      Ring.choose (-(m : ℤ)) k * Ring.choose (-(3 * (m : ℤ))) k)
  ∀ (p n r : ℕ), Nat.Prime p → 5 ≤ p → 2 ≤ n → 1 ≤ r →
    (p : ℤ) ^ (3 * r) ∣ (a (n * p ^ r) - a (n * p ^ (r - 1)))
