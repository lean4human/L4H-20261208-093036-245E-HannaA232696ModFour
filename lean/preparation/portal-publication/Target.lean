import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

open PowerSeries

/-- The normalized rational formal-series equation in OEIS A232696. -/
def hannaA232696IsSolution (A : PowerSeries ℚ) : Prop :=
  constantCoeff A = 1 ∧
    derivative (R := ℚ) A = A.subst (X * (derivative (R := ℚ) A)⁻¹)

/-- The modulo 4 conjecture for the integer exponential coefficients of A232696. -/
def wishpool_target_prop : Prop :=
  ∃ A : PowerSeries ℚ, hannaA232696IsSolution A ∧
    (∀ B : PowerSeries ℚ, hannaA232696IsSolution B → B = A) ∧
    ∃ a : ℕ → ℤ,
      (∀ n : ℕ, (n.factorial : ℚ) * coeff n A = (a n : ℚ)) ∧
      (∀ n : ℕ, 10 ≤ n → (4 : ℤ) ∣ a n)
