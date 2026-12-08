-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S1.Recurrence.Residue.HannaA232696Congruences

open PowerSeries
open D5.S1.Recurrence.Invariants.UnitReversionSquareParity

private noncomputable def normalizedPrimitive (f : PowerSeries ℚ) : PowerSeries ℚ :=
  mk fun
    | 0 => 1
    | n + 1 => coeff n f / (n + 1 : ℚ)

private theorem normalizedPrimitive_constant (f : PowerSeries ℚ) :
    constantCoeff (normalizedPrimitive f) = 1 := by
  simp [normalizedPrimitive]

private theorem normalizedPrimitive_derivative (f : PowerSeries ℚ) :
    derivative (R := ℚ) (normalizedPrimitive f) = f := by
  ext n
  rw [coeff_derivative]
  simp only [normalizedPrimitive, coeff_mk]
  exact div_mul_cancel₀ _ (by positivity)

private theorem normalizedPrimitive_unique {A : PowerSeries ℚ} (hA : constantCoeff A = 1) :
    normalizedPrimitive (derivative (R := ℚ) A) = A := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff, normalizedPrimitive_constant, hA]
  | succ n =>
    simp only [normalizedPrimitive, coeff_mk, coeff_derivative]
    exact mul_div_cancel_right₀ _ (by positivity)

private theorem hannaSubst_outer {d : ℕ} {f g u : PowerSeries ℚ}
    (h : Agree d f g) (hu : constantCoeff u = 0) :
    Agree d (f.subst u) (g.subst u) := by
  intro n hn
  rw [coeff_subst' (.of_constantCoeff_zero hu), coeff_subst' (.of_constantCoeff_zero hu)]
  apply finsum_congr
  intro k
  by_cases hk : k < d
  · rw [h k hk]
  · have hz : coeff n (u ^ k) = 0 :=
      X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hu) k) n (by omega)
    rw [hz, smul_zero, smul_zero]

private theorem hannaInv_agree {d : ℕ} {f g : PowerSeries ℚ}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) (h : Agree d f g) :
    Agree d f⁻¹ g⁻¹ := by
  have hf' := PowerSeries.mul_inv_cancel f (by simp [hf])
  have hg' := PowerSeries.mul_inv_cancel g (by simp [hg])
  have he : f⁻¹ - g⁻¹ = (g - f) * (f⁻¹ * g⁻¹) := by
    linear_combination g⁻¹ * hf' - f⁻¹ * hg'
  have hgf : Agree d g f := fun n hn => (h n hn).symm
  apply (agree_iff _ _ _).mpr
  rw [he]
  exact dvd_mul_of_dvd_left ((agree_iff _ _ _).mp hgf) _

private noncomputable def hannaDerivativeStep (f : PowerSeries ℚ) : PowerSeries ℚ :=
  (normalizedPrimitive f).subst (X * f⁻¹)

/-- In the derivative variable, the normalized equation determines one additional
coefficient each time the right-hand side is evaluated. -/
private theorem hannaA232696_unique_solution :
    ∃ A : PowerSeries ℚ, hannaA232696IsSolution A ∧
      ∀ B : PowerSeries ℚ, hannaA232696IsSolution B → B = A := by
  obtain ⟨f, _, hfix, huniq⟩ :=
    D5.S1.Recurrence.Invariants.PowerSeriesNormalizedContraction.exists_unique_fixed
      hannaDerivativeStep (by
        intro g _
        rw [hannaDerivativeStep, subst_constant _ _ (by simp)]
        exact normalizedPrimitive_constant g) (by
          intro d g h _ hg hh hagree
          have hprim : Agree (d + 1) (normalizedPrimitive g) (normalizedPrimitive h) := by
            intro n hn
            cases n with
            | zero => simp [normalizedPrimitive]
            | succ n => simp [normalizedPrimitive, hagree n (by omega : n < d)]
          have hinner := agree_X (hannaInv_agree hg hh hagree)
          intro n hn
          exact (hannaSubst_outer hprim (u := X * g⁻¹) (by simp) n hn).trans
            (subst_inner_agree hinner (normalizedPrimitive h) (by simp) (by simp) n hn))
  refine ⟨normalizedPrimitive f, ⟨normalizedPrimitive_constant f, ?_⟩, ?_⟩
  · rw [normalizedPrimitive_derivative]
    exact hfix
  · intro B hB
    have hBfix : derivative (R := ℚ) B =
        hannaDerivativeStep (derivative (R := ℚ) B) := by
      simpa only [hannaDerivativeStep, normalizedPrimitive_unique hB.1] using hB.2
    have hBderiv : constantCoeff (derivative (R := ℚ) B) = 1 := by
      rw [hBfix, hannaDerivativeStep, subst_constant _ _ (by simp)]
      exact normalizedPrimitive_constant _
    rw [← normalizedPrimitive_unique hB.1, huniq _ hBderiv hBfix]

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨A, hA, huniq⟩ := hannaA232696_unique_solution
  obtain ⟨a, hcoeff, _, hmod4⟩ :=
    D5.S1.Recurrence.Residue.HannaA232696Congruences.result A hA
  exact ⟨A, hA, huniq, a, hcoeff, hmod4⟩
