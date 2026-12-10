import Mathlib

def wishpool_target_prop : Prop :=
  ∀ a4 a3 a2 a1 a0 : ℝ,
    let evalReal (t : ℝ) : ℝ :=
      t ^ 5 + a4 * t ^ 4 + a3 * t ^ 3 + a2 * t ^ 2 + a1 * t + a0
    let HasFiveDistinctRealRoots : Prop :=
      ∃ r₁ r₂ r₃ r₄ r₅ : ℝ,
        r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧ r₄ < r₅ ∧
        evalReal r₁ = 0 ∧ evalReal r₂ = 0 ∧ evalReal r₃ = 0 ∧
        evalReal r₄ = 0 ∧ evalReal r₅ = 0
    let evalComplex (a : ℂ) : ℂ :=
      a ^ 5 + (a4 : ℂ) * a ^ 4 + (a3 : ℂ) * a ^ 3 +
        (a2 : ℂ) * a ^ 2 + (a1 : ℂ) * a + (a0 : ℂ)
    let derivativeComplex (a : ℂ) : ℂ :=
      5 * a ^ 4 + 4 * (a4 : ℂ) * a ^ 3 + 3 * (a3 : ℂ) * a ^ 2 +
        2 * (a2 : ℂ) * a + (a1 : ℂ)
    let potentials (w z : ℝ) : ℝ × ℝ :=
      (w ^ 4 - 3 * w ^ 2 * z + z ^ 2 + a4 * (-(w ^ 3) + 2 * w * z) +
        a3 * (w ^ 2 - z) - a2 * w + a1,
       w ^ 3 * z - 2 * w * z ^ 2 + a4 * (-w ^ 2 * z + z ^ 2) +
        a3 * w * z - a2 * z + a0)
    let momentumMap (q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ :=
      let w := q.1
      let z := q.2.1
      let p₁ := q.2.2.1
      let p₂ := q.2.2.2
      let potentialsAtQ := potentials w z
      (((2 * p₁ * p₂ + w * p₂ ^ 2) / 2) + potentialsAtQ.1,
       ((-(p₁ ^ 2) - 2 * w * p₁ * p₂ + (z - w ^ 2) * p₂ ^ 2) / 2) - potentialsAtQ.2)
    let IsCriticalPoint (q : ℝ × ℝ × ℝ × ℝ) : Prop :=
      q.1 ^ 2 - 4 * q.2.1 < 0 ∧
        ¬ Function.Surjective (fun tangent : ℝ × ℝ × ℝ × ℝ => fderiv ℝ momentumMap q tangent)
    let separationValue (v : ℝ × ℝ) (a : ℂ) : ℂ :=
      a * (v.1 : ℂ) - (v.2 : ℂ) - evalComplex a
    let IsMultipleRoot (v : ℝ × ℝ) (a : ℂ) : Prop :=
      separationValue v a = 0 ∧ (v.1 : ℂ) - derivativeComplex a = 0
    let phaseOfRoot (a : ℂ) : ℝ × ℝ × ℝ × ℝ :=
      (-2 * a.re, a.re ^ 2 + a.im ^ 2, 0, 0)
    HasFiveDistinctRealRoots →
      (∀ (q : ℝ × ℝ × ℝ × ℝ) (v : ℝ × ℝ),
        (IsCriticalPoint q ∧ momentumMap q = v) ↔
          ∃ a : ℂ, 0 < a.im ∧ IsMultipleRoot v a ∧ q = phaseOfRoot a) ∧
      (∀ v : ℝ × ℝ,
        (∃ q : ℝ × ℝ × ℝ × ℝ, IsCriticalPoint q ∧ momentumMap q = v) ↔
          ∃ a : ℂ, a.im ≠ 0 ∧ IsMultipleRoot v a) ∧
      (∀ q : ℝ × ℝ × ℝ × ℝ, ¬ IsCriticalPoint q)
