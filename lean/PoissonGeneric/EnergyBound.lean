import Mathlib

/-!
# Bounded mechanical energy

The inequalities in the proof of Theorem "Bounded mechanical energy".  Write
`E = Q + Φ + T₀ S + Ẽ`, where `Q` is the mechanical energy, `Φ = ∫ φ(u)` the potential term,
`T₀ S` the linear part of the internal energy and `Ẽ = ∫ ẽ(s) ≥ 0` its remainder.

* `mech_plus_potential_le`: energy conservation, entropy production and `Ẽ ≥ 0` give
  `Q + Φ ≤ E₀ - T₀ S₀`;
* `mech_le_of_potential_ge`: the alternative bound from a global lower bound on `φ`;
* `potential_lower_bound`: on a grid, the pointwise quadratic lower bound
  `φ(u) ≥ -a u² - b u - c₀` gives `Φ ≥ -2 a Q - |b| √(2 Q) - c₀` (the Cauchy–Schwarz step), for a
  scalar field;
* `coercive_bound`: the two together give `(1 - 2a) Q - |b| √(2 Q) ≤ B₀`, which is
  equation (bound-scalar), and in the form with a constant `K` equation (bound-wave);
* `root_bound`: a number `x` with `(h/2) x² - β x - B ≤ 0`, `h > 0`, is at most the larger root
  `(β + √(β² + 2 h B)) / h`;
* `bounded_mechanical_energy`: the resulting bound on `x = √(2 Q)`.

The statements are about real numbers.  That the quantities of the model satisfy the hypotheses
(energy conservation, entropy production) is the content of `Laws.lean` and
`DiscreteGradient.lean`.  The Poincaré inequality used for the wave is a hypothesis here.
-/

noncomputable section

namespace PoissonGeneric

/-- Energy conservation (`hE`, `hE0`), entropy production (`hS`), a positive temperature floor
(`hT0`) and `Ẽ ≥ 0` give `Q + Φ ≤ E₀ - T₀ S₀`. -/
theorem mech_plus_potential_le {Q Φ S Etil E0 S0 T0 : ℝ}
    (hE : Q + Φ + T0 * S + Etil = E0) (hS : S0 ≤ S) (hT0 : 0 < T0) (hEtil : 0 ≤ Etil) :
    Q + Φ ≤ E0 - T0 * S0 := by
  have h : T0 * S0 ≤ T0 * S := mul_le_mul_of_nonneg_left hS hT0.le
  linarith

/-- The alternative bound of the theorem: a global lower bound `m₀ ≤ Φ` on the potential term
gives `Q ≤ E₀ - T₀ S₀ - m₀`. -/
theorem mech_le_of_potential_ge {Q Φ S Etil E0 S0 T0 m0 : ℝ}
    (hE : Q + Φ + T0 * S + Etil = E0) (hS : S0 ≤ S) (hT0 : 0 < T0) (hEtil : 0 ≤ Etil)
    (hm : m0 ≤ Φ) : Q ≤ E0 - T0 * S0 - m0 := by
  have h := mech_plus_potential_le hE hS hT0 hEtil
  linarith

/-- Equations (bound-scalar) and (bound-wave): if `Φ ≥ -2 a K Q - |b| √(2 K Q) - c₀` and
`Q + Φ ≤ B`, then `(1 - 2 a K) Q - |b| √(2 K Q) ≤ B + c₀`.  The scalar case is `K = 1`. -/
theorem coercive_bound {Q Φ a b c0 B K : ℝ}
    (hΦ : -(2 * a * K * Q) - |b| * Real.sqrt (2 * K * Q) - c0 ≤ Φ) (hQΦ : Q + Φ ≤ B) :
    (1 - 2 * a * K) * Q - |b| * Real.sqrt (2 * K * Q) ≤ B + c0 := by
  have h : (1 - 2 * a * K) * Q = Q - 2 * a * K * Q := by ring
  rw [h]
  linarith

/-- A real number `x` with `(h / 2) x² - β x - B ≤ 0` and `h > 0` is at most the larger root of
the quadratic.  The discriminant is automatically non-negative. -/
theorem root_bound {h β B x : ℝ} (hh : 0 < h) (hx : h / 2 * x ^ 2 - β * x - B ≤ 0) :
    x ≤ (β + Real.sqrt (β ^ 2 + 2 * h * B)) / h := by
  have hsq : (h * x - β) ^ 2 ≤ β ^ 2 + 2 * h * B := by
    have h2 : 2 * h * (h / 2 * x ^ 2 - β * x - B) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hx
    have h3 : (h * x - β) ^ 2 = 2 * h * (h / 2 * x ^ 2 - β * x - B) + (β ^ 2 + 2 * h * B) := by
      ring
    rw [h3]
    linarith
  have habs : |h * x - β| ≤ Real.sqrt (β ^ 2 + 2 * h * B) := Real.abs_le_sqrt hsq
  have hle : h * x - β ≤ Real.sqrt (β ^ 2 + 2 * h * B) := le_trans (le_abs_self _) habs
  rw [le_div_iff₀ hh]
  linarith

/-- **Theorem (Bounded mechanical energy), scalar field.**  Let `a < 1/2`.  From energy
conservation, entropy production, `Ẽ ≥ 0` and the lower bound on the potential term, the
mechanical energy `Q ≥ 0` satisfies equation (bound-scalar),
`(1 - 2a) Q - |b| √(2Q) ≤ B₀` with `B₀ = E₀ - T₀ S₀ + c₀`, and `x = √(2Q)` satisfies
`x ≤ (|b| + √(|b|² + 2 h B₀)) / h` with `h = 1 - 2a`. -/
theorem bounded_mechanical_energy {Q Φ S Etil E0 S0 T0 a b c0 : ℝ}
    (hQ : 0 ≤ Q) (ha : a < 1 / 2)
    (hE : Q + Φ + T0 * S + Etil = E0) (hS : S0 ≤ S) (hT0 : 0 < T0) (hEtil : 0 ≤ Etil)
    (hΦ : -(2 * a * Q) - |b| * Real.sqrt (2 * Q) - c0 ≤ Φ) :
    (1 - 2 * a) * Q - |b| * Real.sqrt (2 * Q) ≤ E0 - T0 * S0 + c0 ∧
      Real.sqrt (2 * Q) ≤
        (|b| + Real.sqrt (|b| ^ 2 + 2 * (1 - 2 * a) * (E0 - T0 * S0 + c0))) / (1 - 2 * a) := by
  have h1 : Q + Φ ≤ E0 - T0 * S0 := mech_plus_potential_le hE hS hT0 hEtil
  have h2 : (1 - 2 * a) * Q - |b| * Real.sqrt (2 * Q) ≤ E0 - T0 * S0 + c0 := by
    have h : (1 - 2 * a) * Q = Q - 2 * a * Q := by ring
    rw [h]
    linarith
  refine ⟨h2, ?_⟩
  have hh : 0 < 1 - 2 * a := by linarith
  have hsq : Real.sqrt (2 * Q) ^ 2 = 2 * Q := Real.sq_sqrt (by linarith)
  apply root_bound hh
  rw [hsq]
  have h3 : (1 - 2 * a) / 2 * (2 * Q) = (1 - 2 * a) * Q := by ring
  rw [h3]
  linarith

/-! ### The Cauchy–Schwarz step on a grid -/

section grid

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The mean of a scalar field is bounded by the root of the mean of its square:
`|N⁻¹ ∑ uᵢ| ≤ √(N⁻¹ ∑ uᵢ²)`. -/
theorem abs_mean_le_sqrt_mean_sq (u : ι → ℝ) :
    |(∑ i, u i) / (Fintype.card ι : ℝ)| ≤ Real.sqrt ((∑ i, u i ^ 2) / (Fintype.card ι : ℝ)) := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpos2 : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 := by positivity
  have hcs : (∑ i, u i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, u i ^ 2 := by
    have h : (∑ i, u i) ^ 2 ≤ ((Finset.univ : Finset ι).card : ℝ) * ∑ i, u i ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [Finset.card_univ] at h
    exact h
  have hmul : (∑ i, u i) ^ 2 * (Fintype.card ι : ℝ)
      ≤ (Fintype.card ι : ℝ) * (∑ i, u i ^ 2) * (Fintype.card ι : ℝ) :=
    mul_le_mul_of_nonneg_right hcs hpos.le
  apply Real.abs_le_sqrt
  rw [div_pow, div_le_div_iff₀ hpos2 hpos]
  nlinarith [hmul]

/-- **The Cauchy–Schwarz step in the proof of Theorem (Bounded mechanical energy).**  For a
scalar field `u` on a non-empty grid, with `Q = ½ N⁻¹ ∑ uᵢ²` and `Φ = N⁻¹ ∑ φ(uᵢ)`: if
`φ(t) ≥ -a t² - b t - c₀` at the values of the field, then `Φ ≥ -2 a Q - |b| √(2 Q) - c₀`. -/
theorem potential_lower_bound (u : ι → ℝ) (φ : ℝ → ℝ) (a b c0 : ℝ)
    (hφ : ∀ i, -(a * u i ^ 2) - b * u i - c0 ≤ φ (u i)) :
    -(2 * a * (1 / 2 * ((∑ i, u i ^ 2) / (Fintype.card ι : ℝ))))
        - |b| * Real.sqrt (2 * (1 / 2 * ((∑ i, u i ^ 2) / (Fintype.card ι : ℝ)))) - c0
      ≤ (∑ i, φ (u i)) / (Fintype.card ι : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hne : (Fintype.card ι : ℝ) ≠ 0 := hpos.ne'
  have hsum : ∑ i, (-(a * u i ^ 2) - b * u i - c0) ≤ ∑ i, φ (u i) :=
    Finset.sum_le_sum (fun i _ => hφ i)
  have hexp : ∑ i, (-(a * u i ^ 2) - b * u i - c0)
      = -(a * ∑ i, u i ^ 2) - b * ∑ i, u i - (Fintype.card ι : ℝ) * c0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmean : (-(a * ∑ i, u i ^ 2) - b * ∑ i, u i - (Fintype.card ι : ℝ) * c0)
        / (Fintype.card ι : ℝ)
      ≤ (∑ i, φ (u i)) / (Fintype.card ι : ℝ) := by
    rw [← hexp]
    exact div_le_div_of_nonneg_right hsum hpos.le
  have hsplit : (-(a * ∑ i, u i ^ 2) - b * ∑ i, u i - (Fintype.card ι : ℝ) * c0)
        / (Fintype.card ι : ℝ)
      = -(a * ((∑ i, u i ^ 2) / (Fintype.card ι : ℝ)))
        - b * ((∑ i, u i) / (Fintype.card ι : ℝ)) - c0 := by
    rw [sub_div, sub_div, neg_div, mul_div_assoc, mul_div_assoc, mul_div_cancel_left₀ c0 hne]
  have hcs := abs_mean_le_sqrt_mean_sq u
  have hb : -(|b| * Real.sqrt ((∑ i, u i ^ 2) / (Fintype.card ι : ℝ)))
      ≤ -(b * ((∑ i, u i) / (Fintype.card ι : ℝ))) := by
    have h1 : b * ((∑ i, u i) / (Fintype.card ι : ℝ))
        ≤ |b| * |(∑ i, u i) / (Fintype.card ι : ℝ)| := by
      rw [← abs_mul]
      exact le_abs_self _
    have h2 : |b| * |(∑ i, u i) / (Fintype.card ι : ℝ)|
        ≤ |b| * Real.sqrt ((∑ i, u i ^ 2) / (Fintype.card ι : ℝ)) :=
      mul_le_mul_of_nonneg_left hcs (abs_nonneg b)
    linarith
  have hQ : 2 * (1 / 2 * ((∑ i, u i ^ 2) / (Fintype.card ι : ℝ)))
      = (∑ i, u i ^ 2) / (Fintype.card ι : ℝ) := by ring
  rw [hQ]
  rw [hsplit] at hmean
  linarith

end grid

end PoissonGeneric
