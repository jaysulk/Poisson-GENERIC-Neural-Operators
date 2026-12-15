import PoissonGeneric.Friction
import PoissonGeneric.Pencil

/-!
# Representability of the heat and damped-wave operators

The computations in the proof of Proposition "Representability" and the claims made for
equation (heatM).

Slot space, at one point of the domain:

* `projOff_of_ip_eq_zero`, `projOff_smul_self`: the projector off `w` leaves a vector orthogonal
  to `w` unchanged and annihilates a multiple of `w`;
* `heat_column_orthogonal`, `wave_column_orthogonal`: the column
  `(√(νT)/κ, -√ν ∂u/(β√T))` of `Γ` is orthogonal to `w = (κ ∂u, β T)`, and likewise for the wave;
* `column_parallel`: the column `(c_s κ ∂u/(βT), c_s)` equals `(c_s/(βT)) w`.

The operator of equation (heatM), in the algebraic setting of `Pencil.lean` (one direction `D`):

* `heat_adjoint`: `C` is the transpose of `Cᵀ(f, g) = √ν (√T D f - g D u / √T)`;
* `heat_degenerate`: `Cᵀ δE/δz = Cᵀ(u, T) = 0`;
* `heat_entropy_production`: `C Cᵀ (0, 1) = (D (ν D u), ν (D u)² / T)`;
* `wave_degenerate`, `wave_entropy_production`: the same for the damped wave,
  `C Cᵀ (0, 1) = (-γ v, γ v² / T)`.

Admissibility of the coefficients:

* `heat_admissible`: under the three displayed conditions of the proposition there is a constant
  `κ` with `κ k_max < 1` for which all four coefficients respect the bound `1/r`.  The statement
  is written in the variables `σ = √ν` and `τ = √T`, in which the conditions read
  `σ k_max τ_max < 1 + 1/r`, `τ_max / τ_min ≤ (r + 1)/(r - 1)` and `τ_min ≥ r σ / β`.

Not formalized: that the operator `D_M 𝖯 Γ` assembled from these slots on a grid equals `C`
(this uses the Fourier symbols of `D_M` and the band condition), the inversion of the saturation,
the several-dimensional case with one derivation per axis, and the numerical values quoted for
the 1D data band.
-/

noncomputable section

namespace PoissonGeneric

/-! ### Slot space at a point -/

section slot

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [Pairing F]

/-- The projector off `w` leaves every vector orthogonal to `w` unchanged. -/
theorem projOff_of_ip_eq_zero {w x : F} (h : ip w x = 0) : projOff w x = x := by
  rw [projOff_apply, h, zero_div, zero_smul, sub_zero]

/-- The projector off `w` annihilates every multiple of `w`. -/
theorem projOff_smul_self [DefinitePairing F] (w : F) (c : ℝ) : projOff w (c • w) = 0 := by
  rw [map_smul, projOff_self, smul_zero]

end slot

/-- The identity behind the orthogonality of the flux column, with `q = √ν` and `r = √T`. -/
theorem column_orthogonal_aux {q r κ β ux : ℝ} (hr : r ≠ 0) (hκ : κ ≠ 0) (hβ : β ≠ 0) :
    q * r / κ * (κ * ux) + -(q * ux) / (β * r) * (β * (r * r)) = 0 := by
  have e1 : q * r / κ * (κ * ux) = q * r * ux := by
    rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ ux hκ]
  have e2 : -(q * ux) / (β * r) * (β * (r * r)) = -(q * ux) * r := by
    rw [div_mul_eq_mul_div, mul_div_assoc, ← mul_assoc β r r,
      mul_div_cancel_left₀ r (mul_ne_zero hβ hr)]
  rw [e1, e2]
  ring

/-- **Proposition (Representability), heat.**  The column
`n = (√(νT)/κ, -√ν ∂u/(β√T))` of `Γ` is orthogonal to `w = (κ ∂u, β T)`. -/
theorem heat_column_orthogonal {ν T κ β ux : ℝ} (hν : 0 ≤ ν) (hT : 0 < T) (hκ : κ ≠ 0)
    (hβ : β ≠ 0) :
    Real.sqrt (ν * T) / κ * (κ * ux) + -(Real.sqrt ν * ux) / (β * Real.sqrt T) * (β * T) = 0 := by
  have hsT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  have h := column_orthogonal_aux (q := Real.sqrt ν) (ux := ux) hsT hκ hβ
  rw [Real.mul_self_sqrt hT.le] at h
  rw [Real.sqrt_mul hν T]
  exact h

/-- **Proposition (Representability), damped wave.**  The column
`(√(γT)/β, -√γ v/(β√T))` of `Γ` is orthogonal to `w = (β v, β T)`. -/
theorem wave_column_orthogonal {γ T β v : ℝ} (hγ : 0 ≤ γ) (hT : 0 < T) (hβ : β ≠ 0) :
    Real.sqrt (γ * T) / β * (β * v) + -(Real.sqrt γ * v) / (β * Real.sqrt T) * (β * T) = 0 :=
  heat_column_orthogonal hγ hT hβ hβ

/-- The column `(c_s κ ∂u/(βT), c_s)` of `Γ` in the local slot of `s` is `(c_s/(βT)) w` with
`w = (κ ∂u, β T)`; the projector removes it (`projOff_smul_self`). -/
theorem column_parallel {T κ β ux cs : ℝ} (hT : T ≠ 0) (hβ : β ≠ 0) :
    cs * κ * ux / (β * T) = cs / (β * T) * (κ * ux) ∧ cs = cs / (β * T) * (β * T) := by
  constructor
  · ring
  · rw [div_mul_cancel₀ cs (mul_ne_zero hβ hT)]

/-! ### The operators of equation (heatM) -/

namespace MeanDerivation

variable {R : Type*} [CommRing R] (m : MeanDerivation R)

/-- The row `Cᵀ(f, g) = √ν (√T D f - g D u / √T)` of equation (heatM), with `q = √ν`,
`rT = √T` and `rTinv = 1/√T`. -/
def heatCt (q rT rTinv u f g : R) : R := q * (rT * m.D f - g * m.D u * rTinv)

/-- The transpose `C σ = (-D (√ν √T σ), -√ν (D u / √T) σ)`. -/
def heatC (q rT rTinv u σ : R) : R × R := (-m.D (q * rT * σ), -(q * m.D u * rTinv * σ))

/-- `C` is the transpose of `Cᵀ` for the pairing `⟨f, g⟩ = I (f g)`:
`⟨Cᵀ(f, g), σ⟩ = ⟨f, (C σ)_u⟩ + ⟨g, (C σ)_s⟩`. -/
theorem heat_adjoint (q rT rTinv u f g σ : R) :
    m.I (m.heatCt q rT rTinv u f g * σ)
      = m.I (f * (m.heatC q rT rTinv u σ).1) + m.I (g * (m.heatC q rT rTinv u σ).2) := by
  have h1 : m.heatCt q rT rTinv u f g * σ
      = m.D f * (q * rT * σ) + g * -(q * m.D u * rTinv * σ) := by
    simp only [heatCt]
    ring
  have h2 : m.I (f * -m.D (q * rT * σ)) = m.I (m.D f * (q * rT * σ)) := by
    rw [mul_neg, map_neg, m.I_mul_D, neg_neg]
  have h3 : m.I (f * (m.heatC q rT rTinv u σ).1) = m.I (m.D f * (q * rT * σ)) := h2
  have h4 : m.I (g * (m.heatC q rT rTinv u σ).2) = m.I (g * -(q * m.D u * rTinv * σ)) := rfl
  rw [h1, map_add, h3, h4]

/-- Second degeneracy for equation (heatM): `Cᵀ δE/δz = Cᵀ(u, T) = 0`, with `T = (√T)²`. -/
theorem heat_degenerate (q rT rTinv u : R) (hr : rT * rTinv = 1) :
    m.heatCt q rT rTinv u u (rT * rT) = 0 := by
  simp only [heatCt]
  linear_combination (-(q * rT * m.D u)) * hr

/-- `Cᵀ δS/δz = Cᵀ(0, 1) = -√ν D u / √T`. -/
theorem heatCt_entropy_gradient (q rT rTinv u : R) :
    m.heatCt q rT rTinv u 0 1 = -(q * m.D u * rTinv) := by
  simp only [heatCt, map_zero]
  ring

/-- **Equation (heatM).**  `M δS/δz = C Cᵀ (0, 1) = (D (ν D u), ν (D u)² / T)`: diffusion in the
`u` channel and viscous heating in the `s` channel.  Here `ν = q²` and `1/T = rTinv²`. -/
theorem heat_entropy_production (q rT rTinv ν u : R) (hq : q * q = ν) (hr : rT * rTinv = 1) :
    m.heatC q rT rTinv u (m.heatCt q rT rTinv u 0 1)
      = (m.D (ν * m.D u), ν * (m.D u * m.D u) * (rTinv * rTinv)) := by
  have e1 : q * rT * -(q * m.D u * rTinv) = -(ν * m.D u) := by
    linear_combination (-(q * q * m.D u)) * hr - (m.D u) * hq
  have e2 : -(q * m.D u * rTinv * -(q * m.D u * rTinv))
      = ν * (m.D u * m.D u) * (rTinv * rTinv) := by
    linear_combination (m.D u * m.D u * (rTinv * rTinv)) * hq
  have e3 : m.heatC q rT rTinv u (-(q * m.D u * rTinv))
      = (-m.D (q * rT * -(q * m.D u * rTinv)), -(q * m.D u * rTinv * -(q * m.D u * rTinv))) := rfl
  rw [m.heatCt_entropy_gradient, e3, e1, e2, map_neg, neg_neg]

end MeanDerivation

/-- Second degeneracy for the damped wave: `Cᵀ(f_v, g) = √γ (√T f_v - v g / √T)` vanishes at
`δE/δz = (·, v, T)`. -/
theorem wave_degenerate {R : Type*} [CommRing R] (q rT rTinv v : R) (hr : rT * rTinv = 1) :
    q * (rT * v - v * (rT * rT) * rTinv) = 0 := by
  linear_combination (-(q * rT * v)) * hr

/-- The damped wave: with `Cᵀ(0, 1) = -√γ v / √T` and `C σ = (√γ √T σ, -√γ (v / √T) σ)` on the
channels `(v, s)`, `C Cᵀ (0, 1) = (-γ v, γ v² / T)`: damping of `v` and heating of `s`. -/
theorem wave_entropy_production {R : Type*} [CommRing R] (q rT rTinv γ v : R) (hq : q * q = γ)
    (hr : rT * rTinv = 1) :
    q * rT * -(q * v * rTinv) = -(γ * v) ∧
      -(q * v * rTinv) * -(q * v * rTinv) = γ * (v * v) * (rTinv * rTinv) := by
  constructor
  · linear_combination (-(q * q * v)) * hr - v * hq
  · linear_combination (v * v * (rTinv * rTinv)) * hq

/-! ### Admissibility of the heat coefficients -/

/-- **Proposition (Representability), admissibility.**  In the variables `σ = √ν` and `τ = √T`,
let `r > 1` be the number of slots, `k` the largest wavenumber of the band and `0 < β`.  If

* `σ k τ_max < 1 + 1/r`      (that is, `ν k² T_max < (1 + 1/r)²`),
* `τ_max / τ_min ≤ (r + 1)/(r - 1)`   (that is, `T_max / T_min ≤ ((r + 1)/(r - 1))²`),
* `r σ / β ≤ τ_min`          (that is, `T_min ≥ r² ν / β²`),

then there is a constant `κ > 0` with `κ k < 1` such that for every temperature between the
bounds the four coefficients of the proposition respect the bound `1/r`:
`|√(νT)/κ - 1| ≤ 1/r`, `√ν/(β√T) ≤ 1/r`, and `c_s κ/(βT) ≤ 1/r` with `c_s = 1 - 1/r`. -/
theorem heat_admissible {r σ k β τmin τmax : ℝ} (hr : 1 < r) (hσ : 0 < σ) (hβ : 0 < β)
    (hmin : 0 < τmin) (hle : τmin ≤ τmax)
    (h1 : σ * k * τmax < 1 + 1 / r)
    (h2 : τmax / τmin ≤ (r + 1) / (r - 1))
    (h3 : r * σ / β ≤ τmin) :
    ∃ κ : ℝ, 0 < κ ∧ κ * k < 1 ∧ ∀ τ : ℝ, τmin ≤ τ → τ ≤ τmax →
      |σ * τ / κ - 1| ≤ 1 / r ∧ σ / (β * τ) ≤ 1 / r ∧
        (1 - 1 / r) * κ / (β * τ ^ 2) ≤ 1 / r := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hrp : 0 < r + 1 := by linarith
  have hmax : 0 < τmax := lt_of_lt_of_le hmin hle
  have hρ : 1 / r * r = 1 := one_div_mul_cancel hr0.ne'
  -- the three hypotheses, cleared of denominators
  have h1' : r * σ * τmax * k < r + 1 := by
    have h := mul_lt_mul_of_pos_left h1 hr0
    have e : r * (1 + 1 / r) = r + 1 := by
      rw [mul_add, mul_one, mul_comm r (1 / r), hρ]
    rw [e] at h
    linarith
  have h2' : τmax * (r - 1) ≤ (r + 1) * τmin := (div_le_div_iff₀ hmin hr1).mp h2
  have h3' : r * σ ≤ τmin * β := (div_le_iff₀ hβ).mp h3
  -- the constant: κ = r σ τ_max / (r + 1), i.e. κ = √(ν T_max) / (1 + 1/r)
  obtain ⟨κ, hκpos, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * (r + 1) = r * σ * τmax :=
    ⟨r * σ * τmax / (r + 1), by positivity, div_mul_cancel₀ _ hrp.ne'⟩
  refine ⟨κ, hκpos, ?_, ?_⟩
  · -- κ k < 1
    have e : κ * k * (r + 1) = r * σ * τmax * k := by linear_combination k * hκ
    have h : κ * k * (r + 1) < 1 * (r + 1) := by
      rw [e, one_mul]
      exact h1'
    exact lt_of_mul_lt_mul_right h hrp.le
  · intro τ hτ1 hτ2
    have hτ : 0 < τ := lt_of_lt_of_le hmin hτ1
    -- the hypotheses at the temperature τ
    have hA : r * σ ≤ τ * β := le_trans h3' (mul_le_mul_of_nonneg_right hτ1 hβ.le)
    have hB : τmax * (r - 1) ≤ (r + 1) * τ :=
      le_trans h2' (mul_le_mul_of_nonneg_left hτ1 hrp.le)
    have hrr : 0 < r * (r + 1) := mul_pos hr0 hrp
    refine ⟨?_, ?_, ?_⟩
    · -- |σ τ / κ - 1| ≤ 1 / r
      have hlow : (1 - 1 / r) * κ ≤ σ * τ := by
        have e : (1 - 1 / r) * κ * (r * (r + 1)) = (r - 1) * (r * σ * τmax) := by
          linear_combination (r - 1) * hκ - κ * (r + 1) * hρ
        have h' : (1 - 1 / r) * κ * (r * (r + 1)) ≤ σ * τ * (r * (r + 1)) := by
          rw [e]
          have hm := mul_le_mul_of_nonneg_left hB (mul_nonneg hr0.le hσ.le)
          linarith
        exact le_of_mul_le_mul_right h' hrr
      have hupp : σ * τ ≤ (1 + 1 / r) * κ := by
        have e : (1 + 1 / r) * κ * (r * (r + 1)) = (r + 1) * (r * σ * τmax) := by
          linear_combination (r + 1) * hκ + κ * (r + 1) * hρ
        have h' : σ * τ * (r * (r + 1)) ≤ (1 + 1 / r) * κ * (r * (r + 1)) := by
          rw [e]
          have hm := mul_le_mul_of_nonneg_left hτ2 (mul_nonneg hσ.le hrr.le)
          linarith
        exact le_of_mul_le_mul_right h' hrr
      have h4 : 1 - 1 / r ≤ σ * τ / κ := (le_div_iff₀ hκpos).mpr hlow
      have h5 : σ * τ / κ ≤ 1 + 1 / r := (div_le_iff₀ hκpos).mpr hupp
      rw [abs_le]
      constructor
      · linarith
      · linarith
    · -- σ / (β τ) ≤ 1 / r
      rw [div_le_div_iff₀ (mul_pos hβ hτ) hr0]
      linarith
    · -- (1 - 1/r) κ / (β τ²) ≤ 1 / r
      have hβτ : 0 < β * τ ^ 2 := mul_pos hβ (pow_pos hτ 2)
      have hprod : r * σ * (τmax * (r - 1)) ≤ τ * β * ((r + 1) * τ) :=
        mul_le_mul hA hB (mul_nonneg hmax.le hr1.le) (mul_nonneg hτ.le hβ.le)
      have e : (1 - 1 / r) * κ * r * (r + 1) = (r - 1) * (r * σ * τmax) := by
        linear_combination (r - 1) * hκ - κ * (r + 1) * hρ
      have h' : (1 - 1 / r) * κ * r * (r + 1) ≤ 1 * (β * τ ^ 2) * (r + 1) := by
        rw [e]
        nlinarith [hprod]
      rw [div_le_div_iff₀ hβτ hr0]
      exact le_of_mul_le_mul_right h' hrp

end PoissonGeneric
