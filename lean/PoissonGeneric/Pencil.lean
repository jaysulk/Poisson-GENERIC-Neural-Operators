import Mathlib

/-!
# The pencil `α D + λ (u D + D u)` in the continuum

Propositions "The pencil and the dynamics it generates" and "The pencil", in the algebraic
setting of the formal calculus of variations: the fields form a commutative ring `R` (smooth
periodic functions with pointwise multiplication), `D` is a derivation of `R` (the directional
derivative `∑ₐ ∂ₐ`), and `I : R → ℝ` is the mean over the torus, which annihilates total
derivatives, `I (D f) = 0`.  The pairing is `⟨f, g⟩ = I (f g)`.

Proved here, for all `α`, `λ` and at every state `u`:

* `I_mul_D`: integration by parts, i.e. `D` is skew;
* `liePoisson_skew`: the Lie–Poisson operator `g ↦ u D g + D (u g)` is skew;
* `liePoisson_self`: `(u D + D u) u = 3 u D u`, hence `pencil_self`, the reversible vector field
  `α D u + 3 λ u D u` of equation (reversible-field) for `φ = 0`;
* `liePoisson_one`: `(u D + D u) 1 = D u`, so `∫ u` is not a Casimir of the Lie–Poisson operator;
* `liePoisson_total_derivative`, `I_liePoisson_of_primitive`, `I_liePoisson_self`: `(u D + D u) g(u)` is a total
  derivative, so the reversible flow of a pointwise energy conserves `∫ u`;
* `pencil_one`: `L_u 1 = λ D u`, so `∫ u` is a Casimir of the pencil exactly for `λ D u = 0`;
* `liePoisson_sq_inv`: `∫ √u` is a Casimir of the Lie–Poisson operator for `u > 0`;
* `pencil_reversible_field`: equation (reversible-field) with a potential;
* `pencil_eq_shift`: `α D + λ (u D + D u) = λ (ũ D + D ũ)` with `ũ = u + α / (2 λ)`;
* `wb_jacobi`: the Jacobi identity of the bracket `[a, b] = a D b - b D a`;
* `bracket_eq`, `bracket_sub`: for linear functionals `F_a(u) = ⟨a, u⟩`, the bracket
  `{F_a, F_b}(u) = ⟨a, L_u b⟩` is affine in `u` with gradient `λ [a, b]`;
* `pencil_jacobi`: the **Jacobi identity for the pencil on linear functionals**.

Not proved here: the reduction of the Jacobi identity for general `C²` functionals to linear
ones (Olver, Applications of Lie Groups to Differential Equations, §7.1), and every statement
about the grid, where the spectral derivative is a derivation only on the alias-free band.
-/

noncomputable section

namespace PoissonGeneric

/-- A derivation `D` of a commutative ring of fields together with a mean `I` that annihilates
total derivatives.  The model case is the ring of smooth functions on the torus with
`D = ∑ₐ ∂ₐ` and `I f = |Ω|⁻¹ ∫ f`. -/
structure MeanDerivation (R : Type*) [CommRing R] where
  /-- The derivation. -/
  D : R →+ R
  /-- The Leibniz rule. -/
  leibniz : ∀ f g : R, D (f * g) = f * D g + D f * g
  /-- The mean. -/
  I : R →+ ℝ
  /-- The mean of a total derivative vanishes. -/
  I_D : ∀ f : R, I (D f) = 0

namespace MeanDerivation

variable {R : Type*} [CommRing R] (m : MeanDerivation R)

/-- Constants are annihilated by a derivation: `D 1 = 0`. -/
theorem D_one : m.D 1 = 0 := by
  have h := m.leibniz 1 1
  simp only [mul_one, one_mul] at h
  linear_combination -h

/-- Integration by parts: `⟨f, D g⟩ = -⟨D f, g⟩`.  Hence `D` is skew-adjoint. -/
theorem I_mul_D (f g : R) : m.I (f * m.D g) = -m.I (m.D f * g) := by
  have h := m.I_D (f * g)
  rw [m.leibniz, map_add] at h
  linarith

/-- The Lie–Poisson operator `g ↦ u D g + D (u g)`. -/
def liePoisson (u g : R) : R := u * m.D g + m.D (u * g)

/-- **Proposition (The pencil), part (i), continuum.**  The Lie–Poisson operator is
skew-adjoint: `⟨f, (u D + D u) g⟩ = -⟨(u D + D u) f, g⟩`. -/
theorem liePoisson_skew (u f g : R) : m.I (f * m.liePoisson u g) = -m.I (m.liePoisson u f * g) := by
  have key : f * m.liePoisson u g + m.liePoisson u f * g = m.D (u * (f * g)) + m.D (u * (f * g)) := by
    simp only [liePoisson, m.leibniz]
    ring
  have h : m.I (f * m.liePoisson u g + m.liePoisson u f * g) = 0 := by
    rw [key, map_add, m.I_D, add_zero]
  rw [map_add] at h
  linarith

/-- `(u D + D u) u = 3 u D u`. -/
theorem liePoisson_self (u : R) : m.liePoisson u u = 3 * (u * m.D u) := by
  simp only [liePoisson, m.leibniz]
  ring

/-- `(u D + D u) 1 = D u`: the constant function is not in the kernel of the Lie–Poisson
operator, so `∫ u` is not one of its Casimirs. -/
theorem liePoisson_one (u : R) : m.liePoisson u 1 = m.D u := by
  simp only [liePoisson, mul_one, m.D_one, mul_zero, zero_add]

/-- The mean of `(u D + D u) g` is `-⟨D u, g⟩`. -/
theorem I_liePoisson (u g : R) : m.I (m.liePoisson u g) = -m.I (m.D u * g) := by
  have h1 : m.I (m.liePoisson u g) = m.I (u * m.D g) + m.I (m.D (u * g)) := by
    rw [liePoisson, map_add]
  rw [h1, m.I_D, add_zero, m.I_mul_D]

/-- `(u D + D u) g` is a total derivative when `g` is a pointwise function of `u`: if
`D g = g' D u` and `G` satisfies `D G = u g' D u` (that is, `G'(t) = t g'(t)`), then
`(u D + D u) g = D (G + u g)`. -/
theorem liePoisson_total_derivative (u g g' G : R) (hg : m.D g = g' * m.D u)
    (hG : m.D G = u * g' * m.D u) : m.liePoisson u g = m.D (G + u * g) := by
  have h1 : m.D (G + u * g) = m.D G + (u * m.D g + m.D u * g) := by
    rw [map_add, m.leibniz]
  rw [h1, liePoisson, m.leibniz, hG, hg]
  ring

/-- If `g D u` is a total derivative, the mean of `(u D + D u) g` vanishes: the reversible flow
generated by an energy whose gradient is a pointwise function of `u` conserves `∫ u`. -/
theorem I_liePoisson_of_primitive (u g G : R) (hG : m.D G = g * m.D u) : m.I (m.liePoisson u g) = 0 := by
  rw [m.I_liePoisson, mul_comm (m.D u) g, ← hG, m.I_D, neg_zero]

/-- For the quadratic energy the gradient is `u` itself, and `∫ (u D + D u) u = 0`. -/
theorem I_liePoisson_self (u : R) : m.I (m.liePoisson u u) = 0 := by
  have h := m.I_D (u * u)
  rw [m.leibniz, map_add, mul_comm u (m.D u)] at h
  rw [m.I_liePoisson]
  linarith

/-- The pencil `L_u g = α D g + λ (u D g + D (u g))`, with `α` and `λ` fields. -/
def pencil (α lam u g : R) : R := α * m.D g + lam * m.liePoisson u g

/-- **Proposition (The pencil and the dynamics it generates), part (iv), for `φ = 0`.**  With
`Q = ½‖u‖²` the reversible vector field is `L_u u = α D u + 3 λ u D u`: linear advection
`∂ₜu = -c D u` is the member `(α, λ) = (-c, 0)` and inviscid Burgers `∂ₜu = -u D u` the member
`(0, -1/3)`. -/
theorem pencil_self (α lam u : R) :
    m.pencil α lam u u = α * m.D u + 3 * lam * (u * m.D u) := by
  rw [pencil, m.liePoisson_self]
  ring

/-- `L_u 1 = λ D u`.  For `λ = 0` the constant function is in the kernel of the pencil, so `∫ u`
is a Casimir of the constant part `α D`; for `λ ≠ 0` it is not in the kernel. -/
theorem pencil_one (α lam u : R) : m.pencil α lam u 1 = lam * m.D u := by
  rw [pencil, m.liePoisson_one, m.D_one, mul_zero, zero_add]

/-- The pencil is additive in its argument. -/
theorem pencil_add (α lam u g h : R) :
    m.pencil α lam u (g + h) = m.pencil α lam u g + m.pencil α lam u h := by
  simp only [pencil, liePoisson, mul_add, map_add]
  ring

/-- **Proposition (The pencil and the dynamics it generates), part (iv).**  With
`δE/δu = u + p`, where `p = φ'(u)`, the reversible vector field is
`L_u (u + p) = α D u + 3 λ u D u + L_u p`, which is equation (reversible-field). -/
theorem pencil_reversible_field (α lam u p : R) :
    m.pencil α lam u (u + p) = α * m.D u + 3 * lam * (u * m.D u) + m.pencil α lam u p := by
  rw [m.pencil_add, m.pencil_self]

/-- `∫ √u` is a Casimir of the Lie–Poisson operator for `u > 0`: if `u = r²` with `r`
invertible, then the gradient `r⁻¹` of `2 ∫ √u` is in the kernel of `u D + D u`. -/
theorem liePoisson_sq_inv (r rinv : R) (h : r * rinv = 1) :
    m.liePoisson (r * r) rinv = 0 := by
  have hD : r * m.D rinv + m.D r * rinv = 0 := by
    have h1 := m.leibniz r rinv
    rw [h, m.D_one] at h1
    exact h1.symm
  have e : r * r * rinv = r := by linear_combination r * h
  rw [liePoisson, e]
  linear_combination r * hD - (m.D r) * h

/-- For `λ ≠ 0` the pencil is `λ` times the Lie–Poisson operator at the shifted state
`ũ = u + c` with `2 λ c = α` (that is, `c = α / (2 λ)`), `c` constant. -/
theorem pencil_eq_shift (α lam c u g : R) (hc : m.D c = 0) (hα : 2 * lam * c = α) :
    m.pencil α lam u g = lam * m.liePoisson (u + c) g := by
  simp only [pencil, liePoisson, m.leibniz, map_add, hc]
  linear_combination (-(m.D g)) * hα

/-- The bracket `[a, b] = a D b - b D a` of the Lie algebra of which `u D + D u` is the
Lie–Poisson operator. -/
def wb (a b : R) : R := a * m.D b - b * m.D a

/-- The Jacobi identity for `[a, b] = a D b - b D a`. -/
theorem wb_jacobi (a b c : R) :
    m.wb (m.wb a b) c + m.wb (m.wb b c) a + m.wb (m.wb c a) b = 0 := by
  simp only [wb, m.leibniz, map_sub]
  ring

/-- `∑_cyc [a, b] D c = 0`, pointwise. -/
theorem wb_mul_D_cyclic (a b c : R) :
    m.wb a b * m.D c + m.wb b c * m.D a + m.wb c a * m.D b = 0 := by
  simp only [wb]
  ring

/-- The Poisson bracket `{F_a, F_b}(u) = ⟨a, L_u b⟩` of the linear functionals
`F_a(u) = ⟨a, u⟩` and `F_b(u) = ⟨b, u⟩` at the state `u`. -/
def bracket (α lam u a b : R) : ℝ := m.I (a * m.pencil α lam u b)

/-- `{F_a, F_b}(u) = ⟨α, a D b⟩ + ⟨u, λ [a, b]⟩`, for constant `λ`. -/
theorem bracket_eq {lam : R} (hl : m.D lam = 0) (α u a b : R) :
    m.bracket α lam u a b = m.I (α * (a * m.D b)) + m.I (u * (lam * m.wb a b)) := by
  have key : a * m.pencil α lam u b
      = α * (a * m.D b) + u * (lam * m.wb a b) + m.D (lam * (a * (u * b))) := by
    simp only [pencil, liePoisson, wb, m.leibniz, hl]
    ring
  have h : m.I (a * m.pencil α lam u b)
      = m.I (α * (a * m.D b)) + m.I (u * (lam * m.wb a b)) + m.I (m.D (lam * (a * (u * b)))) := by
    rw [key, map_add, map_add]
  rw [bracket, h, m.I_D, add_zero]

/-- The bracket of two linear functionals is affine in the state, with gradient `λ [a, b]`:
`{F_a, F_b}(u) - {F_a, F_b}(u') = ⟨u - u', λ [a, b]⟩`. -/
theorem bracket_sub {lam : R} (hl : m.D lam = 0) (α u u' a b : R) :
    m.bracket α lam u a b - m.bracket α lam u' a b = m.I ((u - u') * (lam * m.wb a b)) := by
  rw [m.bracket_eq hl α u a b, m.bracket_eq hl α u' a b, sub_mul, map_sub]
  ring

/-- **Proposition (The pencil), part (ii), on linear functionals.**  For every `α`, every
constant `λ` and every state `u`, the bracket of the pencil `α D + λ (u D + D u)` satisfies the
Jacobi identity on the linear functionals `F_a`, `F_b`, `F_c`:

  `{{F_a, F_b}, F_c} + {{F_b, F_c}, F_a} + {{F_c, F_a}, F_b} = 0`,

where `{F_a, F_b}` has gradient `λ [a, b]` by `bracket_sub`. -/
theorem pencil_jacobi {lam : R} (hl : m.D lam = 0) (α u a b c : R) :
    m.bracket α lam u (lam * m.wb a b) c + m.bracket α lam u (lam * m.wb b c) a
      + m.bracket α lam u (lam * m.wb c a) b = 0 := by
  have hw : ∀ x y : R, m.wb (lam * x) y = lam * m.wb x y := by
    intro x y
    simp only [wb, m.leibniz, hl]
    ring
  have h1 : α * (lam * m.wb a b * m.D c) + α * (lam * m.wb b c * m.D a)
      + α * (lam * m.wb c a * m.D b) = 0 := by
    linear_combination (α * lam) * m.wb_mul_D_cyclic a b c
  have h2 : u * (lam * (lam * m.wb (m.wb a b) c)) + u * (lam * (lam * m.wb (m.wb b c) a))
      + u * (lam * (lam * m.wb (m.wb c a) b)) = 0 := by
    linear_combination (u * lam * lam) * m.wb_jacobi a b c
  have e1 : m.I (α * (lam * m.wb a b * m.D c)) + m.I (α * (lam * m.wb b c * m.D a))
      + m.I (α * (lam * m.wb c a * m.D b)) = 0 := by
    rw [← map_add, ← map_add, h1, map_zero]
  have e2 : m.I (u * (lam * (lam * m.wb (m.wb a b) c)))
      + m.I (u * (lam * (lam * m.wb (m.wb b c) a)))
      + m.I (u * (lam * (lam * m.wb (m.wb c a) b))) = 0 := by
    rw [← map_add, ← map_add, h2, map_zero]
  rw [m.bracket_eq hl α u (lam * m.wb a b) c, m.bracket_eq hl α u (lam * m.wb b c) a,
    m.bracket_eq hl α u (lam * m.wb c a) b, hw (m.wb a b) c, hw (m.wb b c) a, hw (m.wb c a) b]
  linarith

end MeanDerivation

end PoissonGeneric
