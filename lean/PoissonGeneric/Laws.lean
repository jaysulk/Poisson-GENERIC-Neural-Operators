import PoissonGeneric.Operators

/-!
# The two laws

Theorem "Metriplectic structure and the two laws" and the last sentence of Proposition "Structure
for arbitrary parameters": if

* `L` is skew-adjoint,
* `M = A Aᵀ`,
* `L (δS/δz) = 0` (the entropy is a Casimir of `L`), and
* `Aᵀ (δE/δz) = 0` (which gives `M (δE/δz) = 0`),

then along `∂ₜ z = L δE/δz + M δS/δz`

  `dE/dt = 0`  and  `dS/dt = ‖Aᵀ δS/δz‖² ≥ 0`.

The four hypotheses are collected in the structure `Metriplectic`.  The algebraic form of the laws
is `Metriplectic.first_law` and `Metriplectic.second_law`; the form with time derivatives is
`Metriplectic.hasDerivAt_energy` and `Metriplectic.hasDerivAt_entropy`.

The statement that `L` satisfies the Jacobi identity is not part of this file; see `Pencil.lean`
for what is proved about it.
-/

noncomputable section

namespace PoissonGeneric

section algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Pairing V]
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [Pairing W]

/-! ### Operators of the form `A Aᵀ` -/

/-- `⟨x, A Aᵀ y⟩ = ⟨Aᵀ x, Aᵀ y⟩`. -/
theorem aat_ip {A : W →ₗ[ℝ] V} {At : V →ₗ[ℝ] W} (hA : IsAdjPair A At) (x y : V) :
    ip x ((A ∘ₗ At) y) = ip (At x) (At y) := by
  have h := hA (At y) x
  rw [ip_comm (A (At y)) x, ip_comm (At y) (At x)] at h
  exact h

/-- `A Aᵀ` is self-adjoint. -/
theorem aat_symm {A : W →ₗ[ℝ] V} {At : V →ₗ[ℝ] W} (hA : IsAdjPair A At) :
    IsSymmOp (A ∘ₗ At) := by
  intro x y
  have e1 : ip ((A ∘ₗ At) x) y = ip (At x) (At y) := hA (At x) y
  rw [e1, aat_ip hA x y]

/-- `A Aᵀ` is positive semi-definite: `⟨v, A Aᵀ v⟩ = ‖Aᵀ v‖² ≥ 0`. -/
theorem aat_nonneg {A : W →ₗ[ℝ] V} {At : V →ₗ[ℝ] W} (hA : IsAdjPair A At) (x : V) :
    0 ≤ ip x ((A ∘ₗ At) x) := by
  rw [aat_ip hA x x]
  exact ip_self_nonneg (At x)

omit [Pairing V] [Pairing W] in
/-- If `Aᵀ g = 0` then `A Aᵀ g = 0`. -/
theorem aat_apply_eq_zero (A : W →ₗ[ℝ] V) {At : V →ₗ[ℝ] W} {g : V} (h : At g = 0) :
    (A ∘ₗ At) g = 0 := by
  rw [LinearMap.comp_apply, h, map_zero]

/-! ### The laws in algebraic form -/

/-- First law: with `L` skew, `M` self-adjoint and `M gE = 0`, the energy gradient is orthogonal
to the vector field `L gE + M gS`. -/
theorem energy_rate {L M : V →ₗ[ℝ] V} (hL : IsSkewOp L) (hM : IsSymmOp M) {gE gS : V}
    (hdeg : M gE = 0) : ip gE (L gE + M gS) = 0 := by
  have h1 : ip gE (L gE) = 0 := hL.ip_self gE
  have h2 : ip gE (M gS) = 0 := by
    rw [← hM gE gS, hdeg, ip_zero_left]
  rw [ip_add_right, h1, h2, add_zero]

/-- A Casimir gradient is orthogonal to every reversible vector field: if `L gC = 0` then
`⟨gC, L g⟩ = 0`. -/
theorem casimir_rate {L : V →ₗ[ℝ] V} (hL : IsSkewOp L) {gC : V} (hC : L gC = 0) (g : V) :
    ip gC (L g) = 0 := by
  have h := hL gC g
  rw [hC, ip_zero_left] at h
  linarith

/-- Second law: with `L` skew and `L gS = 0`, only the friction operator changes the entropy. -/
theorem entropy_rate {L M : V →ₗ[ℝ] V} (hL : IsSkewOp L) {gE gS : V} (hcas : L gS = 0) :
    ip gS (L gE + M gS) = ip gS (M gS) := by
  rw [ip_add_right, casimir_rate hL hcas gE, zero_add]

/-- The structural hypotheses of the theorem "Metriplectic structure and the two laws", at a
fixed state: `L` is the reversible operator, `A` the factor of the friction operator `M = A Aᵀ`
with transpose `At`, `gE = δE/δz` and `gS = δS/δz`. -/
structure Metriplectic (L : V →ₗ[ℝ] V) (A : W →ₗ[ℝ] V) (At : V →ₗ[ℝ] W) (gE gS : V) : Prop where
  /-- `L` is skew-adjoint. -/
  skew : IsSkewOp L
  /-- `At` is the transpose of `A`. -/
  adjoint : IsAdjPair A At
  /-- First degeneracy: the entropy gradient is in the kernel of `L`. -/
  casimir : L gS = 0
  /-- Second degeneracy, in factored form: `Aᵀ δE/δz = 0`. -/
  degenerate : At gE = 0

namespace Metriplectic

variable {L : V →ₗ[ℝ] V} {A : W →ₗ[ℝ] V} {At : V →ₗ[ℝ] W} {gE gS : V}

/-- `M = A Aᵀ` is self-adjoint. -/
theorem friction_symm (h : Metriplectic L A At gE gS) : IsSymmOp (A ∘ₗ At) :=
  aat_symm h.adjoint

/-- `M = A Aᵀ` is positive semi-definite. -/
theorem friction_nonneg (h : Metriplectic L A At gE gS) (x : V) : 0 ≤ ip x ((A ∘ₗ At) x) :=
  aat_nonneg h.adjoint x

/-- Second degeneracy: `M δE/δz = 0`. -/
theorem friction_energy (h : Metriplectic L A At gE gS) : (A ∘ₗ At) gE = 0 :=
  aat_apply_eq_zero A h.degenerate

/-- **First law, algebraic form:** `⟨δE/δz, L δE/δz + M δS/δz⟩ = 0`. -/
theorem first_law (h : Metriplectic L A At gE gS) : ip gE (L gE + (A ∘ₗ At) gS) = 0 :=
  energy_rate h.skew h.friction_symm h.friction_energy

/-- **Second law, algebraic form:** `⟨δS/δz, L δE/δz + M δS/δz⟩ = ‖Aᵀ δS/δz‖²`. -/
theorem second_law (h : Metriplectic L A At gE gS) :
    ip gS (L gE + (A ∘ₗ At) gS) = ip (At gS) (At gS) := by
  rw [entropy_rate h.skew h.casimir, aat_ip h.adjoint]

/-- The entropy production is non-negative. -/
theorem entropy_production_nonneg (h : Metriplectic L A At gE gS) :
    0 ≤ ip gS (L gE + (A ∘ₗ At) gS) := by
  rw [h.second_law]
  exact ip_self_nonneg (At gS)

end Metriplectic

end algebra

/-! ### The laws along a trajectory

Here the state space is a normed space, so that time derivatives make sense.  The functional
derivative `δE/δz = gE` enters as the hypothesis that the Fréchet derivative `E'` of `E` at the
current state is `v ↦ ⟨gE, v⟩`. -/

section calculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Pairing V]
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [Pairing W]
variable {L : V →ₗ[ℝ] V} {A : W →ₗ[ℝ] V} {At : V →ₗ[ℝ] W} {gE gS : V}

/-- **First law:** `dE/dt = 0` at any time `t` at which the trajectory `z` satisfies
`∂ₜ z = L δE/δz + M δS/δz`. -/
theorem Metriplectic.hasDerivAt_energy (h : Metriplectic L A At gE gS)
    {E : V → ℝ} {E' : V →L[ℝ] ℝ} {z : ℝ → V} {t : ℝ}
    (hE : HasFDerivAt E E' (z t)) (hgrad : ∀ v : V, E' v = ip gE v)
    (hz : HasDerivAt z (L gE + (A ∘ₗ At) gS) t) :
    HasDerivAt (fun τ => E (z τ)) 0 t := by
  have h1 := hE.comp_hasDerivAt t hz
  have h0 : E' (L gE + (A ∘ₗ At) gS) = 0 := by
    rw [hgrad]
    exact h.first_law
  exact h1.congr_deriv h0

/-- **Second law:** `dS/dt = ‖Aᵀ δS/δz‖²` at any time `t` at which the trajectory `z` satisfies
`∂ₜ z = L δE/δz + M δS/δz`.  The right-hand side is non-negative by `ip_self_nonneg`. -/
theorem Metriplectic.hasDerivAt_entropy (h : Metriplectic L A At gE gS)
    {S : V → ℝ} {S' : V →L[ℝ] ℝ} {z : ℝ → V} {t : ℝ}
    (hS : HasFDerivAt S S' (z t)) (hgrad : ∀ v : V, S' v = ip gS v)
    (hz : HasDerivAt z (L gE + (A ∘ₗ At) gS) t) :
    HasDerivAt (fun τ => S (z τ)) (ip (At gS) (At gS)) t := by
  have h1 := hS.comp_hasDerivAt t hz
  have h0 : S' (L gE + (A ∘ₗ At) gS) = ip (At gS) (At gS) := by
    rw [hgrad]
    exact h.second_law
  exact h1.congr_deriv h0

/-- Every Casimir of `L` is invariant under the reversible flow `∂ₜ z = L δE/δz`. -/
theorem hasDerivAt_casimir_of_reversible (hL : IsSkewOp L) {gC : V} (hC : L gC = 0)
    {C : V → ℝ} {C' : V →L[ℝ] ℝ} {z : ℝ → V} {t : ℝ}
    (hCd : HasFDerivAt C C' (z t)) (hgrad : ∀ v : V, C' v = ip gC v)
    (hz : HasDerivAt z (L gE) t) :
    HasDerivAt (fun τ => C (z τ)) 0 t := by
  have h1 := hCd.comp_hasDerivAt t hz
  have h0 : C' (L gE) = 0 := by
    rw [hgrad]
    exact casimir_rate hL hC gE
  exact h1.congr_deriv h0

end calculus

end PoissonGeneric
