import PoissonGeneric.Laws

/-!
# The entropy is a Casimir

Proposition "The entropy is a Casimir": the state is `z = (u, s)`, the reversible operator has
the block form `L = diag(L_u, 0)`, and the entropy `S[z] = ⟨1, s⟩` is linear with gradient
`δS/δz = (0, 1)`.  Then `L δS/δz = 0` at every state, whatever `L_u` is.

* `blockDiag Sf Lu` is `diag(L_u, 0)` on `U × Sf`;
* `blockDiag_casimir`: it annihilates every vector `(0, c)`;
* `blockDiag_skew`: it is skew-adjoint when `L_u` is;
* `entropy`, `entropy_sub`: the entropy functional is linear, so its discrete gradient is its
  gradient (second identity of Lemma "Discrete gradients").
-/

noncomputable section

namespace PoissonGeneric

section block

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- The block operator `diag(L_u, 0)` on the state space `U × Sf`: it acts on the observed field
`u` and annihilates the entropy density `s`. -/
def blockDiag (Sf : Type*) [AddCommGroup Sf] [Module ℝ Sf] (Lu : U →ₗ[ℝ] U) :
    (U × Sf) →ₗ[ℝ] (U × Sf) :=
  Lu.prodMap (0 : Sf →ₗ[ℝ] Sf)

variable {Sf : Type*} [AddCommGroup Sf] [Module ℝ Sf]

theorem blockDiag_apply (Lu : U →ₗ[ℝ] U) (x : U × Sf) :
    blockDiag Sf Lu x = (Lu x.1, 0) := rfl

/-- **Proposition (The entropy is a Casimir).**  Every operator of block form `diag(L_u, 0)`
annihilates every vector `(0, c)`, in particular `δS/δz = (0, 1)`. -/
theorem blockDiag_casimir (Lu : U →ₗ[ℝ] U) (c : Sf) :
    blockDiag Sf Lu ((0 : U), c) = 0 := by
  rw [blockDiag_apply]
  exact Prod.ext (map_zero Lu) rfl

variable [Pairing U] [Pairing Sf]

/-- `diag(L_u, 0)` is skew-adjoint when `L_u` is. -/
theorem blockDiag_skew {Lu : U →ₗ[ℝ] U} (h : IsSkewOp Lu) : IsSkewOp (blockDiag Sf Lu) := by
  intro x y
  have e1 : ip (blockDiag Sf Lu x) y = ip (Lu x.1) y.1 + ip (0 : Sf) y.2 := rfl
  have e2 : ip x (blockDiag Sf Lu y) = ip x.1 (Lu y.1) + ip x.2 (0 : Sf) := rfl
  have e3 := h x.1 y.1
  rw [e1, e2, ip_zero_left, ip_zero_right]
  linarith

/-- The entropy `S[z] = ⟨1, s⟩`, where `one` is the constant field `1` in the entropy channel. -/
def entropy (one : Sf) (z : U × Sf) : ℝ := ip one z.2

/-- `S[z] = ⟨(0, 1), z⟩`: the gradient of the entropy is `δS/δz = (0, 1)`. -/
theorem entropy_eq_ip (one : Sf) (z : U × Sf) : entropy one z = ip ((0 : U), one) z := by
  change ip one z.2 = ip (0 : U) z.1 + ip one z.2
  rw [ip_zero_left, zero_add]

/-- The entropy is linear, so `⟨δS/δz, z' - z⟩ = S[z'] - S[z]` exactly. -/
theorem entropy_sub (one : Sf) (z z' : U × Sf) :
    ip ((0 : U), one) (z' - z) = entropy one z' - entropy one z := by
  rw [entropy_eq_ip, entropy_eq_ip, ip_sub_right]

end block

end PoissonGeneric
