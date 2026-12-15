import PoissonGeneric.Operators

/-!
# Constant skew operators: the Jacobi identity

The argument in the proof of Proposition "Constant multipliers are Poisson".  For a constant
skew-adjoint `L` the bracket is `{F, G} = ⟨F_z, L G_z⟩`, where `F_z = δF/δz`.  Write `F2`, `G2`,
`H2` for the second variations at the state under consideration; they are self-adjoint.

* `bracket_variation`: when the state moves in the direction `h`, the gradients move by `F2 h`
  and `G2 h`, and the bracket moves by `⟨F2 h, L G_z⟩ + ⟨F_z, L (G2 h)⟩`.  This equals
  `⟨F2 (L G_z) - G2 (L F_z), h⟩`, so the gradient of `{F, G}` is `F2 (L G_z) - G2 (L F_z)`.
* `jacobi_of_constant_skew`: with these gradients,
  `{{F, G}, H} + {{G, H}, F} + {{H, F}, G} = 0`: every second variation appears twice and the two
  terms cancel by its symmetry.

The chain rule that produces `F2 h` from a twice differentiable functional is not formalized; the
two statements are the algebra that follows it.
-/

noncomputable section

namespace PoissonGeneric

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Pairing V]

/-- First variation of the bracket of a constant skew operator: the gradient of
`{F, G} = ⟨F_z, L G_z⟩` is `F2 (L G_z) - G2 (L F_z)`. -/
theorem bracket_variation {L F2 G2 : V →ₗ[ℝ] V} (hL : IsSkewOp L) (hF : IsSymmOp F2)
    (hG : IsSymmOp G2) (gF gG h : V) :
    ip (F2 h) (L gG) + ip gF (L (G2 h)) = ip (F2 (L gG) - G2 (L gF)) h := by
  have e1 : ip (F2 h) (L gG) = ip (F2 (L gG)) h := by
    rw [hF h (L gG), ip_comm h (F2 (L gG))]
  have e2 : ip gF (L (G2 h)) = -ip (G2 (L gF)) h := by
    have a := hL gF (G2 h)
    have b := hG (L gF) h
    linarith
  rw [e1, e2, ip_sub_left]
  ring

/-- **Proposition (Constant multipliers are Poisson).**  The Jacobi identity for the bracket of
a constant operator `L`, with the gradients of the brackets given by `bracket_variation`. -/
theorem jacobi_of_constant_skew {L F2 G2 H2 : V →ₗ[ℝ] V} (hF : IsSymmOp F2) (hG : IsSymmOp G2)
    (hH : IsSymmOp H2) (gF gG gH : V) :
    ip (F2 (L gG) - G2 (L gF)) (L gH) + ip (G2 (L gH) - H2 (L gG)) (L gF)
      + ip (H2 (L gF) - F2 (L gH)) (L gG) = 0 := by
  have a1 : ip (F2 (L gG)) (L gH) = ip (F2 (L gH)) (L gG) := by
    rw [hF (L gG) (L gH), ip_comm (L gG) (F2 (L gH))]
  have a2 : ip (G2 (L gF)) (L gH) = ip (G2 (L gH)) (L gF) := by
    rw [hG (L gF) (L gH), ip_comm (L gF) (G2 (L gH))]
  have a3 : ip (H2 (L gG)) (L gF) = ip (H2 (L gF)) (L gG) := by
    rw [hH (L gG) (L gF), ip_comm (L gG) (H2 (L gF))]
  rw [ip_sub_left, ip_sub_left, ip_sub_left]
  linarith

end PoissonGeneric
