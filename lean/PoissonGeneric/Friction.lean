import PoissonGeneric.Laws

/-!
# The friction operator

Proposition "Symmetry, positivity, pointwise degeneracy".  The friction operator of the paper is

  `M = A Aᵀ`,  `A = D_M 𝖯 Γ`,

where `D_M` maps slot fields to state fields, `Γ` is the coefficient field, and `𝖯` is the
pointwise projector `𝖯(x) = I - ŵ(x) ŵ(x)ᵀ` off `w = D_Mᴴ δE/δz` (`𝖯 = I` where `w = 0`).

* `projOff w` is the projector off a vector `w` of slot space, and `pointwiseProj w` applies it
  at every grid point with `w = w i`;
* `pointwiseProj_symm`, `pointwiseProj_self`: the pointwise projector is self-adjoint for the
  grid-measure pairing and annihilates `w`;
* `frictionFactor_adj`: `Aᵀ = Γᵀ 𝖯 D_Mᴴ`;
* `frictionFactorT_energy_gradient`: `Aᵀ δE/δz = 0`, for every `D_M`, every `Γ` and every state;
* `frictionOp_symm`, `frictionOp_nonneg`, `frictionOp_energy_gradient`: `M` is self-adjoint,
  positive semi-definite, and `M δE/δz = 0`.

Here `D_M` and `Γ` are arbitrary linear maps that have transposes.  The paper's `D_M` is a
Fourier multiplier and its `Γ` a pointwise matrix field; neither property is needed.
-/

noncomputable section

namespace PoissonGeneric

/-! ### The projector off a vector -/

section fibre

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [Pairing F]

/-- The projector off `w`: `x ↦ x - (⟨w, x⟩ / ⟨w, w⟩) w`.  Division by zero is zero in Lean, so
this is the identity when `⟨w, w⟩ = 0`, as in the paper (`𝖯 = I` where `w = 0`). -/
def projOff (w : F) : F →ₗ[ℝ] F where
  toFun x := x - (ip w x / ip w w) • w
  map_add' x y := by
    change (x + y) - (ip w (x + y) / ip w w) • w
      = (x - (ip w x / ip w w) • w) + (y - (ip w y / ip w w) • w)
    rw [ip_add_right, add_div, add_smul]
    abel
  map_smul' c x := by
    change c • x - (ip w (c • x) / ip w w) • w = c • (x - (ip w x / ip w w) • w)
    rw [ip_smul_right, smul_sub, smul_smul, mul_div_assoc]

theorem projOff_apply (w x : F) : projOff w x = x - (ip w x / ip w w) • w := rfl

/-- The projector off `w` is self-adjoint. -/
theorem projOff_symm (w : F) : IsSymmOp (projOff w) := by
  intro x y
  rw [projOff_apply, projOff_apply, ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right,
    ip_comm x w]
  ring

/-- The projector off `w` annihilates `w`. -/
theorem projOff_self [DefinitePairing F] (w : F) : projOff w w = 0 := by
  rw [projOff_apply]
  by_cases h : ip w w = 0
  · have hw : w = 0 := eq_zero_of_ip_self_eq_zero h
    rw [hw, smul_zero, sub_zero]
  · rw [div_self h, one_smul, sub_self]

/-- The range of the projector off `w` is orthogonal to `w`. -/
theorem ip_projOff [DefinitePairing F] (w x : F) : ip w (projOff w x) = 0 := by
  rw [← projOff_symm w w x, projOff_self, ip_zero_left]

/-- The projector off `w` is idempotent. -/
theorem projOff_projOff [DefinitePairing F] (w x : F) :
    projOff w (projOff w x) = projOff w x := by
  rw [projOff_apply w (projOff w x), ip_projOff, zero_div, zero_smul, sub_zero]

end fibre

/-! ### The pointwise projector on slot fields -/

section pointwise

variable {ι : Type*} {F : Type*} [AddCommGroup F] [Module ℝ F] [Pairing F]

/-- The pointwise projector `𝖯`: at each grid point `i`, the projector off `w i`. -/
def pointwiseProj (w : ι → F) : (ι → F) →ₗ[ℝ] (ι → F) where
  toFun f := fun i => projOff (w i) (f i)
  map_add' f g := by
    funext i
    exact map_add (projOff (w i)) (f i) (g i)
  map_smul' c f := by
    funext i
    exact map_smul (projOff (w i)) c (f i)

theorem pointwiseProj_apply (w f : ι → F) (i : ι) :
    pointwiseProj w f i = projOff (w i) (f i) := rfl

/-- The pointwise projector annihilates `w`. -/
theorem pointwiseProj_self [DefinitePairing F] (w : ι → F) : pointwiseProj w w = 0 := by
  funext i
  exact projOff_self (w i)

/-- The pointwise projector is self-adjoint for the grid-measure pairing. -/
theorem pointwiseProj_symm [Fintype ι] (w : ι → F) : IsSymmOp (pointwiseProj w) := by
  intro f g
  rw [grid_ip, grid_ip]
  have e : ∑ i, ip (pointwiseProj w f i) (g i) = ∑ i, ip (f i) (pointwiseProj w g i) :=
    Finset.sum_congr rfl (fun i _ => projOff_symm (w i) (f i) (g i))
  rw [e]

end pointwise

/-! ### The factorized friction operator -/

section friction

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Pairing V]
variable {ι : Type*} [Fintype ι] {F : Type*} [AddCommGroup F] [Module ℝ F] [Pairing F]

/-- The factor `A = D_M 𝖯 Γ` of the friction operator, with `𝖯` the pointwise projector off
`w`. -/
def frictionFactor (Dm : (ι → F) →ₗ[ℝ] V) (Γ : (ι → F) →ₗ[ℝ] (ι → F)) (w : ι → F) :
    (ι → F) →ₗ[ℝ] V :=
  Dm ∘ₗ pointwiseProj w ∘ₗ Γ

/-- The transpose `Aᵀ = Γᵀ 𝖯 D_Mᴴ` of the factor. -/
def frictionFactorT (DmT : V →ₗ[ℝ] (ι → F)) (ΓT : (ι → F) →ₗ[ℝ] (ι → F)) (w : ι → F) :
    V →ₗ[ℝ] (ι → F) :=
  ΓT ∘ₗ pointwiseProj w ∘ₗ DmT

/-- The friction operator `M = A Aᵀ`. -/
def frictionOp (Dm : (ι → F) →ₗ[ℝ] V) (DmT : V →ₗ[ℝ] (ι → F))
    (Γ ΓT : (ι → F) →ₗ[ℝ] (ι → F)) (w : ι → F) : V →ₗ[ℝ] V :=
  frictionFactor Dm Γ w ∘ₗ frictionFactorT DmT ΓT w

variable {Dm : (ι → F) →ₗ[ℝ] V} {DmT : V →ₗ[ℝ] (ι → F)} {Γ ΓT : (ι → F) →ₗ[ℝ] (ι → F)}

/-- `Γᵀ 𝖯 D_Mᴴ` is the transpose of `D_M 𝖯 Γ`, for any `w`. -/
theorem frictionFactor_adj (hD : IsAdjPair Dm DmT) (hΓ : IsAdjPair Γ ΓT) (w : ι → F) :
    IsAdjPair (frictionFactor Dm Γ w) (frictionFactorT DmT ΓT w) := by
  intro f v
  have e1 : ip (frictionFactor Dm Γ w f) v = ip (pointwiseProj w (Γ f)) (DmT v) :=
    hD (pointwiseProj w (Γ f)) v
  have e2 : ip (pointwiseProj w (Γ f)) (DmT v) = ip (Γ f) (pointwiseProj w (DmT v)) :=
    pointwiseProj_symm w (Γ f) (DmT v)
  have e3 : ip (Γ f) (pointwiseProj w (DmT v)) = ip f (frictionFactorT DmT ΓT w v) :=
    hΓ f (pointwiseProj w (DmT v))
  rw [e1, e2, e3]

omit [Fintype ι] [Pairing V] in
/-- **Pointwise degeneracy.**  With `w = D_Mᴴ g`, the transposed factor annihilates `g`:
`Aᵀ g = Γᵀ 𝖯 w = 0`.  For `g = δE/δz` this is `Aᵀ δE/δz = 0`; for the discrete gradient it is
the property used in the theorem "Exact discrete first and second laws". -/
theorem frictionFactorT_energy_gradient [DefinitePairing F] (DmT : V →ₗ[ℝ] (ι → F))
    (ΓT : (ι → F) →ₗ[ℝ] (ι → F)) (g : V) : frictionFactorT DmT ΓT (DmT g) g = 0 := by
  have e : frictionFactorT DmT ΓT (DmT g) g = ΓT (pointwiseProj (DmT g) (DmT g)) := rfl
  rw [e, pointwiseProj_self, map_zero]

/-- **Proposition (Symmetry, positivity, pointwise degeneracy), symmetry.** -/
theorem frictionOp_symm (hD : IsAdjPair Dm DmT) (hΓ : IsAdjPair Γ ΓT) (w : ι → F) :
    IsSymmOp (frictionOp Dm DmT Γ ΓT w) :=
  aat_symm (frictionFactor_adj hD hΓ w)

/-- **Proposition (Symmetry, positivity, pointwise degeneracy), positivity:**
`⟨v, M v⟩ = ‖Aᵀ v‖² ≥ 0`. -/
theorem frictionOp_nonneg (hD : IsAdjPair Dm DmT) (hΓ : IsAdjPair Γ ΓT) (w : ι → F) (v : V) :
    0 ≤ ip v (frictionOp Dm DmT Γ ΓT w v) :=
  aat_nonneg (frictionFactor_adj hD hΓ w) v

omit [Fintype ι] [Pairing V] in
/-- **Proposition (Symmetry, positivity, pointwise degeneracy), degeneracy:** `M δE/δz = 0`
when the projector is built off `w = D_Mᴴ δE/δz`, for every `D_M`, `Γ` and state. -/
theorem frictionOp_energy_gradient [DefinitePairing F] (Dm : (ι → F) →ₗ[ℝ] V)
    (DmT : V →ₗ[ℝ] (ι → F)) (Γ ΓT : (ι → F) →ₗ[ℝ] (ι → F)) (g : V) :
    frictionOp Dm DmT Γ ΓT (DmT g) g = 0 :=
  aat_apply_eq_zero _ (frictionFactorT_energy_gradient DmT ΓT g)

end friction

end PoissonGeneric
