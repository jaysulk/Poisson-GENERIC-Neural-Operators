import PoissonGeneric.DiscreteGradient

/-!
# The model: structure for arbitrary parameters

Proposition "Structure for arbitrary parameters", assembled from the previous files.  The state
space is `U × Sf` (observed field and entropy density), the slot fields are functions on the grid
`ι` with values in the slot space `F`, and

* `L = diag(L_u, 0)` with `L_u` skew-adjoint (`pencil_skew`, `waveOp_skew`),
* `M = A Aᵀ` with `A = D_M 𝖯 Γ`, `𝖯` the pointwise projector off `w = D_Mᴴ δE/δz`,
* `δS/δz = (0, 1)`.

Then, for every `L_u`, `D_M`, `Γ` and every energy gradient `gE = δE/δz`, the hypotheses of the
two laws hold (`model_metriplectic`).  In the paper the operators depend on the learned
parameters `(θ, η, ϑ, α, λ, d, b, b')`; here they are arbitrary linear maps subject only to
"`L_u` is skew" and "`D_M` and `Γ` have transposes", so the statement covers every parameter
value and every state.

`model_first_law` and `model_second_law` are the two laws in algebraic form;
`model_energy_conserved` and `model_entropy_production` are the forms with time derivatives.
-/

noncomputable section

namespace PoissonGeneric

section model

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [Pairing U]
variable {Sf : Type*} [AddCommGroup Sf] [Module ℝ Sf] [Pairing Sf]
variable {ι : Type*} [Fintype ι] {F : Type*} [AddCommGroup F] [Module ℝ F] [Pairing F]
  [DefinitePairing F]

/-- **Proposition (Structure for arbitrary parameters).**  For any skew `L_u`, any `D_M` and `Γ`
with transposes, any energy gradient `gE` and any state: `L = diag(L_u, 0)` is skew-adjoint,
`M = A Aᵀ` with `A = D_M 𝖯 Γ`, `L (0, 1) = 0`, and `Aᵀ gE = 0`. -/
theorem model_metriplectic {Lu : U →ₗ[ℝ] U} (hLu : IsSkewOp Lu)
    {Dm : (ι → F) →ₗ[ℝ] (U × Sf)} {DmT : (U × Sf) →ₗ[ℝ] (ι → F)} (hD : IsAdjPair Dm DmT)
    {Γ ΓT : (ι → F) →ₗ[ℝ] (ι → F)} (hΓ : IsAdjPair Γ ΓT) (gE : U × Sf) (one : Sf) :
    Metriplectic (blockDiag Sf Lu) (frictionFactor Dm Γ (DmT gE))
      (frictionFactorT DmT ΓT (DmT gE)) gE ((0 : U), one) where
  skew := blockDiag_skew hLu
  adjoint := frictionFactor_adj hD hΓ (DmT gE)
  casimir := blockDiag_casimir Lu one
  degenerate := frictionFactorT_energy_gradient DmT ΓT gE

/-- First law for the model, algebraic form: `⟨δE/δz, L δE/δz + M δS/δz⟩ = 0`. -/
theorem model_first_law {Lu : U →ₗ[ℝ] U} (hLu : IsSkewOp Lu)
    {Dm : (ι → F) →ₗ[ℝ] (U × Sf)} {DmT : (U × Sf) →ₗ[ℝ] (ι → F)} (hD : IsAdjPair Dm DmT)
    {Γ ΓT : (ι → F) →ₗ[ℝ] (ι → F)} (hΓ : IsAdjPair Γ ΓT) (gE : U × Sf) (one : Sf) :
    ip gE (blockDiag Sf Lu gE + frictionOp Dm DmT Γ ΓT (DmT gE) ((0 : U), one)) = 0 :=
  (model_metriplectic hLu hD hΓ gE one).first_law

/-- Second law for the model, algebraic form:
`⟨δS/δz, L δE/δz + M δS/δz⟩ = ‖Aᵀ δS/δz‖² ≥ 0`. -/
theorem model_second_law {Lu : U →ₗ[ℝ] U} (hLu : IsSkewOp Lu)
    {Dm : (ι → F) →ₗ[ℝ] (U × Sf)} {DmT : (U × Sf) →ₗ[ℝ] (ι → F)} (hD : IsAdjPair Dm DmT)
    {Γ ΓT : (ι → F) →ₗ[ℝ] (ι → F)} (hΓ : IsAdjPair Γ ΓT) (gE : U × Sf) (one : Sf) :
    ip ((0 : U), one) (blockDiag Sf Lu gE + frictionOp Dm DmT Γ ΓT (DmT gE) ((0 : U), one))
        = ip (frictionFactorT DmT ΓT (DmT gE) ((0 : U), one))
            (frictionFactorT DmT ΓT (DmT gE) ((0 : U), one)) ∧
      0 ≤ ip (frictionFactorT DmT ΓT (DmT gE) ((0 : U), one))
            (frictionFactorT DmT ΓT (DmT gE) ((0 : U), one)) :=
  ⟨(model_metriplectic hLu hD hΓ gE one).second_law, ip_self_nonneg _⟩

end model

/-! ### Along a trajectory -/

section trajectory

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [Pairing U]
variable {Sf : Type*} [NormedAddCommGroup Sf] [NormedSpace ℝ Sf] [Pairing Sf]
variable {ι : Type*} [Fintype ι] {F : Type*} [AddCommGroup F] [Module ℝ F] [Pairing F]
  [DefinitePairing F]

/-- **Equation (laws), first law.**  Along a trajectory `z(t)` of the model with
`∂ₜ z = L δE/δz + M(z) δS/δz` at time `t`, where `gE` is the gradient of `E` at `z(t)`:
`dE/dt = 0`. -/
theorem model_energy_conserved {Lu : U →ₗ[ℝ] U} (hLu : IsSkewOp Lu)
    {Dm : (ι → F) →ₗ[ℝ] (U × Sf)} {DmT : (U × Sf) →ₗ[ℝ] (ι → F)} (hD : IsAdjPair Dm DmT)
    {Γ ΓT : (ι → F) →ₗ[ℝ] (ι → F)} (hΓ : IsAdjPair Γ ΓT) (gE : U × Sf) (one : Sf)
    {E : U × Sf → ℝ} {E' : (U × Sf) →L[ℝ] ℝ} {z : ℝ → U × Sf} {t : ℝ}
    (hE : HasFDerivAt E E' (z t)) (hgrad : ∀ v : U × Sf, E' v = ip gE v)
    (hz : HasDerivAt z
      (blockDiag Sf Lu gE + frictionOp Dm DmT Γ ΓT (DmT gE) ((0 : U), one)) t) :
    HasDerivAt (fun τ => E (z τ)) 0 t :=
  (model_metriplectic hLu hD hΓ gE one).hasDerivAt_energy hE hgrad hz

/-- **Equation (laws), second law.**  Along the same trajectory the entropy `S[z] = ⟨1, s⟩`
satisfies `dS/dt = ‖Aᵀ δS/δz‖²`, which is non-negative. -/
theorem model_entropy_production {Lu : U →ₗ[ℝ] U} (hLu : IsSkewOp Lu)
    {Dm : (ι → F) →ₗ[ℝ] (U × Sf)} {DmT : (U × Sf) →ₗ[ℝ] (ι → F)} (hD : IsAdjPair Dm DmT)
    {Γ ΓT : (ι → F) →ₗ[ℝ] (ι → F)} (hΓ : IsAdjPair Γ ΓT) (gE : U × Sf) (one : Sf)
    {S' : (U × Sf) →L[ℝ] ℝ} {z : ℝ → U × Sf} {t : ℝ}
    (hS : HasFDerivAt (entropy one) S' (z t))
    (hgrad : ∀ v : U × Sf, S' v = ip ((0 : U), one) v)
    (hz : HasDerivAt z
      (blockDiag Sf Lu gE + frictionOp Dm DmT Γ ΓT (DmT gE) ((0 : U), one)) t) :
    HasDerivAt (fun τ => entropy one (z τ))
        (ip (frictionFactorT DmT ΓT (DmT gE) ((0 : U), one))
          (frictionFactorT DmT ΓT (DmT gE) ((0 : U), one))) t ∧
      0 ≤ ip (frictionFactorT DmT ΓT (DmT gE) ((0 : U), one))
          (frictionFactorT DmT ΓT (DmT gE) ((0 : U), one)) :=
  ⟨(model_metriplectic hLu hD hΓ gE one).hasDerivAt_entropy hS hgrad hz, ip_self_nonneg _⟩

end trajectory

end PoissonGeneric
