import PoissonGeneric.Laws

/-!
# Reflections and changes of variables: the linear-algebra steps

Two steps of linear algebra from the proofs of Propositions "Onsager factorization and transport
separation" and "Pullback structures".  They do not prove these propositions: the first also needs
the behaviour of Fourier multipliers and pointwise maps under the reflection `x ↦ -x`, the second
the chain rule and the invariance of the Jacobi identity under a change of variables.

* `friction_conj`: if the factor at the reflected state is `A' = R A U` with `U` an involution of
  slot space, then `A' A'ᵀ = R (A Aᵀ) R`, i.e. `M(Rz) = R M(z) R`;
* `irreversible_field_even`: if `M' = R M R` and `R δS/δz = δS/δz`, then
  `M' δS/δz = R (M δS/δz)`: the irreversible vector field is even;
* `pullback_casimir_iff`: with `T = Dφ` and `Tt` its transpose,
  `L_φ = T⁻¹ L T⁻ᵀ` annihilates `Tᵀ g` if and only if `L` annihilates `g`.
-/

noncomputable section

namespace PoissonGeneric

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- `(R A U) (U Aᵀ R) = R (A Aᵀ) R` when `U U = 1`. -/
theorem friction_conj {A : W →ₗ[ℝ] V} {At : V →ₗ[ℝ] W} {R : V →ₗ[ℝ] V} {U : W →ₗ[ℝ] W}
    (hU : ∀ w : W, U (U w) = w) :
    (R ∘ₗ A ∘ₗ U) ∘ₗ (U ∘ₗ At ∘ₗ R) = R ∘ₗ (A ∘ₗ At) ∘ₗ R := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply]
  rw [hU]

/-- If `M' = R M R` and the reflection fixes `gS`, then `M' gS = R (M gS)`. -/
theorem irreversible_field_even {M M' R : V →ₗ[ℝ] V} (hM : M' = R ∘ₗ M ∘ₗ R) {gS : V}
    (hS : R gS = gS) : M' gS = R (M gS) := by
  rw [hM, LinearMap.comp_apply, LinearMap.comp_apply, hS]

/-- Casimirs correspond under a change of variables: `T⁻¹ L T⁻ᵀ (Tᵀ g) = 0 ↔ L g = 0`. -/
theorem pullback_casimir_iff (T Tt : V ≃ₗ[ℝ] V) (L : V →ₗ[ℝ] V) (g : V) :
    (T.symm.toLinearMap ∘ₗ L ∘ₗ Tt.symm.toLinearMap) (Tt g) = 0 ↔ L g = 0 := by
  have e : (T.symm.toLinearMap ∘ₗ L ∘ₗ Tt.symm.toLinearMap) (Tt g) = T.symm (L g) := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [e]
  exact T.symm.map_eq_zero_iff

end PoissonGeneric
