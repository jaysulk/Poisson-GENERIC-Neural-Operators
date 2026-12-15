import PoissonGeneric

/-!
# Axiom audit

Prints the axioms on which each main theorem depends.  The continuous-integration workflow runs
this file and fails if any theorem depends on `sorryAx` or on an axiom other than the three
standard axioms of Lean and Mathlib (`propext`, `Classical.choice`, `Quot.sound`).
-/

open PoissonGeneric

-- Skewness of the reversible operator
#print axioms pencil_skew
#print axioms grid_pencil_skew
#print axioms waveOp_skew
#print axioms mulOp_symm

-- Constant skew operators
#print axioms bracket_variation
#print axioms jacobi_of_constant_skew

-- Casimir entropy
#print axioms blockDiag_casimir
#print axioms blockDiag_skew
#print axioms entropy_sub

-- Friction operator
#print axioms projOff_symm
#print axioms projOff_self
#print axioms pointwiseProj_symm
#print axioms pointwiseProj_self
#print axioms frictionFactor_adj
#print axioms frictionFactorT_energy_gradient
#print axioms frictionOp_symm
#print axioms frictionOp_nonneg
#print axioms frictionOp_energy_gradient

-- The two laws
#print axioms Metriplectic.first_law
#print axioms Metriplectic.second_law
#print axioms Metriplectic.hasDerivAt_energy
#print axioms Metriplectic.hasDerivAt_entropy
#print axioms hasDerivAt_casimir_of_reversible
#print axioms model_metriplectic
#print axioms model_first_law
#print axioms model_second_law
#print axioms model_energy_conserved
#print axioms model_entropy_production

-- Discrete gradients and the exact discrete laws
#print axioms gonzalez_ip
#print axioms discrete_laws
#print axioms discrete_entropy_nondecreasing
#print axioms discrete_laws_model
#print axioms discrete_trajectory

-- The pencil in the continuum
#print axioms MeanDerivation.I_mul_D
#print axioms MeanDerivation.liePoisson_skew
#print axioms MeanDerivation.liePoisson_self
#print axioms MeanDerivation.liePoisson_one
#print axioms MeanDerivation.liePoisson_total_derivative
#print axioms MeanDerivation.I_liePoisson_of_primitive
#print axioms MeanDerivation.I_liePoisson_self
#print axioms MeanDerivation.pencil_self
#print axioms MeanDerivation.pencil_one
#print axioms MeanDerivation.pencil_total_derivative
#print axioms MeanDerivation.I_pencil_of_primitive
#print axioms MeanDerivation.pencil_reversible_field
#print axioms MeanDerivation.liePoisson_sq_inv
#print axioms MeanDerivation.pencil_eq_shift
#print axioms MeanDerivation.wb_jacobi
#print axioms MeanDerivation.bracket_eq
#print axioms MeanDerivation.bracket_sub
#print axioms MeanDerivation.pencil_jacobi

-- Bounded mechanical energy
#print axioms mech_plus_potential_le
#print axioms mech_le_of_potential_ge
#print axioms coercive_bound
#print axioms root_bound
#print axioms bounded_mechanical_energy
#print axioms abs_mean_le_sqrt_mean_sq
#print axioms potential_lower_bound

-- Representability
#print axioms projOff_of_ip_eq_zero
#print axioms projOff_smul_self
#print axioms heat_column_orthogonal
#print axioms wave_column_orthogonal
#print axioms column_parallel
#print axioms MeanDerivation.heat_adjoint
#print axioms MeanDerivation.heat_degenerate
#print axioms MeanDerivation.heat_entropy_production
#print axioms wave_degenerate
#print axioms wave_entropy_production
#print axioms heat_admissible

-- Linear-algebra steps for the reflection and pullback propositions
#print axioms friction_conj
#print axioms irreversible_field_even
#print axioms pullback_casimir_iff
