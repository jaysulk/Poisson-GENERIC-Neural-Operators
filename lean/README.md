# Lean 4 proofs for "Poisson-GENERIC Neural Operators"

This folder contains machine-checked proofs, in Lean 4 with Mathlib, of the structural statements
of the paper: skewness of the reversible operator, the Casimir entropy, the factorized friction
operator with its pointwise projector, the two laws, discrete gradients and the exact discrete
laws, the pencil `αD + λ(uD + Du)` in the continuum, the energy bound, and the computations in
the representability proof.

Every theorem in `PoissonGeneric/` is checked by the Lean kernel. No proof uses `sorry`, and the
only axioms are the three standard ones of Lean and Mathlib (`propext`, `Classical.choice`,
`Quot.sound`). The GitHub workflow `.github/workflows/lean.yml` rebuilds the proofs on every
change and fails if either condition is violated.

Not every statement of the paper is formalized. The table below says, for each statement, what is
checked and what is not. In short: the algebraic statements are checked in full; the Jacobi
identity is checked for constant operators and, for the pencil, on linear functionals in the
continuum; statements that rest on Fourier analysis on the grid (aliasing, band limits,
resolution independence) are not formalized. The Python implementation of the model is not
verified by these proofs.

## Checking the proofs

Requires [elan](https://github.com/leanprover/elan). The versions are pinned: Lean `v4.36.0`
(`lean-toolchain`) and Mathlib `v4.36.0` (`lake-manifest.json`).

```
cd lean
lake exe cache get      # download the compiled Mathlib
lake build              # check all proofs
lake env lean Audit.lean   # print the axioms used by each main theorem
```

## Setting

The paper uses the normalized `L²` inner product `⟨f, g⟩ = |Ω|⁻¹ ∫ f·g` and, on an `N`-point
grid, the same expression with a grid sum divided by `N`. The proofs use only that this bracket is
bilinear, symmetric and satisfies `⟨x, x⟩ ≥ 0`. The class `Pairing` (`Pairing.lean`) records
these properties, with three instances: every real inner product space of Mathlib, products such
as the state space `z = (u, s)`, and fields on a finite grid with the grid-measure pairing. A
statement proved for a `Pairing` therefore holds in the continuum and on the grid.

Operators are linear maps. The learned operators of the paper enter through the properties the
proofs use: `L_u` is skew-adjoint, and `D_M` and `Γ` have transposes. The theorems hold for all
operators with these properties, hence for every value of the parameters and every state.

For the pencil (`Pencil.lean`) the setting is the formal calculus of variations: a commutative
ring of fields with a derivation `D` (the derivative `∑ₐ ∂ₐ`) and a mean `I` with `I(Df) = 0`.
This models smooth periodic fields. It does not model the grid, where the spectral derivative
satisfies the Leibniz rule only on the alias-free band.

## What is checked

Statements are named as in the paper. "Hypothesis" means that the property enters the Lean
theorem as an assumption and is not proved.

| Statement of the paper | Checked in Lean | Lean theorems | Not formalized |
|---|---|---|---|
| **Proposition (The pencil and the dynamics it generates)**, (i) skew-adjointness | `αD + λP(uD + Du)P` is skew for all `α`, `λ`, for any skew `D`, self-adjoint multiplication by `u` and self-adjoint `P`; multiplication by a field is self-adjoint on the grid; in the continuum `D` and `uD + Du` are skew by integration by parts | `pencil_skew`, `grid_pencil_skew`, `mulOp_symm`, `MeanDerivation.I_mul_D`, `MeanDerivation.liePoisson_skew` | Hypotheses: the spectral derivative is skew and the 2/3-rule projector is self-adjoint |
| (ii) Poisson property | Jacobi identity for the pencil on linear functionals, for every `α`, every constant `λ` and every state, in the continuum; the pencil is `λ` times the Lie–Poisson operator at a shifted state | `MeanDerivation.pencil_jacobi`, `MeanDerivation.bracket_sub`, `MeanDerivation.wb_jacobi`, `MeanDerivation.pencil_eq_shift` | Reduction from `C²` functionals to linear ones; the grid statement for alias-free gradients |
| (iii) Casimirs | `L(0,1) = 0`; `L_u 1 = λDu`; `∫√u` is a Casimir of `uD + Du`; `(uD + Du)g(u)` and `L_u g(u)` are total derivatives, so the reversible flow conserves `∫u` | `blockDiag_casimir`, `MeanDerivation.pencil_one`, `MeanDerivation.liePoisson_sq_inv`, `MeanDerivation.liePoisson_total_derivative`, `MeanDerivation.pencil_total_derivative`, `MeanDerivation.I_pencil_of_primitive` | The size of the aliasing error on the grid. Hypothesis: the chain rule `D G(u) = G'(u) Du` |
| (iv) reversible vector field | `L_u(u + φ'(u)) = αDu + 3λuDu + L_uφ'(u)` | `MeanDerivation.pencil_self`, `MeanDerivation.pencil_reversible_field` | |
| **Proposition (Structure for arbitrary parameters)** | `L` skew, `M = AAᵀ` self-adjoint and positive semi-definite, `L δS/δz = 0`, `M δE/δz = 0`, hence `dE/dt = 0` and `dS/dt = ‖Aᵀ δS/δz‖² ≥ 0` | `model_metriplectic`, `model_first_law`, `model_second_law`, `model_energy_conserved`, `model_entropy_production` | The Poisson property, see (ii) |
| **Proposition (Constant multipliers are Poisson)** | The gradient of `{F, G}` for a constant skew `L`, and the cancellation that gives the Jacobi identity; the wave block is skew | `bracket_variation`, `jacobi_of_constant_skew`, `waveOp_skew` | The chain rule that defines the second variations |
| **Proposition (The pencil)** | Parts (i) and (ii) as above | as above | Part (iii) (the grid) and the classification of compatible multipliers |
| **Proposition (The entropy is a Casimir)** | In full | `blockDiag_casimir`, `blockDiag_skew` | |
| **Proposition (Symmetry, positivity, pointwise degeneracy)** | In full, for arbitrary `D_M` and `Γ` with transposes | `frictionOp_symm`, `frictionOp_nonneg`, `frictionOp_energy_gradient`, `pointwiseProj_symm`, `pointwiseProj_self`, `frictionFactor_adj` | That `D_M` maps real fields to real fields |
| **Proposition (Onsager factorization and transport separation)** | Two steps of linear algebra only: `(RAU)(UAᵀR) = R(AAᵀ)R`, and evenness of `M δS/δz` | `friction_conj`, `irreversible_field_even` | The proposition itself: the behaviour of `D_M`, `𝖯`, `Γ` and `δE/δz` under reflection, and the parity of the reversible field |
| **Proposition (Representability)** | The flux column of `Γ` is orthogonal to `w` and the other column is parallel to it (heat and wave); `C` is the transpose of `Cᵀ`, `Cᵀ δE/δz = 0`, and `CCᵀ(0,1) = (D(νDu), ν(Du)²/T)` for heat and `(−γv, γv²/T)` for the wave; under the three displayed conditions a constant `κ` exists for which all coefficients respect the bound `1/r` | `heat_column_orthogonal`, `wave_column_orthogonal`, `column_parallel`, `projOff_of_ip_eq_zero`, `projOff_smul_self`, `MeanDerivation.heat_adjoint`, `MeanDerivation.heat_degenerate`, `MeanDerivation.heat_entropy_production`, `wave_degenerate`, `wave_entropy_production`, `heat_admissible` | That `D_M 𝖯 Γ` assembled on the grid equals `C` (Fourier symbols, band condition); inversion of the saturation; several space dimensions; the numerical values for the 1D band |
| **Theorem (Metriplectic structure and the two laws)** | Both laws, in algebraic form and with time derivatives; invariance of Casimirs under the reversible flow | `Metriplectic.first_law`, `Metriplectic.second_law`, `Metriplectic.hasDerivAt_energy`, `Metriplectic.hasDerivAt_entropy`, `hasDerivAt_casimir_of_reversible` | The Poisson property, see (ii) |
| **Theorem (Bounded mechanical energy)** | The chain of inequalities for a scalar field, including the Cauchy–Schwarz step on a grid and the bound by the larger root; the alternative bound; the form with the constant `K` used for the wave | `mech_plus_potential_le`, `potential_lower_bound`, `coercive_bound`, `root_bound`, `bounded_mechanical_energy`, `mech_le_of_potential_ge`, `discrete_trajectory` | Vector-valued fields (`λ_max(A)`); for the wave the Poincaré inequality and the conservation of the mean of `q` are hypotheses |
| **Lemma (Discrete gradients)** | In full | `gonzalez_ip`, `entropy_sub`, `blockDiag_casimir` | |
| **Theorem (Exact discrete first and second laws)** | In full, in abstract form and for the model | `discrete_laws`, `discrete_entropy_nondecreasing`, `discrete_laws_model` | Existence of a solution of the implicit equation is assumed, as in the paper |
| **Proposition (Pullback structures)** | The Casimir correspondence `L_φ(Tᵀg) = 0 ⟺ Lg = 0` | `pullback_casimir_iff` | That the pullback of a Poisson operator is Poisson; the chain rule |
| **Proposition (Resolution and dimension independence)** | Nothing | | All of it (the paper gives a proof sketch) |

The remarks of the paper are not formalized.

## Files

| File | Content |
|---|---|
| `PoissonGeneric/Pairing.lean` | The class `Pairing` and its instances |
| `PoissonGeneric/Operators.lean` | Skew-adjoint and self-adjoint operators; skewness of the pencil and of the wave block |
| `PoissonGeneric/ConstantPoisson.lean` | The Jacobi identity for constant skew operators |
| `PoissonGeneric/Laws.lean` | The structure `Metriplectic` and the two laws |
| `PoissonGeneric/Casimir.lean` | Block form `diag(L_u, 0)` and the entropy functional |
| `PoissonGeneric/Friction.lean` | The pointwise projector and the friction operator `M = AAᵀ` |
| `PoissonGeneric/DiscreteGradient.lean` | The Gonzalez discrete gradient and the exact discrete laws |
| `PoissonGeneric/Model.lean` | The structure of the model for arbitrary parameters |
| `PoissonGeneric/Symmetry.lean` | Linear-algebra steps for the reflection and pullback propositions |
| `PoissonGeneric/Pencil.lean` | The pencil in the continuum: skewness, Casimirs, Jacobi identity on linear functionals |
| `PoissonGeneric/EnergyBound.lean` | The inequalities of the energy bound |
| `PoissonGeneric/Representability.lean` | The heat and damped-wave operators and the admissibility of their coefficients |
| `Audit.lean` | Prints the axioms used by each main theorem |

## Reading a Lean statement

A Lean theorem states its hypotheses explicitly. For example, the exact discrete laws for the
model read

```lean
theorem discrete_laws_model {Lu : U →ₗ[ℝ] U} (hLu : IsSkewOp Lu)
    {Dm : (ι → F) →ₗ[ℝ] (U × Sf)} {DmT : (U × Sf) →ₗ[ℝ] (ι → F)} (hD : IsAdjPair Dm DmT)
    {Γ ΓT : (ι → F) →ₗ[ℝ] (ι → F)} (hΓ : IsAdjPair Γ ΓT)
    (E : U × Sf → ℝ) (gradE : U × Sf → U × Sf) (one : Sf) (z z' : U × Sf) (dt : ℝ)
    (hstep : z' = z + dt •
      (blockDiag Sf Lu (gonzalez E gradE z z')
        + frictionOp Dm DmT Γ ΓT (DmT (gonzalez E gradE z z')) ((0 : U), one))) :
    E z' = E z ∧
      entropy one z' - entropy one z
        = dt * ip (frictionFactorT DmT ΓT (DmT (gonzalez E gradE z z')) ((0 : U), one))
            (frictionFactorT DmT ΓT (DmT (gonzalez E gradE z z')) ((0 : U), one))
```

In words: for any skew `L_u`, any `D_M` and `Γ` with transposes, any energy functional `E` and any
step size, a solution `z'` of the implicit discrete-gradient equation has the same energy as `z`,
and its entropy differs by `Δt ‖Āᵀ(0, 1)‖²`.
