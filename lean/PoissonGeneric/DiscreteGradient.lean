import PoissonGeneric.Friction
import PoissonGeneric.Casimir

/-!
# Discrete gradients and the exact discrete laws

Lemma "Discrete gradients" and Theorem "Exact discrete first and second laws".

* `gonzalez E gradE z z'` is the Gonzalez discrete gradient
  `∇E(z̄) + ((E z' - E z - ⟨∇E(z̄), z' - z⟩) / ‖z' - z‖²) (z' - z)`, `z̄ = (z + z') / 2`;
* `gonzalez_ip`: `⟨∇̄E, z' - z⟩ = E z' - E z`, for an arbitrary functional `E` and an arbitrary
  map `gradE` (no differentiability is used);
* `discrete_laws`: if `z' = z + Δt (L ∇̄E + Ā Āᵀ ∇̄S)` with `L` skew, `L ∇̄S = 0`, `Āᵀ ∇̄E = 0` and
  discrete gradients `∇̄E`, `∇̄S`, then `E z' = E z` and `S z' - S z = Δt ‖Āᵀ ∇̄S‖²`;
* `discrete_laws_model`: the same for the model, where `∇̄E` is the Gonzalez discrete gradient,
  `S` is linear, and `Ā = D_M 𝖯̄ Γ` with `𝖯̄` the pointwise projector off `D_Mᴴ ∇̄E`.

As in the paper, the statements assume that the implicit equation has a solution `z'`; they say
nothing about whether an iteration finds it.
-/

noncomputable section

namespace PoissonGeneric

section gonzalez

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Pairing V]

/-- The Gonzalez discrete gradient of `E` between `z` and `z'`, built from a gradient map
`gradE` evaluated at the midpoint. -/
def gonzalez (E : V → ℝ) (gradE : V → V) (z z' : V) : V :=
  gradE ((1 / 2 : ℝ) • (z + z')) +
    ((E z' - E z - ip (gradE ((1 / 2 : ℝ) • (z + z'))) (z' - z)) / ip (z' - z) (z' - z)) •
      (z' - z)

/-- The defining property of the Gonzalez discrete gradient, when `⟨z' - z, z' - z⟩ ≠ 0`. -/
theorem gonzalez_ip_of_ne (E : V → ℝ) (gradE : V → V) (z z' : V)
    (h : ip (z' - z) (z' - z) ≠ 0) :
    ip (gonzalez E gradE z z') (z' - z) = E z' - E z := by
  rw [gonzalez, ip_add_left, ip_smul_left, div_mul_cancel₀ _ h]
  ring

/-- **Lemma (Discrete gradients), first identity.**  For a definite pairing the Gonzalez
discrete gradient satisfies `⟨∇̄E, z' - z⟩ = E z' - E z` for all `z`, `z'`. -/
theorem gonzalez_ip [DefinitePairing V] (E : V → ℝ) (gradE : V → V) (z z' : V) :
    ip (gonzalez E gradE z z') (z' - z) = E z' - E z := by
  by_cases h : ip (z' - z) (z' - z) = 0
  · have hz : z' - z = 0 := eq_zero_of_ip_self_eq_zero h
    have hz' : z' = z := sub_eq_zero.mp hz
    rw [hz, ip_zero_right, hz', sub_self]
  · exact gonzalez_ip_of_ne E gradE z z' h

end gonzalez

section discrete

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Pairing V]
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [Pairing W]

/-- **Theorem (Exact discrete first and second laws), abstract form.**  Let `dE` and `dS` be
discrete gradients of `E` and `S` between `z` and `z'`, let `L` be skew with `L dS = 0`, and let
`Aᵀ dE = 0`.  If `z' = z + Δt (L dE + A Aᵀ dS)` then the energy is conserved exactly and the
entropy changes by `Δt ‖Aᵀ dS‖²`. -/
theorem discrete_laws {L : V →ₗ[ℝ] V} {A : W →ₗ[ℝ] V} {At : V →ₗ[ℝ] W}
    {E S : V → ℝ} {dE dS z z' : V} {dt : ℝ}
    (hL : IsSkewOp L) (hA : IsAdjPair A At)
    (hdE : ip dE (z' - z) = E z' - E z) (hdS : ip dS (z' - z) = S z' - S z)
    (hcas : L dS = 0) (hdeg : At dE = 0)
    (hstep : z' = z + dt • (L dE + (A ∘ₗ At) dS)) :
    E z' = E z ∧ S z' - S z = dt * ip (At dS) (At dS) := by
  have hmet : Metriplectic L A At dE dS := ⟨hL, hA, hcas, hdeg⟩
  have hdiff : z' - z = dt • (L dE + (A ∘ₗ At) dS) := sub_eq_of_eq_add' hstep
  have h1 : E z' - E z = dt * ip dE (L dE + (A ∘ₗ At) dS) := by
    rw [← hdE, hdiff, ip_smul_right]
  have h2 : S z' - S z = dt * ip dS (L dE + (A ∘ₗ At) dS) := by
    rw [← hdS, hdiff, ip_smul_right]
  rw [hmet.first_law, mul_zero] at h1
  rw [hmet.second_law] at h2
  exact ⟨by linarith, h2⟩

/-- Under the hypotheses of `discrete_laws` and for `Δt ≥ 0`, the entropy does not decrease. -/
theorem discrete_entropy_nondecreasing {L : V →ₗ[ℝ] V} {A : W →ₗ[ℝ] V} {At : V →ₗ[ℝ] W}
    {E S : V → ℝ} {dE dS z z' : V} {dt : ℝ}
    (hL : IsSkewOp L) (hA : IsAdjPair A At)
    (hdE : ip dE (z' - z) = E z' - E z) (hdS : ip dS (z' - z) = S z' - S z)
    (hcas : L dS = 0) (hdeg : At dE = 0)
    (hstep : z' = z + dt • (L dE + (A ∘ₗ At) dS)) (hdt : 0 ≤ dt) :
    S z ≤ S z' := by
  have h := (discrete_laws hL hA hdE hdS hcas hdeg hstep).2
  have hnn : 0 ≤ dt * ip (At dS) (At dS) := mul_nonneg hdt (ip_self_nonneg (At dS))
  linarith

/-- Along a sequence of steps each of which conserves the energy and does not decrease the
entropy, the energy stays at its initial value and the entropy stays above its initial value.
This is the form in which the discrete laws enter Theorem "Bounded mechanical energy". -/
theorem discrete_trajectory {Z : Type*} (E S : Z → ℝ) (z : ℕ → Z)
    (hstep : ∀ n, E (z (n + 1)) = E (z n) ∧ S (z n) ≤ S (z (n + 1))) (n : ℕ) :
    E (z n) = E (z 0) ∧ S (z 0) ≤ S (z n) := by
  induction n with
  | zero => exact ⟨rfl, le_refl _⟩
  | succ k ih => exact ⟨(hstep k).1.trans ih.1, le_trans ih.2 (hstep k).2⟩

end discrete

section model

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [Pairing U] [DefinitePairing U]
variable {Sf : Type*} [AddCommGroup Sf] [Module ℝ Sf] [Pairing Sf] [DefinitePairing Sf]
variable {ι : Type*} [Fintype ι] {F : Type*} [AddCommGroup F] [Module ℝ F] [Pairing F]
  [DefinitePairing F]

/-- **Theorem (Exact discrete first and second laws), for the model.**

The state is `z = (u, s)`, the reversible operator is `diag(L_u, 0)` with `L_u` skew (for the
pencil, `L_u` is evaluated at the midpoint; the statement holds for whatever skew `L_u` is used),
`E` is an arbitrary functional with Gonzalez discrete gradient `∇̄E`, the entropy is
`S[z] = ⟨1, s⟩` with `∇̄S = (0, 1)`, and `M̄ = Ā Āᵀ` with `Ā = D_M 𝖯̄ Γ`, where `𝖯̄` is the pointwise
projector off `D_Mᴴ ∇̄E` and `Γ` is an arbitrary coefficient field (evaluated at any state).

If `z'` solves `z' = z + Δt (L ∇̄E + M̄ ∇̄S)`, then `E z' = E z` exactly and
`S z' - S z = Δt ‖Āᵀ ∇̄S‖²`. -/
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
            (frictionFactorT DmT ΓT (DmT (gonzalez E gradE z z')) ((0 : U), one)) :=
  discrete_laws (S := entropy one) (blockDiag_skew hLu)
    (frictionFactor_adj hD hΓ (DmT (gonzalez E gradE z z')))
    (gonzalez_ip E gradE z z') (entropy_sub one z z')
    (blockDiag_casimir Lu one)
    (frictionFactorT_energy_gradient DmT ΓT (gonzalez E gradE z z')) hstep

end model

end PoissonGeneric
