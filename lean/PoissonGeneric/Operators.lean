import PoissonGeneric.Pairing

/-!
# Skew-adjoint and self-adjoint operators

Skewness of the reversible operator, as used in Proposition "The pencil" (i) and in the proof of
Proposition "Constant multipliers are Poisson":

* `IsSkewOp.symmetrize`: if `D` is skew and `U` is self-adjoint, then `U D + D U` is skew.  With
  `U` the multiplication by the state `u` this is the Lie–Poisson operator `g ↦ u D g + D (u g)`.
* `IsSkewOp.sandwich`: a self-adjoint sandwich `P L P` of a skew operator is skew (the `2/3`-rule
  projector).
* `pencil_skew`: `α D + λ P (u D + D u) P` is skew for all `α`, `λ`.
* `waveOp_skew`: the wave block `J diag(D_d, D_d)` is skew when `D_d` is self-adjoint.
* `mulOp_symm`: on a grid, pointwise multiplication by a field is self-adjoint for the
  grid-measure pairing.

The operators `D` (a derivative with a purely imaginary, odd symbol) and `P` (a Fourier
projector) enter through the hypotheses "`D` is skew" and "`P` is self-adjoint".  These two facts
about Fourier multipliers are not proved here.
-/

noncomputable section

namespace PoissonGeneric

section defs

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Pairing V]
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [Pairing W]

/-- `L` is skew-adjoint: `⟨L x, y⟩ = -⟨x, L y⟩`. -/
def IsSkewOp (L : V →ₗ[ℝ] V) : Prop := ∀ x y : V, ip (L x) y = -ip x (L y)

/-- `M` is self-adjoint: `⟨M x, y⟩ = ⟨x, M y⟩`. -/
def IsSymmOp (M : V →ₗ[ℝ] V) : Prop := ∀ x y : V, ip (M x) y = ip x (M y)

/-- `At` is the transpose of `A`: `⟨A w, v⟩ = ⟨w, At v⟩`. -/
def IsAdjPair (A : W →ₗ[ℝ] V) (At : V →ₗ[ℝ] W) : Prop :=
  ∀ (w : W) (v : V), ip (A w) v = ip w (At v)

/-- `⟨v, L v⟩ = 0` for a skew operator. -/
theorem IsSkewOp.ip_self {L : V →ₗ[ℝ] V} (hL : IsSkewOp L) (x : V) : ip x (L x) = 0 := by
  have h := hL x x
  rw [ip_comm (L x) x] at h
  linarith

theorem IsSkewOp.add {L₁ L₂ : V →ₗ[ℝ] V} (h₁ : IsSkewOp L₁) (h₂ : IsSkewOp L₂) :
    IsSkewOp (L₁ + L₂) := by
  intro x y
  have e1 : ip ((L₁ + L₂) x) y = ip (L₁ x) y + ip (L₂ x) y := by
    rw [LinearMap.add_apply, ip_add_left]
  have e2 : ip x ((L₁ + L₂) y) = ip x (L₁ y) + ip x (L₂ y) := by
    rw [LinearMap.add_apply, ip_add_right]
  have e3 := h₁ x y
  have e4 := h₂ x y
  linarith

theorem IsSkewOp.smul {L : V →ₗ[ℝ] V} (h : IsSkewOp L) (c : ℝ) : IsSkewOp (c • L) := by
  intro x y
  have e1 : ip ((c • L) x) y = c * ip (L x) y := by
    rw [LinearMap.smul_apply, ip_smul_left]
  have e2 : ip x ((c • L) y) = c * ip x (L y) := by
    rw [LinearMap.smul_apply, ip_smul_right]
  have e3 := h x y
  rw [e1, e2, e3]
  ring

/-- A self-adjoint sandwich `P L P` of a skew operator is skew. -/
theorem IsSkewOp.sandwich {L P : V →ₗ[ℝ] V} (hL : IsSkewOp L) (hP : IsSymmOp P) :
    IsSkewOp (P ∘ₗ L ∘ₗ P) := by
  intro x y
  have e1 : ip ((P ∘ₗ L ∘ₗ P) x) y = ip (L (P x)) (P y) := hP (L (P x)) y
  have e2 : ip x ((P ∘ₗ L ∘ₗ P) y) = ip (P x) (L (P y)) := (hP x (L (P y))).symm
  have e3 := hL (P x) (P y)
  rw [e1, e2, e3]

/-- If `D` is skew and `U` is self-adjoint then `U D + D U` is skew.  With `U` the multiplication
by `u`, this is the Lie–Poisson operator `g ↦ u D g + D (u g)`. -/
theorem IsSkewOp.symmetrize {D U : V →ₗ[ℝ] V} (hD : IsSkewOp D) (hU : IsSymmOp U) :
    IsSkewOp (U ∘ₗ D + D ∘ₗ U) := by
  intro x y
  have e1 : ip ((U ∘ₗ D + D ∘ₗ U) x) y = ip (U (D x)) y + ip (D (U x)) y := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, ip_add_left]
  have e2 : ip x ((U ∘ₗ D + D ∘ₗ U) y) = ip x (U (D y)) + ip x (D (U y)) := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, ip_add_right]
  have a1 : ip (U (D x)) y = ip (D x) (U y) := hU (D x) y
  have a2 : ip (D x) (U y) = -ip x (D (U y)) := hD x (U y)
  have a3 : ip (D (U x)) y = -ip (U x) (D y) := hD (U x) y
  have a4 : ip (U x) (D y) = ip x (U (D y)) := hU x (D y)
  linarith

/-- **Proposition (The pencil), part (i).**  For every `α` and `λ` the operator
`α D + λ P (u D + D u) P` is skew-adjoint, where `D` is skew, `U` (multiplication by `u`) is
self-adjoint and `P` is self-adjoint.  The proof uses no property of the grid, so the statement
holds in the continuum and on the grid. -/
theorem pencil_skew {D U P : V →ₗ[ℝ] V} (hD : IsSkewOp D) (hU : IsSymmOp U) (hP : IsSymmOp P)
    (α lam : ℝ) : IsSkewOp (α • D + lam • (P ∘ₗ (U ∘ₗ D + D ∘ₗ U) ∘ₗ P)) :=
  (hD.smul α).add (((hD.symmetrize hU).sandwich hP).smul lam)

end defs

/-! ### The wave block -/

section wave

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Pairing V]

/-- The wave block `J diag(D_d, D_d)` with `J = [[0, I], [-I, 0]]`: `(q, v) ↦ (D_d v, -D_d q)`. -/
def waveOp (Dd : V →ₗ[ℝ] V) : (V × V) →ₗ[ℝ] (V × V) :=
  (Dd ∘ₗ LinearMap.snd ℝ V V).prod (-(Dd ∘ₗ LinearMap.fst ℝ V V))

omit [Pairing V] in
theorem waveOp_apply (Dd : V →ₗ[ℝ] V) (x : V × V) : waveOp Dd x = (Dd x.2, -Dd x.1) := rfl

/-- The wave block is skew-adjoint when `D_d` is self-adjoint. -/
theorem waveOp_skew {Dd : V →ₗ[ℝ] V} (hD : IsSymmOp Dd) : IsSkewOp (waveOp Dd) := by
  intro x y
  have e1 : ip (waveOp Dd x) y = ip (Dd x.2) y.1 + ip (-Dd x.1) y.2 := rfl
  have e2 : ip x (waveOp Dd y) = ip x.1 (Dd y.2) + ip x.2 (-Dd y.1) := rfl
  have a1 : ip (Dd x.2) y.1 = ip x.2 (Dd y.1) := hD x.2 y.1
  have a2 : ip (Dd x.1) y.2 = ip x.1 (Dd y.2) := hD x.1 y.2
  rw [e1, e2, ip_neg_left, ip_neg_right, a1, a2]
  ring

end wave

/-! ### Multiplication by a field on a grid -/

section grid

variable {ι : Type*} {F : Type*} [AddCommGroup F] [Module ℝ F] [Pairing F]

/-- Pointwise multiplication of a field on the grid by a scalar field `u`. -/
def mulOp (u : ι → ℝ) : (ι → F) →ₗ[ℝ] (ι → F) where
  toFun f := fun i => u i • f i
  map_add' f g := by
    funext i
    exact smul_add (u i) (f i) (g i)
  map_smul' c f := by
    funext i
    exact smul_comm (u i) c (f i)

omit [Pairing F] in
theorem mulOp_apply (u : ι → ℝ) (f : ι → F) (i : ι) : mulOp u f i = u i • f i := rfl

/-- Pointwise multiplication is self-adjoint for the grid-measure pairing. -/
theorem mulOp_symm [Fintype ι] (u : ι → ℝ) :
    IsSymmOp (mulOp u : (ι → F) →ₗ[ℝ] (ι → F)) := by
  intro f g
  rw [grid_ip, grid_ip]
  have e : ∑ i, ip (mulOp u f i) (g i) = ∑ i, ip (f i) (mulOp u g i) :=
    Finset.sum_congr rfl (fun i _ => by
      change ip (u i • f i) (g i) = ip (f i) (u i • g i)
      rw [ip_smul_left, ip_smul_right])
  rw [e]

/-- On a grid, the pencil `α D + λ P (u D + D u) P` is skew-adjoint for the grid-measure pairing
as soon as the discrete derivative `D` is skew and the de-aliasing projector `P` is self-adjoint;
the multiplication by `u` is self-adjoint by `mulOp_symm`. -/
theorem grid_pencil_skew [Fintype ι] {D P : (ι → F) →ₗ[ℝ] (ι → F)} (hD : IsSkewOp D)
    (hP : IsSymmOp P) (u : ι → ℝ) (α lam : ℝ) :
    IsSkewOp (α • D + lam • (P ∘ₗ (mulOp u ∘ₗ D + D ∘ₗ mulOp u) ∘ₗ P)) :=
  pencil_skew hD (mulOp_symm u) hP α lam

end grid

end PoissonGeneric
