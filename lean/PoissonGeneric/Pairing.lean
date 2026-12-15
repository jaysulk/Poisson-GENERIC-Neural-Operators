import Mathlib

/-!
# Pairings

The paper works in `H = L²(Ω; ℝ^{p+1})` with the normalized inner product
`⟨f, g⟩ = |Ω|⁻¹ ∫ f · g`, and on an `N`-point grid with the same expression in which the integral
is a sum over the grid divided by `N`.  The structural proofs use three properties of this bracket:
it is bilinear, it is symmetric, and `⟨x, x⟩ ≥ 0`.  The class `Pairing` records these properties
and nothing else, so that a statement proved from them holds in the continuum and on the grid.

This file contains

* `Pairing`, with the elementary consequences of the axioms;
* `DefinitePairing`, for pairings with `⟨x, x⟩ = 0 → x = 0`;
* three instances: every real inner product space of Mathlib (`innerPairing`), products
  `V × W` such as the state space `z = (u, s)` (`prodPairing`), and fields on a finite grid with
  the grid-measure pairing `⟨f, g⟩ = N⁻¹ ∑ᵢ ⟨f i, g i⟩` (`gridPairing`).
-/

noncomputable section

namespace PoissonGeneric

/-- A real vector space with a symmetric, positive semi-definite bilinear pairing `ip x y`,
written `⟨x, y⟩` in the paper. -/
class Pairing (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The pairing `⟨x, y⟩`. -/
  ip : V → V → ℝ
  /-- Additivity in the first argument. -/
  ip_add_left : ∀ x y z : V, ip (x + y) z = ip x z + ip y z
  /-- Homogeneity in the first argument. -/
  ip_smul_left : ∀ (c : ℝ) (x y : V), ip (c • x) y = c * ip x y
  /-- Symmetry. -/
  ip_comm : ∀ x y : V, ip x y = ip y x
  /-- Positive semi-definiteness. -/
  ip_self_nonneg : ∀ x : V, 0 ≤ ip x x

export Pairing (ip)

section basic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Pairing V]

theorem ip_comm (x y : V) : ip x y = ip y x := Pairing.ip_comm x y

theorem ip_add_left (x y z : V) : ip (x + y) z = ip x z + ip y z := Pairing.ip_add_left x y z

theorem ip_smul_left (c : ℝ) (x y : V) : ip (c • x) y = c * ip x y := Pairing.ip_smul_left c x y

theorem ip_self_nonneg (x : V) : 0 ≤ ip x x := Pairing.ip_self_nonneg x

theorem ip_add_right (x y z : V) : ip x (y + z) = ip x y + ip x z := by
  rw [ip_comm x (y + z), ip_add_left, ip_comm y x, ip_comm z x]

theorem ip_smul_right (c : ℝ) (x y : V) : ip x (c • y) = c * ip x y := by
  rw [ip_comm x (c • y), ip_smul_left, ip_comm y x]

theorem ip_zero_left (x : V) : ip (0 : V) x = 0 := by
  have h := ip_smul_left (0 : ℝ) (0 : V) x
  rw [zero_smul, zero_mul] at h
  exact h

theorem ip_zero_right (x : V) : ip x (0 : V) = 0 := by
  rw [ip_comm x 0, ip_zero_left]

theorem ip_neg_left (x y : V) : ip (-x) y = -ip x y := by
  have h := ip_smul_left (-1 : ℝ) x y
  rw [neg_one_smul, neg_one_mul] at h
  exact h

theorem ip_neg_right (x y : V) : ip x (-y) = -ip x y := by
  rw [ip_comm x (-y), ip_neg_left, ip_comm y x]

theorem ip_sub_left (x y z : V) : ip (x - y) z = ip x z - ip y z := by
  rw [sub_eq_add_neg x y, ip_add_left, ip_neg_left]
  ring

theorem ip_sub_right (x y z : V) : ip x (y - z) = ip x y - ip x z := by
  rw [sub_eq_add_neg y z, ip_add_right, ip_neg_right]
  ring

end basic

/-- A pairing is definite if `⟨x, x⟩ = 0` only for `x = 0`. -/
class DefinitePairing (V : Type*) [AddCommGroup V] [Module ℝ V] [Pairing V] : Prop where
  /-- Only the zero vector pairs to zero with itself. -/
  eq_zero_of_ip_self_eq_zero : ∀ x : V, ip x x = 0 → x = 0

theorem eq_zero_of_ip_self_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [Pairing V]
    [DefinitePairing V] {x : V} (h : ip x x = 0) : x = 0 :=
  DefinitePairing.eq_zero_of_ip_self_eq_zero x h

/-! ### Real inner product spaces -/

section inner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The inner product of a real inner product space is a pairing.  In particular this covers
`L²` spaces and the Euclidean spaces `ℝ^r`. -/
instance (priority := 100) innerPairing : Pairing H where
  ip x y := inner ℝ x y
  ip_add_left x y z := inner_add_left x y z
  ip_smul_left c x y := real_inner_smul_left x y c
  ip_comm x y := real_inner_comm y x
  ip_self_nonneg x := real_inner_self_nonneg (x := x)

theorem ip_eq_inner (x y : H) : ip x y = inner ℝ x y := rfl

instance (priority := 100) innerDefinitePairing : DefinitePairing H where
  eq_zero_of_ip_self_eq_zero x h := by
    have h' : inner ℝ x x = 0 := h
    exact inner_self_eq_zero.mp h'

end inner

/-! ### Products: the state space `z = (u, s)` -/

section prod

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [Pairing V]
  [AddCommGroup W] [Module ℝ W] [Pairing W]

/-- The pairing on a product is the sum of the pairings of the components. -/
instance prodPairing : Pairing (V × W) where
  ip x y := ip x.1 y.1 + ip x.2 y.2
  ip_add_left x y z := by
    change ip (x + y).1 z.1 + ip (x + y).2 z.2
      = (ip x.1 z.1 + ip x.2 z.2) + (ip y.1 z.1 + ip y.2 z.2)
    rw [Prod.fst_add, Prod.snd_add, ip_add_left, ip_add_left]
    ring
  ip_smul_left c x y := by
    change ip (c • x).1 y.1 + ip (c • x).2 y.2 = c * (ip x.1 y.1 + ip x.2 y.2)
    rw [Prod.smul_fst, Prod.smul_snd, ip_smul_left, ip_smul_left]
    ring
  ip_comm x y := by
    change ip x.1 y.1 + ip x.2 y.2 = ip y.1 x.1 + ip y.2 x.2
    rw [ip_comm x.1 y.1, ip_comm x.2 y.2]
  ip_self_nonneg x := add_nonneg (ip_self_nonneg x.1) (ip_self_nonneg x.2)

theorem prod_ip (x y : V × W) : ip x y = ip x.1 y.1 + ip x.2 y.2 := rfl

instance prodDefinitePairing [DefinitePairing V] [DefinitePairing W] :
    DefinitePairing (V × W) where
  eq_zero_of_ip_self_eq_zero x h := by
    have h' : ip x.1 x.1 + ip x.2 x.2 = 0 := h
    have h1 : ip x.1 x.1 = 0 := by linarith [ip_self_nonneg x.1, ip_self_nonneg x.2]
    have h2 : ip x.2 x.2 = 0 := by linarith [ip_self_nonneg x.1, ip_self_nonneg x.2]
    exact Prod.ext (eq_zero_of_ip_self_eq_zero h1) (eq_zero_of_ip_self_eq_zero h2)

end prod

/-! ### Fields on a finite grid with the grid-measure pairing -/

section grid

variable {ι : Type*} [Fintype ι] {F : Type*} [AddCommGroup F] [Module ℝ F] [Pairing F]

/-- The grid-measure pairing of the paper: the mean over the grid points of the pointwise
pairing, `⟨f, g⟩ = N⁻¹ ∑ᵢ ⟨f i, g i⟩`. -/
instance gridPairing : Pairing (ι → F) where
  ip f g := (∑ i, ip (f i) (g i)) / (Fintype.card ι : ℝ)
  ip_add_left f g h := by
    change (∑ i, ip ((f + g) i) (h i)) / (Fintype.card ι : ℝ)
      = (∑ i, ip (f i) (h i)) / (Fintype.card ι : ℝ)
        + (∑ i, ip (g i) (h i)) / (Fintype.card ι : ℝ)
    have e : ∑ i, ip ((f + g) i) (h i) = ∑ i, ip (f i) (h i) + ∑ i, ip (g i) (h i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => ip_add_left (f i) (g i) (h i))
    rw [e, add_div]
  ip_smul_left c f g := by
    change (∑ i, ip ((c • f) i) (g i)) / (Fintype.card ι : ℝ)
      = c * ((∑ i, ip (f i) (g i)) / (Fintype.card ι : ℝ))
    have e : ∑ i, ip ((c • f) i) (g i) = c * ∑ i, ip (f i) (g i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => ip_smul_left c (f i) (g i))
    rw [e, mul_div_assoc]
  ip_comm f g := by
    change (∑ i, ip (f i) (g i)) / (Fintype.card ι : ℝ)
      = (∑ i, ip (g i) (f i)) / (Fintype.card ι : ℝ)
    have e : ∑ i, ip (f i) (g i) = ∑ i, ip (g i) (f i) :=
      Finset.sum_congr rfl (fun i _ => ip_comm (f i) (g i))
    rw [e]
  ip_self_nonneg f := by
    change 0 ≤ (∑ i, ip (f i) (f i)) / (Fintype.card ι : ℝ)
    exact div_nonneg (Finset.sum_nonneg (fun i _ => ip_self_nonneg (f i))) (Nat.cast_nonneg _)

theorem grid_ip (f g : ι → F) :
    ip f g = (∑ i, ip (f i) (g i)) / (Fintype.card ι : ℝ) := rfl

instance gridDefinitePairing [DefinitePairing F] : DefinitePairing (ι → F) where
  eq_zero_of_ip_self_eq_zero f h := by
    rw [grid_ip] at h
    funext i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ ip (f j) (f j) :=
      fun j _ => ip_self_nonneg (f j)
    have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
    have hsum : ∑ j, ip (f j) (f j) = 0 := by
      rcases div_eq_zero_iff.mp h with h0 | h0
      · exact h0
      · exact absurd h0 hcard.ne'
    have hi : ip (f i) (f i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
    exact eq_zero_of_ip_self_eq_zero hi

end grid

end PoissonGeneric
