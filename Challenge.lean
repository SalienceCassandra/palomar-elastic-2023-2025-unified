module
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Set.NAry
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Elastic Mathematics, 2023–2025

This comparison asks which arithmetic, geometric and sampling conclusions
survive a change of representation. The README and formalization.yaml
explain the hypotheses and source for each of the 230 declarations.
-/

/-! ## OctoberAndDecember -/
/-!
# Elastic Mathematics, October 5–6, 2023
The October 5 real pair and the October 5–6 real interval rules are
two distinct proposals. Test their laws under their own definitions.
Associativity fails for the pair operations even when both bracketings
stay within the prescribed domain. The interval operations satisfy it.
Archive messages 366377fb, 08fc5691 and 167af624. The ODE uses a
common initial value and one fixed coefficient per trajectory.
See the source register for the scope of the selected statements.
-/
@[expose] public section
noncomputable section
namespace Archive.Pair
/-- An ordered pair of a real base and a real elasticity. -/
abbrev State := ℝ × ℝ
/-- The historical restriction on the second component. -/
def ok (x : State) : Prop := 0 ≤ x.2 ∧ x.2 ≤ 1
/-- The value displayed by the October 5 rule. -/
def V (x : State) := x.1 * (1 + x.2)
/-- The proposed sum of the two pairs. No clipping is performed. -/
def add (x y : State) : State := (V x + V y, x.2 + y.2)
/-- The proposed product of the two pairs. -/
def mul (x y : State) : State := (V x * V y, x.2 * y.2)
theorem addition_commutes (x y : State) : add x y = add y x := by sorry
theorem multiplication_commutes (x y : State) : mul x y = mul y x := by sorry
theorem addition_domain (x y : State) (hx : ok x) (hy : ok y) : ok (add x y) ↔ x.2 + y.2 ≤ 1 := by sorry
theorem addition_not_closed : ¬ ∀ x y : State, ok x → ok y → ok (add x y) := by sorry
theorem multiplication_closed (x y : State) (hx : ok x) (hy : ok y) : ok (mul x y) := by sorry
/-- Even grant a restriction to triples for which *both* bracketings, including every intermediate pair, remain in the declared domain. -/
def AssocOnLegal (op : State → State → State) : Prop :=
  ∀ x y z : State, ok x → ok y → ok z →
    ok (op x y) → ok (op y z) →
    ok (op (op x y) z) → ok (op x (op y z)) →
    op (op x y) z = op x (op y z)
theorem addition_associativity_refuted : ¬ AssocOnLegal add := by sorry
theorem multiplication_associativity_refuted : ¬ AssocOnLegal mul := by sorry
/-- Directly evaluate the two composites. Both base and elasticity are retained. -/
theorem both_groupings :
    let x : State := (2,1/10)
    let y : State := (3,2/10)
    let z : State := (5,3/10)
    add (add x y) z = (1404/100, 6/10) ∧
    add x (add y z) = (1735/100, 6/10) ∧
    mul (mul x y) z = (525096/10000, 6/1000) ∧
    mul x (mul y z) = (545688/10000, 6/1000) := by sorry
end Archive.Pair
namespace Elastic.RealRanges
/-- Both endpoints add componentwise. -/
def sum (a b : ℝ × ℝ) : ℝ × ℝ := (a.1 + b.1, a.2 + b.2)
/-- Four corners suffice for arbitrary signs. -/
def product (a b : ℝ × ℝ) : ℝ × ℝ :=
  (min (min (a.1*b.1) (a.1*b.2)) (min (a.2*b.1) (a.2*b.2)),
   max (max (a.1*b.1) (a.1*b.2)) (max (a.2*b.1) (a.2*b.2)))
private theorem along {x l u t p q : ℝ} (hx : x ∈ Set.Icc l u)
    (hl : l*t ∈ Set.Icc p q) (hu : u*t ∈ Set.Icc p q) : x*t ∈ Set.Icc p q := by
  rcases le_total 0 t with ht|ht
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hx.1 ht),
           (mul_le_mul_of_nonneg_right hx.2 ht).trans hu.2⟩
  · exact ⟨hu.1.trans (mul_le_mul_of_nonpos_right hx.2 ht),
           (mul_le_mul_of_nonpos_right hx.1 ht).trans hl.2⟩
private theorem between {a b : ℝ × ℝ} (f : ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    Set.OrdConnected (Set.image2 f (Set.Icc a.1 a.2) (Set.Icc b.1 b.2)) := by
  rw [← Set.image_prod]
  exact ((isPreconnected_Icc.prod isPreconnected_Icc).image _ hf.continuousOn).ordConnected
private theorem low {s : Set ℝ} {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : min x y ∈ s := by
  rcases le_total x y with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]
private theorem high {s : Set ℝ} {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : max x y ∈ s := by
  rcases le_total x y with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]
private theorem closedProduct (a b : ℝ × ℝ) : (product a b).1 ≤ (product a b).2 :=
  ((min_le_left _ _).trans (min_le_left _ _)).trans
    ((le_max_left _ _).trans (le_max_left _ _))
/-- Both endpoint pairs remain ordered, and every real number in either resulting interval occurs for a choice of the two inputs. -/
theorem real_interval_ranges (a b : ℝ × ℝ) (ha : a.1 ≤ a.2) (hb : b.1 ≤ b.2) :
    (sum a b).1 ≤ (sum a b).2 ∧ (product a b).1 ≤ (product a b).2 ∧ Set.Icc (sum a b).1 (sum a b).2 =
      Set.image2 (· + ·) (Set.Icc a.1 a.2) (Set.Icc b.1 b.2) ∧ Set.Icc (product a b).1 (product a b).2 =
      Set.image2 (· * ·) (Set.Icc a.1 a.2) (Set.Icc b.1 b.2) := by sorry
/-- Both operations are commutative and associative on ordered pairs. -/
theorem real_interval_laws (a b c : ℝ × ℝ) (ha : a.1 ≤ a.2) (hb : b.1 ≤ b.2) (hc : c.1 ≤ c.2) :
    sum a b = sum b a ∧ product a b = product b a ∧ sum a (sum b c) = sum (sum a b) c ∧
    product a (product b c) = product (product a b) c := by sorry
/-- The proposed e-AND is numerical multiplication on probability ranges. No assertion identifies that product with the probability of an intersection. -/
theorem probability_product (a b : ℝ × ℝ) (ha : 0 ≤ a.1) (ha' : a.1 ≤ a.2) (ha'' : a.2 ≤ 1)
    (hb : 0 ≤ b.1) (hb' : b.1 ≤ b.2) (hb'' : b.2 ≤ 1) : product a b = (a.1*b.1, a.2*b.2) ∧ Set.Icc (a.1*b.1) (a.2*b.2) ⊆ Set.Icc (0:ℝ) 1 ∧
    Set.Icc (a.1*b.1) (a.2*b.2) = Set.image2 (· * ·) (Set.Icc a.1 a.2) (Set.Icc b.1 b.2) := by sorry
end Elastic.RealRanges
namespace Archive.ODE
/-- A prescribed initial value and a constant coefficient determine the entire curve. -/
theorem solution_iff (k y₀ : ℝ) (y : ℝ → ℝ) : (y 0 = y₀ ∧ ∀ t, HasDerivAt y (k * y t) t) ↔ ∀ t, y t = y₀ * Real.exp (k*t) := by sorry
/-- Taking the smaller and larger endpoint values handles all sign choices. -/
theorem endpoint_bounds (lo hi k y₀ t : ℝ) (hlo : lo ≤ k) (hhi : k ≤ hi) (y : ℝ → ℝ) (h₀ : y 0 = y₀) (h : ∀ s, HasDerivAt y (k * y s) s) :
    min (y₀ * Real.exp (lo*t)) (y₀ * Real.exp (hi*t)) ≤ y t ∧ y t ≤ max (y₀ * Real.exp (lo*t)) (y₀ * Real.exp (hi*t)) := by sorry
/-- Every intermediate value is attained by a genuine constant-coefficient solution. -/
theorem attainable_iff (lo hi y₀ t z : ℝ) (hab : lo ≤ hi) : (∃ k ∈ Set.Icc lo hi, ∃ y : ℝ → ℝ,
      y 0 = y₀ ∧ (∀ s, HasDerivAt y (k * y s) s) ∧ y t = z) ↔ min (y₀ * Real.exp (lo*t)) (y₀ * Real.exp (hi*t)) ≤ z ∧
    z ≤ max (y₀ * Real.exp (lo*t)) (y₀ * Real.exp (hi*t)) := by sorry
end Archive.ODE
/-!
Record 25965c2c gives μ = ∂F/∂N and proposes
∂μ/∂t = -T div J + O(T²) in the continuous time limit.
It mentions a master equation without giving one.
This file tests the implication from the displayed definition, even when
one adds local conservation. It cannot test an unspecified master equation.
We use the one-dimensional case with time t, position x, real T tending
to zero from above at a fixed (x,t). In one dimension div J = ∂J/∂x.
This interpretation of the asymptotic variable is made explicit here.
All derivatives of the two examples are exhibited via HasDerivAt.
-/
open Filter Topology Asymptotics
namespace Archive.Continuum
/-- The original residual, with μdot and div J taken at one spacetime point. -/
def ResidualBound (muDot divJ : ℝ → ℝ) : Prop :=
  (fun T => muDot T + T * divJ T) =O[𝓝[>] (0 : ℝ)] (fun T => T^2)
/-- A term linear in T cannot be second order at zero from the right. -/
theorem nonzero_first_order : ¬ ((fun T : ℝ => -T) =O[𝓝[>] (0 : ℝ)] (fun T => T^2)) := by sorry
/-- At every t we use N(x,t) = exp(t) and J(x,t) = -x exp(t). The occupancy is positive and continuous balance holds everywhere. -/
theorem balanced (t x : ℝ) : 0 < Real.exp t ∧ HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp t) t ∧
    HasDerivAt (fun z : ℝ => -z * Real.exp t) (-Real.exp t) x ∧ Real.exp t + (-Real.exp t) = 0 := by sorry
/-- Counterexample to sufficiency of the given definition and balance. Here F=E−TS with E=S=0. At time zero the divergence is −1. -/
theorem definition_and_conservation_insufficient : (∀ t x : ℝ, 0 < Real.exp t ∧ HasDerivAt Real.exp (Real.exp t) t ∧
      HasDerivAt (fun z : ℝ => -z * Real.exp t) (-Real.exp t) x ∧ Real.exp t + (-Real.exp t) = 0) ∧
    (∀ T t : ℝ, HasDerivAt (fun _n : ℝ => 0 - T * 0) (0:ℝ) (Real.exp t)) ∧ (∀ _T : ℝ, HasDerivAt (fun _s : ℝ => (0:ℝ)) 0 0) ∧
    ¬ ResidualBound (fun _ => 0) (fun _ => -Real.exp 0) := by sorry
/-- A contrasting profile with exactly the same N and J. Here E=0, S(n)=n−n²/2. The derivative of F=E−T S is μ(T,n)=T(n−1). At any time the residual vanishes
identically. This is an example, not a choice of free energy attributed to the historical source. -/
theorem compatible_profile (t : ℝ) : (∀ T n : ℝ, HasDerivAt (fun u : ℝ => 0 - T * (u-u^2/2)) (T*(n-1)) n) ∧
    (∀ T : ℝ, HasDerivAt (fun s => T*(Real.exp s - 1)) (T*Real.exp t) t) ∧
    ResidualBound (fun T => T*Real.exp t) (fun _ => -Real.exp t) := by sorry
end Archive.Continuum
end
end

/-! ## Statements -/
@[expose] public section
noncomputable section
namespace Source23
open Set
/- The 95a8ddd6 product uses only two corners. -/
/-- Add the two corresponding lower endpoints and the two corresponding upper endpoints. -/
def plus (x y : ℝ × ℝ) := (x.1+y.1,x.2+y.2)
/-- Multiply endpoints in corresponding positions, without sorting. -/
def paired (x y : ℝ × ℝ) := (x.1*y.1,x.2*y.2)
theorem early_rules (a b c : ℝ × ℝ) : plus a (plus b c) = plus (plus a b) c ∧ plus a b = plus b a ∧
    paired a (plus b c) = plus (paired a b) (paired a c) := by sorry
theorem early_example : plus (2,3) (1,2) = (3,5) ∧ paired (2,3) (1,2) = (2,6) := by sorry
theorem paired_is_not_closed : ¬ ∀ a b : ℝ × ℝ, a.1 ≤ a.2 → b.1 ≤ b.2 → (paired a b).1 ≤ (paired a b).2 := by sorry
theorem ordinary_power_sets (α : Type*) [Fintype α] : Fintype.card (Set α) = 2 ^ Fintype.card α := by sorry
theorem singleton (x : ℝ) : Icc x x = {x} := by sorry
theorem midpoint (a b : ℝ) (h : a ≤ b) : (a+b)/2 ∈ Icc a b ∧ (a+b)/2 - a = b - (a+b)/2 := by sorry
theorem difference (a b c d z : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : z ∈ Icc (a-d) (b-c) ↔ ∃ x ∈ Icc a b, ∃ y ∈ Icc c d, x-y=z := by sorry
theorem overlap (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : Icc a b ∩ Icc c d = Icc (max a c) (min b d) ∧
    (Icc a b ∩ Icc c d = ∅ ↔ b < c ∨ d < a) := by sorry
theorem exponential (a b : ℝ) (h : a ≤ b) : Real.exp '' Icc a b = Icc (Real.exp a) (Real.exp b) := by sorry
theorem interval_identities (a b : ℝ) (h : a ≤ b) : plus (a,b) (0,0) = (a,b) ∧ (min (min (a*1) (a*1)) (min (b*1) (b*1)),
     max (max (a*1) (a*1)) (max (b*1) (b*1))) = (a,b) := by sorry
theorem no_additive_inverse : ¬ ∀ a b : ℝ, a ≤ b → ∃ c d : ℝ, c ≤ d ∧ plus (a,b) (c,d) = (0,0) := by sorry
theorem no_multiplicative_inverse : ¬ ∀ a b : ℝ, a ≤ b → ∃ c d : ℝ, c ≤ d ∧ min (min (a*c) (a*d)) (min (b*c) (b*d)) = 1 ∧
      max (max (a*c) (a*d)) (max (b*c) (b*d)) = 1 := by sorry
/-- The 9fd823c8 EN is a real-valued map. -/
theorem real_outputs (EN : ℝ → ℝ) (a b : ℝ) : (∃ z : ℝ, z = EN a) ∧ EN a + EN b = EN b + EN a := by sorry
theorem swap_failure : ∃ EN : ℝ → ℝ, Function.Bijective EN ∧ ¬ StrictMono EN ∧ ¬ Continuous EN := by sorry
theorem determinant_failure : ∃ (EN : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ), Function.Bijective EN ∧ (A.map EN).det ≠ EN A.det := by sorry
theorem cramer_failure : ∃ (EN : ℝ → ℝ) (a b : ℝ), Function.Bijective EN ∧ a ≠ 0 ∧ EN a ≠ 0 ∧ a*(EN b / EN a) ≠ b := by sorry
theorem open_operations {X : Type*} [TopologicalSpace X] {I J : Type*} [Finite I]
    {u : I → Set X} {v : J → Set X} (hu : ∀ i, IsOpen (u i)) (hv : ∀ j, IsOpen (v j)) :
    IsOpen (⋂ i, u i) ∧ IsOpen (⋃ j, v j) ∧ IsOpen (∅ : Set X) ∧ IsOpen (univ : Set X) := by sorry
theorem sum_bound (a b x y d e : ℝ) (hd : 0 < d) (he : 0 < e) (hx : x ∈ Icc (a-d) (a+d)) (hy : y ∈ Icc (b-e) (b+e)) :
    0 < d+e ∧ x+y ∈ Icc (a+b-(d+e)) (a+b+(d+e)) := by sorry
theorem signed_bound_failure : ¬ ∀ c a x d : ℝ, 0 < d → x ∈ Icc (a-d) (a+d) → c*x ∈ Icc (c*a-c*d) (c*a+c*d) := by sorry
theorem probability (p q d e : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e) (h : p+q ≤ 1) : p-d+q-e ≤ 1 := by sorry
theorem fundamental (a b : ℝ) (f F : ℝ → ℝ) (hc : ContinuousOn f (uIcc a b)) (hd : ∀ x ∈ uIcc a b, HasDerivAt F (f x) x) :
    (∫ x in a..b, f x) = F b - F a := by sorry
theorem derivative_failure : ∃ f g : ℝ → ℝ, (∀ x, g x = f x + 1) ∧ ¬ Differentiable ℝ g := by sorry
theorem superposition_failure : ∃ f g : ℝ → ℝ, (∀ x, HasDerivAt f (1:ℝ) x) ∧ (∀ x, HasDerivAt g (1:ℝ) x) ∧
      ¬ ∃ r ∈ Icc (-1:ℝ) 1, HasDerivAt (fun x => f x + g x) r 0 := by sorry
theorem rank_varies : ∃ A B : Matrix (Fin 1) (Fin 1) ℝ, (∀ i j, A i j ∈ Icc (-1:ℝ) 1 ∧ B i j ∈ Icc (-1:ℝ) 1) ∧ A.rank ≠ B.rank := by sorry
theorem transpose_product {n : Type*} [Fintype n] (A B : Matrix n n ℝ) : (A*B).transpose = B.transpose * A.transpose := by sorry
theorem determinant_product {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) : (A*B).det = A.det * B.det := by sorry
theorem determinant_guard {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ)
    (δ : ℝ) (h : |B.det - A.det| ≤ δ) (hδ : δ < |A.det|) : IsUnit B := by sorry
theorem singular_perturbation : ∃ A B : Matrix (Fin 1) (Fin 1) ℝ, IsUnit A ∧
      (∀ i j, B i j ∈ Icc (A i j - 1) (A i j + 1)) ∧ ¬ IsUnit B := by sorry
theorem orthogonality_failure : ∃ a b d : ℝ, a*a=1 ∧ 0 < d ∧ |b-a| ≤ d ∧ ¬ |b*b-1| ≤ d := by sorry
theorem set_example : ( {5,15} : Finset ℕ ).card = 2 ∧ ¬ Odd ( {5,15} : Finset ℕ ).card ∧
    ((5+15)/2 : ℝ) = 10 ∧ insert 10 (Icc (1:ℕ) 10) = Icc (1:ℕ) 10 := by sorry
theorem elastic_and (p q : Bool) : (if p && q then p || q else p && q) = (p && q) := by sorry
theorem parity_does_not_determine_thirteen : 4*3 = (12:ℤ) ∧ Odd (13:ℤ) ∧ Odd (11:ℤ) ∧ (11:ℤ) ≠ 13 := by sorry
/-- Move an even integer up by one and an odd integer down by one. -/
def parityIdentity (a : ℤ) : ℤ := if Even a then a+1 else a-1
theorem group_claim : (∀ a b c : ℤ, (a+b)+c = a+(b+c)) ∧ (∀ a : ℤ, ∃ b : ℤ, a+b = parityIdentity a) ∧
    ¬ (∀ a : ℤ, a + parityIdentity a = a) := by sorry
theorem rational_distance : |(1/2:ℝ) - 3/2| = 1 ∧ (1/2:ℝ)*|(1/2:ℝ) - 3/2| = 1/2 := by sorry
theorem derivative_commutation_failure : ∃ EN f : ℝ → ℝ, Function.Bijective EN ∧ Differentiable ℝ EN ∧ Differentiable ℝ f ∧
      deriv (EN ∘ f) 0 ≠ EN (deriv f 0) := by sorry
theorem primitive_commutation_failure : ∃ EN F f : ℝ → ℝ, (∀ x, HasDerivAt F (f x) x) ∧ ¬ HasDerivAt (EN ∘ F) (EN (f 0)) 0 := by sorry
theorem disjoint_probability_ranges : Disjoint (Icc (0:ℝ) (1/3)) (Icc (1/2:ℝ) 1) ∧ ∃ A B : Finset (Fin 4), A.card = 1 ∧ B.card = 3 ∧
      (A ∩ B).card = 1 ∧ (A ∪ B).card ≠ A.card := by sorry
theorem transpose_step_failure : ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, (A * B).transpose ≠ A * B.transpose := by sorry
theorem invalid_probability_band : ¬ ∀ p d : ℝ, p ∈ Icc (0:ℝ) 1 → 0 < d → Icc (p-d) (p+d) ⊆ Icc (0:ℝ) 1 := by sorry
/-- The asserted QR uniqueness fails in dimension one. Both factorizations are exact and satisfy the orthonormal-column test. -/
theorem qr_failure : ∃ a q r q' r' : ℝ, a ≠ 0 ∧ q*q=1 ∧ q'*q'=1 ∧ q*r=a ∧ q'*r'=a ∧ q ≠ q' := by sorry
/-- Every one-by-one matrix is upper triangular. -/
theorem lu_existence_failure : ∃ a l u : ℝ, l = 1 ∧ l*u=a ∧ a=0 := by sorry
theorem lu_unique_failure : ∃ a l u v d : ℝ, a ≠ 0 ∧ l = 1 ∧ 0 < d ∧ |a-l*u| ≤ d ∧ |a-l*v| ≤ d ∧ u ≠ v := by sorry
theorem lp_failure : (∃ x : ℝ, -x ≤ 0) ∧ ¬ ∃ y : ℝ, -y ≤ 0 ∧ ∀ x : ℝ, -x ≤ 0 → x ≤ y := by sorry
theorem minimax_direction_failure : min (max (1:ℝ) (-1)) (max (-1) 1) > max (min (1:ℝ) (-1)) (min (-1) 1) := by sorry
theorem pure_nash_failure :
    let pay := fun i j : Bool => if i=j then (1:ℝ) else -1
    ¬ ∃ i j : Bool, (∀ i', pay i j ≤ pay i' j) ∧ (∀ j', pay i j' ≤ pay i j) := by sorry
theorem scalar_closure_failure : ∃ S : Set (ℝ × ℝ), (∀ r : ℝ, ∀ x ∈ S, r • x ∈ S) ∧ ∃ x ∈ S, ∃ y ∈ S, x+y ∉ S := by sorry
theorem product_rank {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    (A*B).rank ≤ min A.rank B.rank := by sorry
theorem superposition_nonunique : ∃ f g : ℝ → ℝ, f 0 = g 0 ∧ f ≠ g ∧ (∀ x, HasDerivAt f (1:ℝ) x) ∧ (∀ x, HasDerivAt g (0:ℝ) x) := by sorry
theorem elastic_lines : ∃ c d : ℝ, c ∈ Icc (-1:ℝ) 1 ∧ d ∈ Icc (-1:ℝ) 1 ∧
      (∃ p : ℝ × ℝ, p.1 = 0 ∧ p.1 = c) ∧ ¬ (∃ p : ℝ × ℝ, p.1 = 0 ∧ p.1 = d) := by sorry
theorem triangle_area_bounds (x y z : ℝ × ℝ) (a b c d e f : ℝ) (r s t u v w : ℝ)
    (hx : |x.1-a| ≤ r ∧ |x.2-b| ≤ s) (hy : |y.1-c| ≤ t ∧ |y.2-d| ≤ u) (hz : |z.1-e| ≤ v ∧ |z.2-f| ≤ w) :
    |(y.1-x.1)*(z.2-x.2) - (z.1-x.1)*(y.2-x.2)| / 2 ≤ ((|c-a|+t+r)*(|f-b|+w+s)+(|e-a|+v+r)*(|d-b|+u+s))/2 := by sorry
end Source23
end
end

/-! ## Calculus -/
@[expose] public section
noncomputable section
namespace Source23
open Filter Set Topology
/- 544b6685. Exactly the rational points cannot be the continuity set. -/
theorem rational_continuity_impossible : ¬ ∃ f : ℝ → ℝ, ∀ x, ContinuousAt f x ↔ ∃ q : ℚ, (q : ℝ) = x := by sorry
/- a17d6c35. Does changing h to 2h change the limit? -/
private theorem step_nonzero {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun h : ℝ => c*h) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := c)).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := {0}ᶜ)))
  · exact eventually_mem_nhdsWithin.mono fun _ hh => mul_ne_zero hc hh
theorem doubled_step (f : ℝ → ℝ) (x d : ℝ) : Tendsto (fun h => (f (x+2*h)-f x)/(2*h)) (𝓝[≠] (0:ℝ)) (𝓝 d) ↔
    Tendsto (fun h => (f (x+h)-f x)/h) (𝓝[≠] (0:ℝ)) (𝓝 d) := by sorry
theorem threshold_one : (10:ℕ) % 3 = 1 ∧ ¬ (10:ℕ) % 3 < 1 := by sorry
/- 2df4550b. The exact eigenvalues counted with their multiplicities. -/
theorem trace_and_determinant {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [IsAlgClosed K] (A : Matrix n n K) :
    A.charpoly.roots.sum = A.trace ∧ A.charpoly.roots.prod = A.det := by sorry
theorem center_band (x r : ℝ) : x ∈ Icc (x-r) (x+r) ↔ 0 ≤ r := by sorry
theorem union_expands {α : Type*} (A : Set α) (Ξ : Set α → Set α) : A ⊆ A ∪ Ξ A := by sorry
/- 11efd086. Test the stated criterion separately from its label. -/
theorem unique_image (E : Type*) (EN : ℝ → E) : ∀ x, ∃! y, y = EN x := by sorry
theorem unique_image_insufficient : ∃ EN : ℝ → ℝ, (∀ x, ∃! y, y = EN x) ∧ ¬ Function.Bijective EN := by sorry
/- 65b10988. Test the displayed product of monic factors at degree one. -/
theorem factorization_counterexample : ¬ ∃ r : ℝ, ∀ x : ℝ, 2*x = x-r := by sorry
/- fb14839e. The ordinary expansion has exactly zero discrepancy. -/
theorem binomial_discrepancy (x y : ℝ) (n : ℕ) : (x+y)^n - ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * x^k * y^(n-k) = 0 := by sorry
/- 0f5ae09c. The November 28 typed postulate and the proof steps. -/
theorem typed_closure (E : Type*) (op : E × E → E) (x y : E) : op (x,y) ∈ (Set.univ : Set E) := by sorry
theorem continuity_does_not_supply_preimages : ∃ EN : ℝ → ℝ, Continuous EN ∧ ¬ Function.Surjective EN := by sorry
theorem typed_associativity_failure : ∃ (EN : ℝ → ℝ) (op : ℝ × ℝ → ℝ), Continuous EN ∧ Function.Surjective EN ∧
      (∀ x y, op (x,y) = op (y,x)) ∧ (∀ x, op (x,0) = x ∧ op (0,x) = x) ∧ op (op (1,1),2) ≠ op (1,op (1,2)) := by sorry
/- c34485ba. For every proposed size there is an undirected loop-free
   graph lacking even a two-vertex clique. -/
theorem edgeless_graph (n : ℕ) : ∃ edge : Fin n → Fin n → Prop, (∀ x, ¬ edge x x) ∧ (∀ x y, edge x y ↔ edge y x) ∧
      ¬ ∃ x y, x ≠ y ∧ edge x y := by sorry
/- ea19bcac. Test the two membership implications literally. -/
theorem conflicting_membership : ¬ ∃ S : Set ℝ, (∀ q : ℚ, (q:ℝ) ∈ S) ∧ (∀ z : ℤ, (z:ℝ) ∉ S) := by sorry
/- The ordinary plane with a right angle at A and two unit sides. -/
theorem irrational_translation : ∃ A B C : ℝ × ℝ, Irrational A.1 ∧ Irrational A.2 ∧ (B.1-A.1)^2+(B.2-A.2)^2=1 ∧
      (C.1-A.1)^2+(C.2-A.2)^2=1 ∧ (C.1-B.1)^2+(C.2-B.2)^2=2 := by sorry
end Source23
end
end

/-! ## More -/
/-! Additional checks on formulas from October 2023. -/
@[expose] public section
noncomputable section
namespace Source23
/-- No prescribed finite nonnegative error covers all matrices, even in size two. -/
theorem determinant_sum (δ : ℝ) (hd : 0 ≤ δ) : ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, δ < |(A+B).det - (A.det + B.det)| := by sorry
theorem det_and_inverse {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (h : IsUnit A.det) : A * A⁻¹ = 1 := by sorry
/-- Scalar example for a residual-defined null set. -/
theorem residual_null :
    let E := {x : ℝ | |1*x| ≤ 1}
    (1:ℝ) ∈ E ∧ (1:ℝ) + 1 ∉ E := by sorry
theorem projection_failure : ∃ x p q : ℝ, |x-p| ≤ 1 ∧ |x-q| ≤ 1 ∧ p ≠ q ∧ |x-p| > |x-q| := by sorry
theorem cholesky_failure : ∃ a x y δ : ℝ, 0 < a ∧ 0 < x ∧ 0 < y ∧ 0 < δ ∧ |a - x*x| ≤ δ ∧ |a - y*y| ≤ δ ∧ x ≠ y := by sorry
theorem cholesky_necessity_failure : ∃ a x δ : ℝ, ¬ 0 < a ∧ 0 < x ∧ 0 < δ ∧ |a-x*x| ≤ δ := by sorry
theorem equality_spectrum_failure :
    ∃ EN : ℝ → ℝ, Function.Bijective EN ∧
      let A : Matrix (Fin 2) (Fin 2) ℝ := 0
      (A - (0:ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ∧
      ((A.map EN) - (EN 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by sorry
/-- Exact factors at every step can yield a stationary QR iterate with a non-spectral diagonal. The matrix is the real exchange matrix. -/
theorem qr_iteration_failure : ∃ A Q R : Matrix (Fin 2) (Fin 2) ℝ, A.transpose = A ∧ Q.transpose * Q = 1 ∧ R = 1 ∧ A = Q*R ∧ R*Q = A ∧
      A 0 0 = 0 ∧ A 1 1 = 0 ∧ A.det ≠ 0 := by sorry
/-- A static power-iteration witness for diagonal (2,1) on the second axis. -/
theorem power_axis :
    let f := fun p : ℝ × ℝ =>
      let n := Real.sqrt ((2*p.1)^2 + p.2^2);
      (2*p.1 / n,p.2 / n)
    ∀ k : ℕ, f^[k] (0,1) = (0,1) ∧
      let z := f^[k] (0,1);
      2*z.1^2 + z.2^2 ≠ 2 := by sorry
end Source23
end
end

/-! ## November -/
@[expose] public section
noncomputable section
namespace Archive.November
/-- Both drafts require preservation of sequential limits. Take E = ℝ. The constant zero map satisfies it and misses 1. -/
theorem coverageStep : Continuous (fun _ : ℝ => (0:ℝ)) ∧ ¬ Function.Surjective (fun _ : ℝ => (0:ℝ)) := by sorry
/-- EN = id even supplies representatives for every element. An associative real operation (+) alone does not justify the compatibility substitution. -/
theorem compatibilityStep : Continuous (fun x : ℝ => x) ∧ Function.Surjective (fun x : ℝ => x) ∧ (∀ x y z : ℝ, (x+y)+z=x+(y+z)) ∧
    (∃ x y : ℝ, x-y ≠ x+y) ∧ (∃ x y z : ℝ, (x-y)-z ≠ x-(y-z)) := by sorry
/-- Verify the last calculation *conditional* on the exact two steps it uses. These are extra premises of the argument, not retroactive source axioms. -/
theorem lastCalculation {E : Type*} (EN : ℝ → E) (op : E → E → E) (realOp : ℝ → ℝ → ℝ) (representatives : Function.Surjective EN)
    (transport : ∀ x y, op (EN x) (EN y) = EN (realOp x y)) (assoc : ∀ x y z, realOp (realOp x y) z = realOp x (realOp y z)) :
    ∀ a b c, op (op a b) c = op a (op b c) := by sorry
/-- 2025-10-05. A real nonzero pole under the printed affine map can be on Re(s)=1/2 exactly when the real part of the multiplier vanishes. -/
theorem affineLine (z : ℝ) (hz : z ≠ 0) (b : ℂ) : (1/2 + b * z : ℂ).re = 1/2 ↔ b.re = 0 := by sorry
end Archive.November
end
end

/-! ## Spiral -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace Archive.Spiral
/-- December 15. The archival algebraic displacement identity. -/
theorem radialDifference (a b θ ε : ℝ) : (a+b*θ)*(1+ε) - (a+b*θ) = (a+b*θ)*ε := by sorry
/-- The first displayed definition of an angular gap contains no amplitude. -/
theorem fixedAngularGap (u v δ : ℝ) : deriv (fun _ : ℝ => v-u) δ = 0 := by sorry
/-- Exact evaluation as an affine function of amplitude, with the bounds of integration held fixed as in the displayed partial derivative. -/
theorem radialIntegral (a b k u v δ : ℝ) : (∫ x in u..v, (a+b*x)*(1+δ*Real.sin (k*x))) =
    (∫ x in u..v, a+b*x) + δ * (∫ x in u..v, (a+b*x)*Real.sin (k*x)) := by sorry
/-- The differentiation step in message 86adc534. It applies to the radial integral, independently of whether that integral is an arc length. -/
theorem amplitudeDerivative (a b k u v δ : ℝ) : HasDerivAt (fun d : ℝ => ∫ x in u..v, (a+b*x)*(1+d*Real.sin (k*x)))
      (∫ x in u..v, (a+b*x)*Real.sin (k*x)) δ := by sorry
/-- Message 98af4502, triangle inequality for ordered limits. -/
theorem triangleStep (a b k u v : ℝ) (h : u ≤ v) : |∫ x in u..v, (a+b*x)*Real.sin (k*x)| ≤ ∫ x in u..v, |a| + |b*x| := by sorry
/-- A rising segment with both coefficients positive. -/
theorem positiveResponse : 0 < ∫ x in (0:ℝ)..Real.pi, (1+1*x)*Real.sin (1*x) := by sorry
/-- The proposed equality after the triangle inequality fails already for a=1, b=0, k=1 and angular endpoints 0 and 1/2. -/
theorem incorrectAntiderivative : (∫ x in (0:ℝ)..(1/2), |(1:ℝ)| + |0*x|) ≠ (|(1:ℝ)| + |0/(2*1)|)*((1/2)^2 - 0^2) := by sorry
/-- At a=1, b=0, k=4π and angles 0 and 1/4 the proposed finite-change bound 1/16 per unit change is too small, even for arbitrarily small steps. -/
theorem failedIncrementBound (δ step : ℝ) (hs : 0 < step) : |(∫ x in (0:ℝ)..(1/4), (1+0*x)*(1+(δ+step)*Real.sin ((4*Real.pi)*x))) -
     (∫ x in (0:ℝ)..(1/4), (1+0*x)*(1+δ*Real.sin ((4*Real.pi)*x)))| > (|(1:ℝ)|+|0|/(2*(4*Real.pi)))*((1/4)^2-0^2)*step := by sorry
/-- The claimed radial integral is not general polar arc length. The Archimedean case r=1+x has strictly greater integrated polar speed. -/
theorem radialIsNotArc : (∫ x in (0:ℝ)..1, 1+x) < ∫ x in (0:ℝ)..1, Real.sqrt ((1+x)^2 + 1^2) := by sorry
/-- In 1c13980d the text calls r_p the standard Archimedean radius. Use its own base radius, b=1/10, ε=sin(2θ)/10, θ=π/4. -/
theorem inverseFailure : Real.pi/4 ≠ 1/(1/10) * ((1+(1/10)*(Real.pi/4)) / (1 + Real.sin (2*(Real.pi/4))/10)-1) := by sorry
/-- The claimed top radius 2.5 was multiplied by an exponential. -/
theorem helixEnd : (5/2:ℝ) < (5/2) * Real.exp ((1/5)*(20*2*Real.pi)) := by sorry
/-- A nonzero amplitude does not ensure that a reciprocal radius exists. -/
theorem vanishingRadius : (1:ℝ) ≠ 0 ∧ (1 + 1*(3*Real.pi/2))*(1 + 1*Real.sin (1*(3*Real.pi/2))) = 0 := by sorry
/-- The advertised one-mode variance expression cannot identify amplitude and frequency separately, even if both are positive. -/
theorem varianceCollision : ((1/2,1) : ℝ × ℝ) ≠ (1/4,2) ∧ Real.pi/2 * ((1/2)^2 * 1^2) = Real.pi/2 * ((1/4)^2 * 2^2) := by sorry
/-- A fixed positive integer resolution of one, with two turns, labels the same coordinate twice in the December 18 one-mode formula. -/
theorem repeatedSample : ¬ ∃ ψ : ℝ × ℝ → ℕ × ℕ, ψ ((1+(1/2)*Real.sin (2*Real.pi))*Real.cos (2*Real.pi),
        (1+(1/2)*Real.sin (2*Real.pi))*Real.sin (2*Real.pi)) = (3,5) ∧ ψ ((1+(1/2)*Real.sin (4*Real.pi))*Real.cos (4*Real.pi),
        (1+(1/2)*Real.sin (4*Real.pi))*Real.sin (4*Real.pi)) = (5,7) := by sorry
/-- The May 2025 infinite series need not converge. Distinct frequencies kₙ=4n+1 with k=1, amplitude 1 and angle π/2 produce terms equal to 1. -/
theorem seriesDiverges : ¬ Summable (fun n : ℕ => (1:ℝ) * Real.sin ((4*(n+1:ℝ)+1)*1*(Real.pi/2))) := by sorry
/-- At x=0 and λ=2 the stated approximation has a negative value. -/
theorem invalidLambdaValue : (1:ℝ) - 2*Real.exp (-2*0) < 0 := by sorry
/-- A strictly positive normal density assigns positive mass below zero. The witness uses a unit scale and mean one. -/
theorem negativeLengthMass : 0 < ∫ x in (-1:ℝ)..0, 1/(1*Real.sqrt (2*Real.pi)) * Real.exp (-((x-1)^2)/(2*1^2)) := by sorry
/-- The 1000 endpoint-inclusive angles over two turns are 2i/999 turns. No two integral sample indices differ by precisely one full turn. -/
theorem sampledTurnImpossible (i j : ℤ) : 2*(i:ℝ)/999 - 2*(j:ℝ)/999 ≠ 1 := by sorry
end Archive.Spiral
end
end

/-! ## Image -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace Archive.Spiral
/-- A continuous assignment to integer pairs over a whole traced path is constant. The target has the ordinary subspace topology of integer labels. -/
theorem continuousLabels (k : ℕ) (r : ℝ → ℝ × ℝ) (ψ : ℝ × ℝ → ℕ × ℕ) (hr : ContinuousOn r (Set.Icc 0 (2*Real.pi*k)))
    (hψ : ContinuousOn ψ (r '' Set.Icc 0 (2*Real.pi*k))) : (ψ '' (r '' Set.Icc 0 (2*Real.pi*k))).Subsingleton := by sorry
/-- Recovery of the full December 18 parametric shape would recover its first point. At fixed bit length even this single coordinate is impossible to recover
for all positive scales a, with one nonzero mode and b=1. -/
theorem finiteEncodingImpossible (n : ℕ) : ¬ ∃ (code : (ℝ → ℝ × ℝ) → Fin n → Bool) (read : (Fin n → Bool) → ℝ), ∀ a : ℝ, 0 < a →
        read (code (fun θ => (a*(1+(1/2)*Real.sin θ)*Real.cos θ, (1+(1/2)*Real.sin θ)*Real.sin θ))) = a := by sorry
/-- The stated log-runtime difference vanishes at distinct locations whenever the two observed runtime values agree. -/
theorem equalRuntimes (T : ℝ → ℝ) (x y : ℝ) (h : T x = T y) : |Real.log (T x) - Real.log (T y)| = 0 := by sorry
/-- On a circular helix of fixed radius with z=cθ, the difference of heights after one turn is 2πc, without a radial term. -/
theorem pitch (c θ : ℝ) : c*(θ + 2*Real.pi) - c*θ = 2*Real.pi*c := by sorry
end Archive.Spiral
end
end

/-! ## LogScale -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace Archive.LogScale
/- Source a91995fa. Take α=β=ω=1, ε=0, n=2. The factor x^(β−1)
is 1, so no choice between the printed x and the integration variable t
is required. At ε=0 the runtime is exactly n, strictly increasing and
continuous on the stated domain. -/
/-- With u=log n the function to differentiate is T(exp u). -/
theorem curvatureFailure : deriv (deriv (fun u : ℝ => Real.exp u *
      Real.exp (∫ t in (1:ℝ)..Real.exp u, Real.sin (0*t)))) (Real.log 2) = 2 ∧ Real.sin (0*Real.log 2) - ((2:ℝ)⁻¹) = -1/2 := by sorry
/-- The integrand derivative contributes an extra factor t. -/
theorem amplitudeAtZero : HasDerivAt (fun ε : ℝ => ∫ t in (1:ℝ)..2, Real.sin (ε*t)) (3/2) 0 := by sorry
/-- Exact normalized susceptibility and the distinct right-hand side of the same source equation at α=β=ω=1, ε=0 and n=2. -/
theorem susceptibilityFailure : (1/(2*Real.exp (∫ t in (1:ℝ)..2, Real.sin (0*t)))) *
      |deriv (fun ε : ℝ => 2 * Real.exp (∫ t in (1:ℝ)..2, Real.sin (ε*t))) 0| = 3/2 ∧ |Real.exp (∫ t in (1:ℝ)..2, Real.sin (0*t)) *
      (∫ t in (1:ℝ)..2, Real.cos (0*t))| = 1 := by sorry
end Archive.LogScale
end
end

/-! ## Rates -/
@[expose] public section
noncomputable section
namespace Archive.Cost
/-- Printed hours and ratio have each been rounded to a hundredth. -/
theorem rounded_seconds (hours factor : ℝ) (hh : |hours - 383764182166/100| ≤ 1/200) (hf : |factor - 1381551055748563/100| ≤ 1/200) :
    999999/1000000 < hours*3600/factor ∧ hours*3600/factor < 1000001/1000000 := by sorry
/-- Apply the sinusoidal fractional adjustment to the unit multiplier at epoch k. -/
def factor (k : ℕ) : ℝ := 1 + Real.sin (Real.log ((k:ℝ)+1)/2)/10
/-- Multiply the initial value by the successive epoch multipliers, starting with epoch zero. -/
def running (base : ℝ) : ℕ → ℝ
  | 0 => base
  | k+1 => running base k * factor k
/-- The full recorded 50-epoch sample never reaches a negative phase. Index zero gives a unit multiplier. -/
theorem positive_phase (k : ℕ) (hk : k < 50) : 1 ≤ factor k ∧ factor k ≤ 11/10 ∧ (1 < factor k ↔ 0 < k) := by sorry
/-- Jan 3, 5, 9. Preserve the direction and the factor in the source. The sign restrictions are explicit in this diagnostic. -/
theorem afterLarger (before after ε : ℝ) (hb : 0 < before) (he : 0 < ε) (he' : ε < 1) (eq : before ≤ (1-ε)*after) :
    before < after := by sorry
theorem flatImpossible (before after ε : ℝ) (hb : 0 < before) (ha : 0 ≤ after) (he : 1 ≤ ε) : ¬ before ≤ (1-ε)*after := by sorry
/-- Aug 30, 2024. The printed parameters are retained exactly, interpreting sin and log in the real numbers. -/
def runtime (n : ℕ) : ℝ := 2^n * (1 + 1/10 * Real.sin (1/2 * Real.log (2^n)))
theorem band (n : ℕ) : 9/10 * (2:ℝ)^n ≤ runtime n ∧ runtime n ≤ 11/10 * (2:ℝ)^n := by sorry
theorem firstPrintedIndex : ¬ runtime 1 < 1^2 ∧ ¬ runtime 2 < 2^2 ∧ runtime 3 < 3^2 ∧ (2:ℝ)^3 < 3^2 := by sorry
theorem aboveFromFive (n : ℕ) (hn : 5 ≤ n) : (n:ℝ)^2 < runtime n := by sorry
/-- The cubic comparator in a different message is evaluated separately. -/
theorem cubeAtTwo : runtime 2 < 2^3 ∧ (2:ℝ)^2 < 2^3 := by sorry
/-- Verify the printed rounded difference only. -/
theorem logdetPrinted : |(-4.9117519360:ℝ) - (-4.9117518523)| = 837 / 10000000000 ∧
    abs (|(-4.9117519360:ℝ) - (-4.9117518523)| - 8.4 / 100000000) ≤ 5 / 10000000000 := by sorry
/-- The original vertical arrays contain 1000 samples including the two endpoints. For the 0..10 lift, the exact five-unit difference cannot occur at two
integer indices. -/
theorem fiveNotSampled (i j : ℤ) : (10:ℚ)*j/999 - (10:ℚ)*i/999 ≠ 5 := by sorry
theorem liftDifference (u : ℝ) : 2*(u+1/2)-2*u = 1 ∧ 10*(u+1/2)-10*u = 5 := by sorry
/-- Test the actual June formula on all positive real runtimes, explicitly stating all variable domains. The two-sided bound is a diagnostic. -/
theorem modulation (T ε ω : ℝ) (ht : 0 < T) : T*(1-|ε|) ≤ T*(1+ε*Real.sin (ω*Real.log T)) ∧
    T*(1+ε*Real.sin (ω*Real.log T)) ≤ T*(1+|ε|) := by sorry
end Archive.Cost
end
end

/-! ## September -/
@[expose] public section
noncomputable section
namespace Elastic.EarlyView
/-- The unclamped positive extension of the September 2025 rule. Multiplication by exp(5π/2) shifts its phase by exactly one turn. -/
theorem septemberScale (T : ℝ) (hT : 0 < T) : (Real.exp (5*Real.pi/2) * T) *
      (1 + (1/4) * Real.sin ((4/5) * Real.log (Real.exp (5*Real.pi/2) * T))) =
    Real.exp (5*Real.pi/2) * (T * (1 + (1/4) * Real.sin ((4/5) * Real.log T))) := by sorry
/-- The positive extension stays in the original quarter-width band. -/
theorem septemberBand (T : ℝ) (hT : 0 < T) : (3/4)*T ≤ T * (1 + (1/4) * Real.sin ((4/5) * Real.log T)) ∧
    T * (1 + (1/4) * Real.sin ((4/5) * Real.log T)) ≤ (5/4)*T := by sorry
/-- On the positive branch the derivative lies between 0.55 and 1.45. -/
theorem septemberDerivative (T : ℝ) (hT : 0 < T) : ∃ v : ℝ, 11/20 ≤ v ∧ v ≤ 29/20 ∧
      HasDerivAt (fun t : ℝ => t * (1 + (1/4) * Real.sin ((4/5) * Real.log t))) v T := by sorry
/-- Exact order preservation on all positive inputs. -/
theorem septemberOrder : StrictMonoOn (fun t : ℝ => t * (1 + (1/4) * Real.sin ((4/5) * Real.log t))) (Set.Ioi 0) := by sorry
/-- The archived implementation uses log(max(T,1)). -/
theorem septemberClamp (T : ℝ) : T * (1 + (1/4) * Real.sin ((4/5) * Real.log (max T 1))) =
      if T ≤ 1 then T else T * (1 + (1/4) * Real.sin ((4/5) * Real.log T)) := by sorry
/-- The scaling identity holds for the actual clamped rule from 1 onward. -/
theorem septemberClampedScale (T : ℝ) (hT : 1 ≤ T) : (Real.exp (5*Real.pi/2) * T) *
      (1 + (1/4) * Real.sin ((4/5) * Real.log (max (Real.exp (5*Real.pi/2) * T) 1))) =
    Real.exp (5*Real.pi/2) * (T * (1 + (1/4) * Real.sin ((4/5) * Real.log (max T 1)))) := by sorry
/-- Below the clamp the implementation acts by the identity, so it too orders all positive inputs exactly as before. -/
theorem septemberClampedOrder : StrictMonoOn (fun t : ℝ => t * (1 + (1/4) * Real.sin ((4/5) * Real.log (max t 1))))
      (Set.Ioi 0) := by sorry
end Elastic.EarlyView
end
end

/-! ## YangMills -/
/-!
# Yang–Mills records from 2024
Finite matrix statements and arithmetic checks use the numbers printed in
the drafts. The June lower bound is a hypothesis only in the check of the
implication following that bound. No mass-gap conclusion is assumed or
proved here for a gauge theory.
-/
@[expose] public section
noncomputable section
namespace Elastic.YangMills
open Filter Topology
/-- The energy-difference definition in the manuscripts. -/
def gap (E₀ E₁ : ℝ) := E₁ - E₀
/-- Positivity at a pair of levels is exactly their strict ordering. -/
theorem gap_order (E₀ E₁ : ℝ) : 0 < gap E₀ E₁ ↔ E₀ < E₁ := by sorry
/-- The two June 1 examples give the same subtraction. -/
theorem june_example : (1.456 : ℝ) - 0.123 = 1.333 ∧ 0 < (1.333 : ℝ) := by sorry
/-- The finite Gershgorin theorem in the long June and July texts. The premise spells out the complex eigenvalue equation and a nonzero eigenvector. The
conclusion has an existential disc index. -/
theorem gershgorin (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (hz : ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ i, (∑ j, A i j * v j) = z * v i) :
    ∃ i, ‖z - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by sorry
/-- What follows from the displayed C/a estimate at positive spacing. The estimate itself is not established by the source. -/
theorem conditional_nonzero (a C Δ : ℝ) (ha : 0 < a) (hc : 0 < C) (hb : C/a ≤ Δ) : 0 < Δ := by sorry
/-- As stated in the source, a is positive and tends to zero, and a fixed positive C is independent of N. With those premises, the asserted lower bound forces
unbounded growth in the very units in which it is written. -/
theorem conditional_limit (a Δ : ℕ → ℝ) (C : ℝ) (ha : ∀ n, 0 < a n) (hlim : Tendsto a atTop (𝓝 0))
    (hc : 0 < C) (hb : ∀ n, C / a n ≤ Δ n) : Tendsto Δ atTop atTop := by sorry
/-- Printed hours in the numerical diagonalization and Monte Carlo columns at sizes 8, 16, 24 and 32, respectively. -/
theorem reported_hours : (0.5 : ℝ) < 2.0 ∧ (2.0 : ℝ) < 12.0 ∧ (8.0 : ℝ) < 48.0 ∧ (24.0 : ℝ) < 192.0 := by sorry
/-- Printed memory usage in GB, in the same row order. -/
theorem reported_memory : (0.2 : ℝ) < 0.5 ∧ (1.5 : ℝ) < 4.0 ∧ (8.0 : ℝ) < 20.0 ∧ (32.0 : ℝ) < 80.0 := by sorry
/-- Exact-arithmetic reading of the 100-point inclusive coupling grid. -/
def grid (k : Fin 100) : ℝ := 0.1 + (2.0 - 0.1) * k.val / 99
/-- The archived first plotting rule. ξ is the sampled normal variate. No claim is made about the value drawn in a particular execution. -/
def plotted (g ξ : ℝ) := 0.2 * Real.sqrt g + 0.1 * ξ
/-- The archived second plotting rule. The four inputs are separate draws. -/
def plottedBySize (g ξ₈ ξ₁₆ ξ₂₄ ξ₃₂ : ℝ) :=
  (0.2 * Real.sqrt g + 0.02 * ξ₈,
   0.3 * Real.sqrt g + 0.02 * ξ₁₆,
   0.35 * Real.sqrt g + 0.02 * ξ₂₄,
   0.4 * Real.sqrt g + 0.02 * ξ₃₂)
/-- The first formula permits a drop between the first two grid points. This addresses monotonicity as a property of the formula, not an unseen plot. -/
theorem plot_can_decrease : grid 0 < grid 1 ∧ plotted (grid 1) (-1) < plotted (grid 0) 1 := by sorry
/-- The displayed coefficient, with its ordinary nonzero-denominator domain. -/
def beta (N : ℕ) (g : ℝ) : Option ℝ :=
  if g = 0 then none else some (2*N / g^2)
/-- The four link variables in the order of the written plaquette product. The caller supplies the links at their indicated lattice sites. -/
def plaquette {N : ℕ} (u v u' v' : Matrix (Fin N) (Fin N) ℂ) :=
  u * v * u'.conjTranspose * v'.conjTranspose
/-- The four-direction action from the August text, written in terms of the indicated plaquette matrices. The geometric link constraints are separate from this
expression. -/
def wilsonAction {X : Type*} (Λ : Finset X) (N : ℕ) (β : ℝ)
    (U : X → Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) : Option ℝ :=
  if N = 0 then none else
    some (β * ∑ x ∈ Λ, ∑ μ : Fin 4, ∑ ν : Fin 4,
      if μ < ν then 1 - (1 / (N : ℝ)) * (∑ k : Fin N, U x μ ν k k).re else 0)
end Elastic.YangMills
end
end

/-! ## Source25 -/
/-!
# Literal statements and arithmetic checks from the 2025 records
The source ledger identifies each statement. The axioms of the real-valued
EN extract and its ensuing proposed identities are kept separate. Decimal
coefficients in mathematical formulas have their exact real values.
-/
@[expose] public section
noncomputable section
namespace Elastic.Source25
open Filter Topology
/-- All three conditions from section 1 of the text extracted twice in May. -/
def Foundation (EN : ℝ → ℝ) : Prop :=
  Function.Bijective EN ∧ StrictMono EN ∧
  ∀ a, Tendsto EN (𝓝[≠] a) (𝓝 (EN a))
/-- Section 2.2, for an arbitrary convergent real sequence. -/
theorem sequence_limit (EN : ℝ → ℝ) (h : Foundation EN) (x : ℕ → ℝ) (l : ℝ) (hx : Tendsto x atTop (𝓝 l)) :
    Tendsto (fun n => EN (x n)) atTop (𝓝 (EN l)) := by sorry
theorem order_preserved (EN : ℝ → ℝ) (h : Foundation EN) (x y : ℝ) : (EN x < EN y ↔ x < y) ∧ (EN x ≤ EN y ↔ x ≤ y) := by sorry
/-- A single admissible map witnesses each failure below. -/
theorem shift_allowed : Foundation (fun x => x + 1) := by sorry
/-- Section 2.1. All three equalities fail even using the same pair (1,1). The fourth conjunct records the distinct possible zero-denominator defect. -/
theorem arithmetic_failure : ∃ EN : ℝ → ℝ, Foundation EN ∧ EN 1 + EN 1 ≠ EN (1+1) ∧ EN 1 * EN 1 ≠ EN (1*1) ∧
      ((1:ℝ) ≠ 0 ∧ EN 1 ≠ 0 ∧ EN (1/1) ≠ EN 1 / EN 1) ∧ ∃ y, y ≠ 0 ∧ EN y = 0 := by sorry
/-- Section 4.1. For f identically zero, both ordinary derivatives exist. The derivative of the transformed function is not EN of the derivative. -/
theorem derivative_failure : ∃ EN : ℝ → ℝ, Foundation EN ∧ ∃ f : ℝ → ℝ, ∀ x, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (EN ∘ f) x ∧
      deriv (EN ∘ f) x ≠ EN (deriv f x) := by sorry
/-- Section 4.1, indefinite integrals. Even EN applied to the zero antiderivative of the zero function fails to be an antiderivative of EN ∘ f. -/
theorem antiderivative_failure : ∃ EN : ℝ → ℝ, Foundation EN ∧ ∃ f F : ℝ → ℝ, (∀ x, HasDerivAt F (f x) x) ∧
      ∀ x, ¬HasDerivAt (EN ∘ F) (EN (f x)) x := by sorry
/-- First October walk. Python range has an exclusive endpoint. A candidate start 3k is included exactly when 3k < length−3. -/
theorem oct6_first_range (n k : ℕ) : 3*k < n-3 ↔ k < (n-1)/3 := by sorry
/-- Second October walk. Its distinct exclusive endpoint is length−2. -/
theorem oct6_second_range (n k : ℕ) : 3*k < n-2 ↔ k < n/3 := by sorry
/-- The coordinate arithmetic as written in the two separate source cells. -/
def firstCoordinate (d : Fin 10) : ℝ := ((d.val : ℝ) / 9) - 0.5
/-- Translate an input digit by subtracting the midpoint of zero and nine. -/
def secondCoordinate (d : Fin 10) : ℝ := (d.val : ℝ) - 4.5
theorem centered_digits (d : Fin 10) : -0.5 ≤ firstCoordinate d ∧ firstCoordinate d ≤ 0.5 ∧
    -4.5 ≤ secondCoordinate d ∧ secondCoordinate d ≤ 4.5 := by sorry
/-- The actual number of triples selected from inputs of the specified lengths. This check assumes no particular textual format for π. -/
theorem range_counts : ((9999-1)/3 : ℕ) = 3332 ∧ ((10000-1)/3 : ℕ) = 3333 ∧ (10000/3 : ℕ) = 3333 ∧ (9999/3 : ℕ) = 3333 := by sorry
/-- The x,y,z coordinate formulas of 7610004f, 4e543d5d, aad4cc9e and 5c2be70f. Here t is the normalized position in the array. -/
def flatPlot (t : ℝ) : ℝ × ℝ :=
  (20*t*Real.cos (50*Real.pi*t), 20*t*Real.sin (50*Real.pi*t))
/-- Use a linear radius and add the height from negative ten to ten over a normalized turn parameter. -/
def raisedPlot (t : ℝ) : ℝ × ℝ × ℝ :=
  (20*t*Real.cos (50*Real.pi*t), 20*t*Real.sin (50*Real.pi*t), -10+20*t)
/-- Use a square-root radius and a height twice the normalized parameter. -/
def animationPlot (t : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sqrt (2*t)*Real.cos (20*Real.pi*t), Real.sqrt (2*t)*Real.sin (20*Real.pi*t), 2*t)
/-- Use an affine radius, ten turns and a linear height on the unit parameter interval. -/
def constantPlot (t : ℝ) : ℝ × ℝ × ℝ :=
  ((0.5 + 2*t)*Real.cos (2*Real.pi*10*t), (0.5 + 2*t)*Real.sin (2*Real.pi*10*t), -1+2*t)
/-- The recorded animation normalizes depths ranging from 0 to 2. -/
theorem alpha_channel (t : ℝ) : ((animationPlot t).2.2-0)/(2-0) = t := by sorry
/-- 5c2be70f uses five input arrays and 120 animation frames. Each input returns every fifth frame at a new azimuth. -/
theorem frame_schedule (frame : ℕ) : (frame + 5) % 5 = frame % 5 ∧ (frame + 5)*4 = frame*4 + 20 := by sorry
/-- SymPy rendered these residuals without assigning a parameterization. The two nonzero premises on the division expression record its actual domain as a
partial mathematical expression. -/
def addResidual (EN : ℝ → ℝ) (x y : ℝ) := EN x + EN y - EN (x + y)
/-- Subtract the image of the product from the product of the separate images. -/
def mulResidual (EN : ℝ → ℝ) (x y : ℝ) := EN x * EN y - EN (x * y)
/-- Subtract the image of the quotient from the quotient of the images when both divisions exist. -/
def divResidual (EN : ℝ → ℝ) (x y : ℝ) : Option ℝ :=
  if y = 0 ∨ EN y = 0 then none else some (EN x / EN y - EN (x/y))
/-- Pointwise version of the displayed differential equation. -/
def equationAt (EN x : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt (EN ∘ x) (EN (f t (x t))) t
/-- On the constant zero trajectory with zero field, EN of the derivative agrees with EN of the field. The ordinary derivative of the composition fails the same
equation. This checks the two alternatives actually printed. -/
theorem ode_alternatives : ∃ EN : ℝ → ℝ, Foundation EN ∧ ∃ x : ℝ → ℝ, ∃ f : ℝ → ℝ → ℝ, ∀ t,
      EN (deriv x t) = EN (f t (x t)) ∧ ¬ equationAt EN x f t := by sorry
/-- The archived table's own count columns are d² and 2dr, respectively. With r = int(512 × 0.2), the claimed 80 percent reduction fails. -/
theorem matrix_claim_fails : (512 * 2 / 10 : ℕ) = 102 ∧ ¬ 5 * (2 * 512 * 102 : ℕ) ≤ 512^2 := by sorry
/-- Numerical timings printed in the same table, in hundredths of a millisecond. -/
theorem printed_time_order : (167:ℕ) < 250 := by sorry
/-- Part C uses max(T,1) in both logarithms, and T is the actual input to each function. The susceptibility body omits the supplied eps argument. -/
def runtime (T eps omega : ℝ) :=
  T * (1 + eps * Real.sin (omega * Real.log (max T 1)))
/-- The magnitude of the sinusoidal term at the clamped logarithmic scale, independent of amplitude. -/
def susceptibility (T _eps omega : ℝ) :=
  |Real.sin (omega * Real.log (max T 1))|
/-- Divide the absolute change by the three-halves power of one plus the squared input. -/
def curvatureProxy (T dT : ℝ) :=
  |dT| / ((1 + T*T) ^ (1.5 : ℝ))
theorem sample_count : (600-10 : ℕ) = 590 := by sorry
/-- 2fc451de. Fibonacci terminal digits repeat after 60 terms. -/
theorem fibonacci_last_digit (n : ℕ) : Nat.fib (n + 60) % 10 = Nat.fib n % 10 := by sorry
/-- The directions in the ten-point compass are unit vectors. -/
theorem compass_step (d : Fin 10) :
    let θ := (d.val : ℝ) * (2 * Real.pi / 10)
    Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by sorry
/-- The cumulative heading is a different rule. Its steps too have unit length. -/
theorem turning_step (angle : ℝ) (d : Fin 10) :
    let θ := angle + (d.val : ℝ) * (2 * Real.pi / 10)
    Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by sorry
/-- The matrix in f1e80ae7 acts on the previous direction. -/
theorem rotation_step (x y angle : ℝ) : (Real.cos angle*x - Real.sin angle*y)^2 +
    (Real.sin angle*x + Real.cos angle*y)^2 = x^2 + y^2 := by sorry
/-- A concrete mismatch between a one-based prime position and a zero-based array subscript equal to that prime. The fourth position is composite. -/
theorem subscript_failure : Nat.Prime 3 ∧ ¬ Nat.Prime (3+1) ∧ (3:ℕ) ≠ 3-1 := by sorry
/-- A leading integer digit at zero-based index 0 puts the first decimal digit at index 1. The six indices beginning at 761 omit 767. -/
theorem highlight_indices : (761:ℕ) + 6 = 767 ∧ ¬ ((761:ℕ) ≤ 767 ∧ 767 < 761 + 6) := by sorry
theorem shell_size : (10000:ℕ) / 100 = 100 ∧ (10000:ℕ) % 100 = 0 := by sorry
/-- The division by nine in digit coloring sends the two extreme digits to the endpoints of the color scale. -/
theorem digit_scale : (0:ℝ) / 9 = 0 ∧ (9:ℝ) / 9 = 1 := by sorry
end Elastic.Source25
end
end

/-! ## Records -/
@[expose] public section
noncomputable section
namespace Archive.Further
/-- No single diagonal in a fourteen by fourteen grid can have twenty-five distinct cells. -/
theorem diagonalLimit (f : Fin 25 → Fin 14 × Fin 14) (h : ∀ i, (f i).1.val + (f i).2.val = 13) : ¬ Function.Injective f := by sorry
/-- Already the probability mass at 11 exceeds the claimed entire tail. The integer comparison uses p=7/25, 1−p=18/25 and clears denominators. -/
theorem binomialMass : 23 * 25^25 < Nat.choose 25 11 * 7^11 * 18^14 * 100000 := by sorry
/-- For a successor on a spiral indexed by consecutive integers there are no periodic points. -/
theorem noPeriodicBooths {X : Type*} (T : X → X) (idx : X → ℕ) (step : ∀ x, idx (T x) = idx x + 1) (x : X) (k : ℕ) (hk : 0 < k) :
    T^[k] x ≠ x := by sorry
/-- The fixed-point exponential series is identically one in this model. -/
theorem successorZeta {X : Type*} (T : X → X) (idx : X → ℕ) (step : ∀ x, idx (T x) = idx x + 1) (primeWeight : X → ℂ) (z : ℂ) :
    Complex.exp (∑' k : ℕ, z^(k+1)/(k+1) * ∑' x : {x : X // T^[k+1] x = x}, primeWeight x.val) = 1 := by sorry
/-- A radial sum over finitely many vertices vanishes when the window is zero at all their offsets. -/
theorem shellOutside {I : Type*} [Fintype I] (weight radius : I → ℝ) (window : ℝ → ℝ)
    (r B : ℝ) (h : ∀ x, x < -B → window x = 0) (far : ∀ i, radius i + B < r) : (∑ i, window (radius i - r) * weight i) = 0 := by sorry
/-- Index zero and index 4999 of the May plot both have coordinates (1,0). The 50-point highlight selection includes both. -/
theorem mayEndpoints :
    let r := fun t : ℝ => 1 + (10/100)*Real.sin t + (7/100)*Real.sin (2*t)
      - (5/100)*Real.sin (3*t) + (3/100)*Real.sin (5*t) - (2/100)*Real.sin (8*t)
    let pt := fun t : ℝ => (r t*Real.cos t,r t*Real.sin t)
    pt 0 = (1,0) ∧ pt (2*Real.pi*20) = (1,0) := by sorry
/-- The October camera animation uses radius sqrt(z), giving exactly this surface. -/
theorem depthRadius (z θ : ℝ) (hz : 0 ≤ z) : (Real.sqrt z * Real.cos θ)^2 + (Real.sqrt z * Real.sin θ)^2 = z := by sorry
/-- In the September 2024 exponent rewrite, the holomorphic identity function and σ=t=1 exhibit the missing cross term. -/
theorem exponentMismatch : (1 + Complex.I)*(1 + Complex.I) ≠ 1*1 + Complex.I*Complex.I := by sorry
/-- The allowed entire constant modulation φ=2 gives an ordinary regular point at s=1 for the continued composition ζ(2s). -/
theorem regularAtOne : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (s*2)) 1 := by sorry
/-- Positive constant modulation on the critical line need not be one. -/
theorem positivityNotIdentity : (0:ℝ) < 2 ∧ (2:ℂ) ≠ 1 := by sorry
/-- A polynomial modulation positive on the critical line can move the preimage of the classical trivial zero −2 into the open strip. -/
theorem offLineZero : ∃ φ : ℂ → ℂ, Differentiable ℂ φ ∧ (∀ t : ℝ, ∃ y : ℝ, 0 < y ∧ φ (1/2 + t*Complex.I) = y) ∧
      (3/4 : ℂ).re ≠ 1/2 ∧ riemannZeta (3/4 * φ (3/4)) = 0 := by sorry
/-- A test of the missing distributional assumption. With 16 ones and one eighteen, choosing a gap uniformly gives the displayed mean and variance. The tail
exceeds the proposed bound. This is not a test of Gaussian data. -/
theorem gapTest : (16*1+18)/17 = (2:ℝ) ∧ (16*(1-2)^2+(18-2)^2)/17=(4:ℝ)^2 ∧
    |(1:ℝ)-2| ≤ 15 ∧ |(18:ℝ)-2| > 15 ∧ (1:ℝ)/17 > 2*Real.exp (-(15^2)/(2*4^2)) := by sorry
end Archive.Further
end
end

/-! ## Zeta -/
@[expose] public section
noncomputable section
namespace Archive.ElasticZeta
open Complex
/-
The August 23 extract defines an exponent s * φ(s). We check the
line-93 hypotheses on a polynomial and evaluate the continued composite
s ↦ riemannZeta (s * φ s). No series equality outside its domain of
convergence, or classification of the original zeta zeros, is asserted.
-/
/-- An entire quadratic used to test conclusions about the transformed zeta argument. -/
def testPhi (s : ℂ) : ℂ := 1 - 144 * (s - 1/2)^2
theorem entireTest : Differentiable ℂ testPhi := by sorry
theorem lineValue (t : ℝ) : testPhi (1/2 + t*I) = ↑(1 + 144*t^2 : ℝ) := by sorry
theorem linePositive (s : ℂ) (hs : s.re = 1/2) : (testPhi s).im = 0 ∧ 0 < (testPhi s).re := by sorry
theorem positiveDoesNotMeanOne : testPhi (1/2 + I) ≠ 1 := by sorry
theorem stripZero : ∃ z : ℂ, 0 < z.re ∧ z.re < 1 ∧ z.re ≠ 1/2 ∧ z * testPhi z = -2 ∧ riemannZeta (z * testPhi z) = 0 := by sorry
/-- Line 79 separates the arguments of the elasticity function. The same polynomial violates that equality already at σ=1/2, t=1. -/
theorem exponentSplit : ((1/2:ℂ) + I) * testPhi (1/2 + I) ≠ (1/2:ℂ) * testPhi (1/2) + I * testPhi I := by sorry
theorem noPoleAtOneForTwo : DifferentiableAt ℂ (fun z => riemannZeta (z * 2)) 1 := by sorry
end Archive.ElasticZeta
end
end

@[expose] public section
noncomputable section
namespace OriginalArithmetic
/-- Add the two first components and the two second components separately. -/
def plus (A B : ℝ × ℝ) : ℝ × ℝ := (A.1+B.1,A.2+B.2)
/-- Multiply corresponding components without sorting the outputs. -/
def times (A B : ℝ × ℝ) : ℝ × ℝ := (A.1*B.1,A.2*B.2)
theorem endpoint_identities (A B C : ℝ × ℝ) :
    plus A (plus B C) = plus (plus A B) C ∧ plus A B = plus B A ∧
    times A (plus B C) = plus (times A B) (times A C) := by sorry
theorem endpoint_example : plus (2,3) (1,2) = (3,5) ∧ times (2,3) (1,2) = (2,6) := by sorry
/-- All sums obtained by choosing one real number from each set. -/
def sums (A B : Set ℝ) := Set.image2 (· + ·) A B
/-- All products obtained by choosing one real number from each set. -/
def products (A B : Set ℝ) := Set.image2 (· * ·) A B
theorem distributive_inclusion (A B C : Set ℝ) :
    products A (sums B C) ⊆ sums (products A B) (products A C) := by sorry
theorem full_distributivity_iff (l u : ℝ) (ordered : l ≤ u) :
    (∀ a b c d : ℝ, a ≤ b → c ≤ d →
      products (Set.Icc l u) (sums (Set.Icc a b) (Set.Icc c d)) =
      sums (products (Set.Icc l u) (Set.Icc a b))
        (products (Set.Icc l u) (Set.Icc c d))) ↔ l = u := by sorry
theorem unique_output_test :
    ∃ f : ℝ → ℝ, (∀ x, ∃! y, y = f x) ∧ ¬ Function.Injective f ∧ ¬ Function.Surjective f := by sorry
theorem single_output {E : Type*} (f : ℝ → E) (x : ℝ) :
    ¬ ∃ a b, a ≠ b ∧ a = f x ∧ b = f x := by sorry
theorem transported_laws_iff {E : Type*} (EN : ℝ ≃ E) (add mul : E → E → E) :
    ((∀ x y, EN (x + y) = add (EN x) (EN y)) ∧
     (∀ x y, EN (x * y) = mul (EN x) (EN y))) ↔
    ((∀ a b, add a b = EN (EN.symm a + EN.symm b)) ∧
     (∀ a b, mul a b = EN (EN.symm a * EN.symm b))) := by sorry
theorem real_arithmetic_dichotomy (EN : ℝ → ℝ)
    (add : ∀ x y, EN x + EN y = EN (x+y))
    (mul : ∀ x y, EN x * EN y = EN (x*y)) :
    (∀ x, EN x = 0) ∨ (∀ x, EN x = x) := by sorry
theorem difference_law (EN : ℝ → ℝ)
    (add : ∀ x y, EN x + EN y = EN (x+y)) (x y : ℝ) :
    EN x - EN y = EN (x-y) := by sorry
theorem displayed_quadratic (x : ℝ) :
    0.865 ≤ 0.0002*x^2 - 0.01*x + 0.99 ∧
    (0.0002*x^2 - 0.01*x + 0.99 = 0.865 ↔ x = 25) := by sorry
end OriginalArithmetic
end
end
@[expose] public section
noncomputable section
namespace OriginalSpirals
/-- Exponential radius at real parameter t, with initial scale a and rate k. -/
def radius (a k t : ℝ) := a * Real.exp (k*t)
theorem equal_radius_iff (a b k m t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    radius a k t = radius b m t ↔
      Real.log a + k*t = Real.log b + m*t := by sorry
theorem four_at_one_parameter (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (t : ℝ) :
    (radius a 0.5 t = radius b 0.75 t ∧
     radius b 0.75 t = radius c 1.0 t ∧
     radius c 1.0 t = radius d 1.25 t) ↔
    (t = 4*(Real.log a - Real.log b) ∧
     Real.log a - Real.log b = Real.log b - Real.log c ∧
     Real.log b - Real.log c = Real.log c - Real.log d) := by sorry
theorem four_intersection_criterion (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    (∃! t : ℝ, radius a 0.5 t = radius b 0.75 t ∧
     radius b 0.75 t = radius c 1.0 t ∧
     radius c 1.0 t = radius d 1.25 t) ↔
    (a*c = b*b ∧ b*d = c*c) := by sorry
theorem first_law_consequence (E W : ℝ → ℝ) (he : Differentiable ℝ E)
    (hw : Differentiable ℝ W) (law : ∀ t, deriv E t = deriv W t) (s t : ℝ) :
    E t - W t = E s - W s := by sorry
theorem second_law_consequence (S : ℝ → ℝ) (hs : Differentiable ℝ S)
    (law : ∀ t, 0 ≤ deriv S t) : Monotone S := by sorry
end OriginalSpirals
end
end
@[expose] public section
noncomputable section
namespace Elastic.FurtherReadings
theorem all_products_equivalent {G : Type*} (op : G → G → G) (e : G)
    (rightId : ∀ a, op a e = a) (rel : G → G → Prop) (eqv : Equivalence rel) :
    (∀ a b, rel (op a b) e) ↔ ∀ x y, rel x y := by sorry
theorem branches_agree (δ ω : ℝ) : δ + ω = δ - ω ↔ ω = 0 := by sorry
theorem unobserved_successor (n : ℕ) (f : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, (∀ i ≤ n+1, g i = f i) ∧ g (n+2) ≠ g (n+1) + g n := by sorry
theorem parameter_independent (F : ℕ → ℝ → ℝ)
    (recurrence : ∀ n d, F (n+2) d = F (n+1) d + F n d)
    (d e : ℝ) (h₀ : F 0 d = F 0 e) (h₁ : F 1 d = F 1 e) :
    ∀ n, F n d = F n e := by sorry
theorem pointwise_bound {M : Type*} (C : M → ℕ → ℝ) (m : M) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ C m n ≤ c := by sorry
theorem free_offset (C : ℝ → ℝ) (d x k t : ℝ) (h : HasDerivAt C d x) :
    ∃ ρ : ℝ → ℝ, HasDerivAt ρ (k*d) x ∧ ρ x = t := by sorry
end Elastic.FurtherReadings
end
end
@[expose] public section
noncomputable section
namespace Elastic.TheChart
/-- Apply the archived sinusoidal modulation to the real input x. -/
def en (x ε : ℝ) := x * (1 + ε * Real.sin (x / 10))
/-- Evaluate the blue curve at an integer index and real slider setting. -/
def blue (n : ℕ) (ε : ℝ) := en n ε * (n:ℝ)^2
theorem zeroSetting (n : ℕ) : blue n 0 = (n:ℝ)^3 := by sorry
theorem phase (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20) :
    0 < Real.sin ((n:ℝ) / 10) := by sorry
theorem envelope (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    (n:ℝ)^3 ≤ blue n ε ∧ blue n ε ≤ 2 * (n:ℝ)^3 := by sorry
theorem strictlyRises (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20) :
    StrictMono (blue n) := by sorry
theorem logarithmicBand (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    Real.log ((n:ℝ)^3) / Real.log 2 ≤ Real.log (blue n ε) / Real.log 2 ∧
    Real.log (blue n ε) / Real.log 2 ≤ Real.log ((n:ℝ)^3) / Real.log 2 + 1 := by sorry
theorem smallIndices (n : ℕ) (h : 2 ≤ n) (hh : n ≤ 9)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    (2:ℝ)^n < blue n ε := by sorry
theorem outerIndices (n : ℕ) (h : n = 1 ∨ 12 ≤ n) (hh : n ≤ 20)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    blue n ε < (2:ℝ)^n := by sorry
theorem switchingIndices (n : ℕ) (h : n = 10 ∨ n = 11) :
    blue n 0 < (2:ℝ)^n ∧ (2:ℝ)^n < blue n 1 := by sorry
theorem realEquality (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20) :
    (∃ ε ∈ Set.Icc (0:ℝ) 1, blue n ε = (2:ℝ)^n) ↔ n = 10 ∨ n = 11 := by sorry
theorem stepCrossing :
    blue 10 0.02 < (2:ℝ)^10 ∧ (2:ℝ)^10 < blue 10 0.03 ∧
    blue 11 0.60 < (2:ℝ)^11 ∧ (2:ℝ)^11 < blue 11 0.61 := by sorry
theorem noGridEquality (n i : ℕ) (hn : 1 ≤ n) (hu : n ≤ 20) (hi : i ≤ 100) :
    blue n ((i:ℝ)/100) ≠ (2:ℝ)^n := by sorry
theorem doubling (ε : ℝ) (h : 0 < ε) :
    (1+ε) ^ (1 / (Real.log (1+ε) / Real.log 2)) = (2:ℝ) := by sorry
end Elastic.TheChart
end
end
@[expose] public section
noncomputable section
namespace Elastic.SpiralTable
/-- The truncated trace expression at z, with t supplying the coefficients. -/
def loggedSum (t : ℕ → ℝ) (z : ℝ) :=
  -(∑ j ∈ Finset.range 10, z^(j+1) / ((j:ℝ)+1) * t (j+1))
theorem growth (t : ℕ → ℝ) (hn : ∀ k, 1 ≤ k → k ≤ 10 → 0 ≤ t k) :
    loggedSum t 0.3 ≤ (3/2) * loggedSum t 0.2 := by sorry
theorem printedPairs (t : ℕ → ℝ) (hn : ∀ k, 1 ≤ k → k ≤ 10 → 0 ≤ t k)
    (u v : ℝ)
    (hp : (u = -5.106770 ∧ v = -5.781457) ∨
          (u = -5.109598 ∧ v = -5.784758) ∨
          (u = -5.114925 ∧ v = -5.790732)) :
    ¬ (|loggedSum t 0.2 - u| ≤ 0.0000005 ∧ |loggedSum t 0.3 - v| ≤ 0.0000005) := by sorry
theorem reportedErrors :
    (3.2:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (6.6:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (4.5:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (8.9:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (8.1:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (9.3:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) := by sorry
theorem rmsOrder :
    (17.95:ℝ) < 18.92 ∧ (18.92:ℝ) < 20.63 ∧
    (17.74:ℝ) < 18.67 ∧ (18.67:ℝ) < 20.28 ∧
    (17.41:ℝ) < 18.31 ∧ (18.31:ℝ) < 19.90 := by sorry
theorem colourRange (r lo hi : ℝ) (hl : lo ≤ r) (hh : r ≤ hi) (hne : lo < hi) :
    0 ≤ (r-lo)/(hi-lo) ∧ (r-lo)/(hi-lo) ≤ 1 := by sorry
end Elastic.SpiralTable
end
end
