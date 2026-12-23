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

One comparison checks the two original proof collections. Their mathematical
declarations appear in order, with a common import list. The declaration map
identifies each source file, statement and proof.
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

theorem addition_commutes (x y : State) : add x y = add y x := by
  simp only [add, add_comm]

theorem multiplication_commutes (x y : State) : mul x y = mul y x := by
  simp only [mul, mul_comm]

theorem addition_domain (x y : State) (hx : ok x) (hy : ok y) :
    ok (add x y) ↔ x.2 + y.2 ≤ 1 :=
  ⟨fun h => h.2, fun h => ⟨add_nonneg hx.1 hy.1,h⟩⟩

theorem addition_not_closed : ¬ ∀ x y : State, ok x → ok y → ok (add x y) := by
  intro h
  have hc := h (1,1) (1,1) (by norm_num [ok]) (by norm_num [ok])
  norm_num [ok,add] at hc

theorem multiplication_closed (x y : State) (hx : ok x) (hy : ok y) :
    ok (mul x y) :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩

/-- Even grant a restriction to triples for which *both* bracketings,
including every intermediate pair, remain in the declared domain. -/
def AssocOnLegal (op : State → State → State) : Prop :=
  ∀ x y z : State, ok x → ok y → ok z →
    ok (op x y) → ok (op y z) →
    ok (op (op x y) z) → ok (op x (op y z)) →
    op (op x y) z = op x (op y z)

theorem addition_associativity_refuted : ¬ AssocOnLegal add := by
  intro h
  have he := h (2,1/10) (3,2/10) (5,3/10)
  norm_num [ok,add,V,Prod.mk.injEq] at he

theorem multiplication_associativity_refuted : ¬ AssocOnLegal mul := by
  intro h
  have he := h (2,1/10) (3,2/10) (5,3/10)
  norm_num [ok,mul,V,Prod.mk.injEq] at he

/-- Directly evaluate the two composites. Both base and elasticity are retained. -/
theorem both_groupings :
    let x : State := (2,1/10)
    let y : State := (3,2/10)
    let z : State := (5,3/10)
    add (add x y) z = (1404/100, 6/10) ∧
    add x (add y z) = (1735/100, 6/10) ∧
    mul (mul x y) z = (525096/10000, 6/1000) ∧
    mul x (mul y z) = (545688/10000, 6/1000) := by
  norm_num [add,mul,V,Prod.mk.injEq]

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

/-- Both endpoint pairs remain ordered, and every real number in
either resulting interval occurs for a choice of the two inputs. -/
theorem real_interval_ranges (a b : ℝ × ℝ) (ha : a.1 ≤ a.2) (hb : b.1 ≤ b.2) :
    (sum a b).1 ≤ (sum a b).2 ∧ (product a b).1 ≤ (product a b).2 ∧
    Set.Icc (sum a b).1 (sum a b).2 =
      Set.image2 (· + ·) (Set.Icc a.1 a.2) (Set.Icc b.1 b.2) ∧
    Set.Icc (product a b).1 (product a b).2 =
      Set.image2 (· * ·) (Set.Icc a.1 a.2) (Set.Icc b.1 b.2) := by
  have al := Set.left_mem_Icc.mpr ha
  have au := Set.right_mem_Icc.mpr ha
  have bl := Set.left_mem_Icc.mpr hb
  have bu := Set.right_mem_Icc.mpr hb
  refine ⟨add_le_add ha hb, closedProduct a b, Set.Subset.antisymm ?_ ?_,
    Set.Subset.antisymm ?_ ?_⟩
  · exact (between (a:=a) (b:=b) (· + ·) (continuous_fst.add continuous_snd)).out
      (Set.mem_image2_of_mem al bl) (Set.mem_image2_of_mem au bu)
  · exact Set.image2_subset_iff.mpr (fun _ hx _ hy =>
      ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩)
  · apply (between (a:=a) (b:=b) (· * ·) (continuous_fst.mul continuous_snd)).out
    · exact low (low (Set.mem_image2_of_mem al bl) (Set.mem_image2_of_mem al bu))
        (low (Set.mem_image2_of_mem au bl) (Set.mem_image2_of_mem au bu))
    · exact high (high (Set.mem_image2_of_mem al bl) (Set.mem_image2_of_mem al bu))
        (high (Set.mem_image2_of_mem au bl) (Set.mem_image2_of_mem au bu))
  · apply Set.image2_subset_iff.mpr
    intro x hx y hy
    apply along hx
    all_goals
      rw [mul_comm]
      apply along hy
      all_goals rw [mul_comm]; simp [product, min_le_iff, le_max_iff]

/-- Both operations are commutative and associative on ordered pairs. -/
theorem real_interval_laws (a b c : ℝ × ℝ)
    (ha : a.1 ≤ a.2) (hb : b.1 ≤ b.2) (hc : c.1 ≤ c.2) :
    sum a b = sum b a ∧ product a b = product b a ∧
    sum a (sum b c) = sum (sum a b) c ∧
    product a (product b c) = product (product a b) c := by
  refine ⟨by simp only [sum,add_comm], ?_, by simp only [sum,add_assoc], ?_⟩
  · apply Prod.ext_iff.mpr
    rw [← Set.Icc_eq_Icc_iff (closedProduct a b),
      (real_interval_ranges a b ha hb).2.2.2, (real_interval_ranges b a hb ha).2.2.2]
    exact Set.image2_comm mul_comm
  · apply Prod.ext_iff.mpr
    rw [← Set.Icc_eq_Icc_iff (closedProduct a (product b c)),
      (real_interval_ranges a (product b c) ha (closedProduct b c)).2.2.2,
      (real_interval_ranges (product a b) c (closedProduct a b) hc).2.2.2,
      (real_interval_ranges a b ha hb).2.2.2, (real_interval_ranges b c hb hc).2.2.2]
    exact (Set.image2_assoc mul_assoc).symm

/-- The proposed e-AND is numerical multiplication on probability ranges.
No assertion identifies that product with the probability of an intersection. -/
theorem probability_product (a b : ℝ × ℝ)
    (ha : 0 ≤ a.1) (ha' : a.1 ≤ a.2) (ha'' : a.2 ≤ 1)
    (hb : 0 ≤ b.1) (hb' : b.1 ≤ b.2) (hb'' : b.2 ≤ 1) :
    product a b = (a.1*b.1, a.2*b.2) ∧
    Set.Icc (a.1*b.1) (a.2*b.2) ⊆ Set.Icc (0:ℝ) 1 ∧
    Set.Icc (a.1*b.1) (a.2*b.2) =
      Set.image2 (· * ·) (Set.Icc a.1 a.2) (Set.Icc b.1 b.2) := by
  have h : product a b = (a.1*b.1, a.2*b.2) := by
    have l := mul_le_mul_of_nonneg_left hb' ha
    have r := mul_le_mul_of_nonneg_left hb' (ha.trans ha')
    have t := mul_le_mul_of_nonneg_right ha' hb
    have u := mul_le_mul_of_nonneg_right ha' (hb.trans hb')
    simp only [product, min_eq_left l, min_eq_left r, min_eq_left t,
      max_eq_right l, max_eq_right r, max_eq_right u]
  refine ⟨h, Set.Icc_subset_Icc (mul_nonneg ha hb)
    ((mul_le_of_le_one_left (hb.trans hb') ha'').trans hb''), ?_⟩
  simpa only [h] using (real_interval_ranges a b ha' hb').2.2.2

end Elastic.RealRanges

namespace Archive.ODE

/-- A prescribed initial value and a constant coefficient determine the entire curve. -/
theorem solution_iff (k y₀ : ℝ) (y : ℝ → ℝ) :
    (y 0 = y₀ ∧ ∀ t, HasDerivAt y (k * y t) t) ↔
    ∀ t, y t = y₀ * Real.exp (k*t) := by
  constructor
  · rintro ⟨h₀, h⟩ t
    let g := fun s : ℝ => y s * Real.exp (-(k*s))
    have hg (s : ℝ) : HasDerivAt g 0 s := by
      have e := (h s).mul ((hasDerivAt_id' s).const_mul k).neg.exp
      convert e using 1
      ring
    have hc : g t = g 0 := by
      apply is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun s => (hg s).differentiableAt)
      intro s
      rw [(hg s).hasFDerivAt.fderiv]
      ext
      simp
    simp only [g, Real.exp_neg, mul_zero, Real.exp_zero, inv_one, mul_one, h₀] at hc
    exact (div_eq_iff (Real.exp_pos _).ne').mp (by simpa [div_eq_mul_inv] using hc)
  · intro h
    have he : y = fun t => y₀ * Real.exp (k*t) := funext h
    rw [he]
    refine ⟨by simp, ?_⟩
    intro t
    convert (((hasDerivAt_id' t).const_mul k).exp.const_mul y₀) using 1
    ring

/-- Taking the smaller and larger endpoint values handles all sign choices. -/
theorem endpoint_bounds (lo hi k y₀ t : ℝ) (hlo : lo ≤ k) (hhi : k ≤ hi)
    (y : ℝ → ℝ) (h₀ : y 0 = y₀) (h : ∀ s, HasDerivAt y (k * y s) s) :
    min (y₀ * Real.exp (lo*t)) (y₀ * Real.exp (hi*t)) ≤ y t ∧
    y t ≤ max (y₀ * Real.exp (lo*t)) (y₀ * Real.exp (hi*t)) := by
  rw [(solution_iff k y₀ y).mp ⟨h₀,h⟩ t]
  have step (a b c : ℝ) (ha : a ≤ b) (hb : b ≤ c) :
      min (y₀*a) (y₀*c) ≤ y₀*b ∧ y₀*b ≤ max (y₀*a) (y₀*c) := by
    rcases le_total 0 y₀ with hp | hn
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left ha hp),
        le_trans (mul_le_mul_of_nonneg_left hb hp) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hb hn),
        le_trans (mul_le_mul_of_nonpos_left ha hn) (le_max_left _ _)⟩
  rcases le_total 0 t with hp | hn
  · exact step _ _ _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlo hp))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hhi hp))
  · rw [min_comm, max_comm]
    exact step _ _ _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hhi hn))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hlo hn))

/-- Every intermediate value is attained by a genuine constant-coefficient solution. -/
theorem attainable_iff (lo hi y₀ t z : ℝ) (hab : lo ≤ hi) :
    (∃ k ∈ Set.Icc lo hi, ∃ y : ℝ → ℝ,
      y 0 = y₀ ∧ (∀ s, HasDerivAt y (k * y s) s) ∧ y t = z) ↔
    min (y₀ * Real.exp (lo*t)) (y₀ * Real.exp (hi*t)) ≤ z ∧
    z ≤ max (y₀ * Real.exp (lo*t)) (y₀ * Real.exp (hi*t)) := by
  constructor
  · rintro ⟨k, hk, y, h₀, h, rfl⟩
    exact endpoint_bounds lo hi k y₀ t hk.1 hk.2 y h₀ h
  · intro hz
    let f := fun k : ℝ => y₀ * Real.exp (k*t)
    have hf : Continuous f := continuous_const.mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))
    have he : z ∈ Set.uIcc (f lo) (f hi) := hz
    obtain ⟨k, hk, h⟩ := intermediate_value_uIcc hf.continuousOn he
    rw [Set.uIcc_of_le hab] at hk
    let y := fun s : ℝ => y₀ * Real.exp (k*s)
    have hy := (solution_iff k y₀ y).mpr (fun _ => rfl)
    exact ⟨k, hk, y, hy.1, hy.2, h⟩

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
theorem nonzero_first_order :
    ¬ ((fun T : ℝ => -T) =O[𝓝[>] (0 : ℝ)] (fun T => T^2)) := by
  intro h
  obtain ⟨c,hc,hb⟩ := h.exists_pos
  have small : ∀ᶠ T in 𝓝[>] (0:ℝ), T < 1/c :=
    (eventually_lt_nhds (one_div_pos.mpr hc)).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ T in 𝓝[>] (0:ℝ), 0 < T := self_mem_nhdsWithin
  obtain ⟨T,ht,htc,he⟩ := (pos.and (small.and hb.bound)).exists
  simp only [Real.norm_eq_abs, abs_neg,abs_of_pos ht,abs_of_nonneg (sq_nonneg T)] at he
  have htc' := (lt_div_iff₀ hc).mp htc
  nlinarith [mul_lt_mul_of_pos_right htc' ht]

/-- At every t we use N(x,t) = exp(t) and J(x,t) = -x exp(t).
The occupancy is positive and continuous balance holds everywhere. -/
theorem balanced (t x : ℝ) :
    0 < Real.exp t ∧
    HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp t) t ∧
    HasDerivAt (fun z : ℝ => -z * Real.exp t) (-Real.exp t) x ∧
    Real.exp t + (-Real.exp t) = 0 := by
  refine ⟨Real.exp_pos t,Real.hasDerivAt_exp t,?_,add_neg_cancel _⟩
  simpa using ((hasDerivAt_id' x).neg.mul_const (Real.exp t))

/-- Counterexample to sufficiency of the given definition and balance.
Here F=E−TS with E=S=0. At time zero the divergence is −1. -/
theorem definition_and_conservation_insufficient :
    (∀ t x : ℝ, 0 < Real.exp t ∧
      HasDerivAt Real.exp (Real.exp t) t ∧
      HasDerivAt (fun z : ℝ => -z * Real.exp t) (-Real.exp t) x ∧
      Real.exp t + (-Real.exp t) = 0) ∧
    (∀ T t : ℝ, HasDerivAt (fun _n : ℝ => 0 - T * 0) (0:ℝ) (Real.exp t)) ∧
    (∀ _T : ℝ, HasDerivAt (fun _s : ℝ => (0:ℝ)) 0 0) ∧
    ¬ ResidualBound (fun _ => 0) (fun _ => -Real.exp 0) := by
  refine ⟨balanced,fun T t => hasDerivAt_const _ _,fun _ => hasDerivAt_const _ _,?_⟩
  simpa [ResidualBound] using nonzero_first_order

/-- A contrasting profile with exactly the same N and J. Here E=0,
S(n)=n−n²/2. The derivative of F=E−T S is μ(T,n)=T(n−1).
At any time the residual vanishes identically. This is an example,
not a choice of free energy attributed to the historical source. -/
theorem compatible_profile (t : ℝ) :
    (∀ T n : ℝ, HasDerivAt (fun u : ℝ => 0 - T * (u-u^2/2)) (T*(n-1)) n) ∧
    (∀ T : ℝ, HasDerivAt (fun s => T*(Real.exp s - 1)) (T*Real.exp t) t) ∧
    ResidualBound (fun T => T*Real.exp t) (fun _ => -Real.exp t) := by
  constructor
  · intro T n
    have hp := (hasDerivAt_id' n).pow 2
    have h := (hasDerivAt_const n (0:ℝ)).sub
      (((hasDerivAt_id' n).sub (hp.div_const 2)).const_mul T)
    convert h using 1
    · ring
  constructor
  · intro T
    exact ((Real.hasDerivAt_exp t).sub_const 1).const_mul T
  · unfold ResidualBound
    simpa only [mul_neg, add_neg_cancel] using
      (isBigO_zero (F := ℝ) (fun T : ℝ => T^2) (𝓝[>] (0:ℝ)))

end Archive.Continuum

end
end

/-! ## Statements -/

@[expose] public section
noncomputable section
namespace Source23
open Set

/- The 95a8ddd6 product uses only two corners. -/
def plus (x y : ℝ × ℝ) := (x.1+y.1,x.2+y.2)
def paired (x y : ℝ × ℝ) := (x.1*y.1,x.2*y.2)

theorem early_rules (a b c : ℝ × ℝ) :
    plus a (plus b c) = plus (plus a b) c ∧ plus a b = plus b a ∧
    paired a (plus b c) = plus (paired a b) (paired a c) := by
  simp only [plus, paired, Prod.mk.injEq]
  exact ⟨⟨(add_assoc _ _ _).symm,(add_assoc _ _ _).symm⟩,
    ⟨add_comm _ _,add_comm _ _⟩,⟨mul_add _ _ _,mul_add _ _ _⟩⟩

theorem early_example : plus (2,3) (1,2) = (3,5) ∧ paired (2,3) (1,2) = (2,6) := by
  norm_num [plus,paired]

theorem paired_is_not_closed :
    ¬ ∀ a b : ℝ × ℝ, a.1 ≤ a.2 → b.1 ≤ b.2 → (paired a b).1 ≤ (paired a b).2 := by
  intro h
  have := h (-2,-1) (-2,-1) (by norm_num) (by norm_num)
  norm_num [paired] at this

theorem ordinary_power_sets (α : Type*) [Fintype α] :
    Fintype.card (Set α) = 2 ^ Fintype.card α := Fintype.card_set

theorem singleton (x : ℝ) : Icc x x = {x} := by simp

theorem midpoint (a b : ℝ) (h : a ≤ b) :
    (a+b)/2 ∈ Icc a b ∧ (a+b)/2 - a = b - (a+b)/2 := by
  exact ⟨⟨by linarith,by linarith⟩,by ring⟩

theorem difference (a b c d z : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    z ∈ Icc (a-d) (b-c) ↔ ∃ x ∈ Icc a b, ∃ y ∈ Icc c d, x-y=z := by
  constructor
  · rintro ⟨lo,hi⟩
    rcases le_total (z+c) a with h|h
    · exact ⟨a,left_mem_Icc.mpr hab,a-z,⟨by linarith,by linarith⟩,by ring⟩
    · exact ⟨z+c,⟨h,by linarith⟩,c,left_mem_Icc.mpr hcd,by ring⟩
  · rintro ⟨x,⟨h1,h2⟩,y,⟨h3,h4⟩,rfl⟩
    exact ⟨by linarith,by linarith⟩

theorem overlap (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    Icc a b ∩ Icc c d = Icc (max a c) (min b d) ∧
    (Icc a b ∩ Icc c d = ∅ ↔ b < c ∨ d < a) := by
  refine ⟨Icc_inter_Icc, ?_⟩
  rw [Icc_inter_Icc, Icc_eq_empty_iff]
  simp only [sup_le_iff, le_inf_iff,hab,hcd,true_and,and_true]
  simp only [not_and_or,not_le]

theorem exponential (a b : ℝ) (h : a ≤ b) :
    Real.exp '' Icc a b = Icc (Real.exp a) (Real.exp b) :=
  Real.continuous_exp.continuousOn.image_Icc_of_monotoneOn h (Real.exp_monotone.monotoneOn _)

theorem interval_identities (a b : ℝ) (h : a ≤ b) :
    plus (a,b) (0,0) = (a,b) ∧
    (min (min (a*1) (a*1)) (min (b*1) (b*1)),
     max (max (a*1) (a*1)) (max (b*1) (b*1))) = (a,b) := by
  simp [plus,min_eq_left h,max_eq_right h]

theorem no_additive_inverse :
    ¬ ∀ a b : ℝ, a ≤ b → ∃ c d : ℝ, c ≤ d ∧ plus (a,b) (c,d) = (0,0) := by
  intro h
  obtain ⟨c,d,hcd,he⟩ := h 0 1 zero_le_one
  simp only [plus,Prod.mk.injEq] at he
  linarith [he.1,he.2]

theorem no_multiplicative_inverse :
    ¬ ∀ a b : ℝ, a ≤ b → ∃ c d : ℝ, c ≤ d ∧
      min (min (a*c) (a*d)) (min (b*c) (b*d)) = 1 ∧
      max (max (a*c) (a*d)) (max (b*c) (b*d)) = 1 := by
  intro h
  obtain ⟨c,d,hcd,hl,hu⟩ := h 1 2 (by norm_num)
  have h1 : (1:ℝ) ≤ 1*c := hl.ge.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : (2:ℝ)*c ≤ 1 := hu ▸ (le_max_left _ _).trans (le_max_right _ _)
  linarith

/-- The 9fd823c8 EN is a real-valued map. -/
theorem real_outputs (EN : ℝ → ℝ) (a b : ℝ) :
    (∃ z : ℝ, z = EN a) ∧ EN a + EN b = EN b + EN a := ⟨⟨_,rfl⟩, add_comm _ _⟩

theorem swap_failure :
    ∃ EN : ℝ → ℝ, Function.Bijective EN ∧ ¬ StrictMono EN ∧ ¬ Continuous EN := by
  let f := Equiv.swap (0:ℝ) 1
  have h₀ : f 0 = 1 := Equiv.swap_apply_left _ _
  have h₁ : f 1 = 0 := Equiv.swap_apply_right _ _
  have hn : f (-1) = -1 := Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  refine ⟨f,f.bijective,fun h => ?_,fun hc => ?_⟩
  · have := h (show (0:ℝ) < 1 from zero_lt_one)
    rw [h₀,h₁] at this
    linarith
  · obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show (-1:ℝ) ≤ 0 by norm_num)
      hc.continuousOn (show (0:ℝ) ∈ Icc (f (-1)) (f 0) by rw [hn,h₀]; norm_num)
    have hx1 := f.injective (he.trans h₁.symm)
    linarith [hx.2]

theorem determinant_failure :
    ∃ (EN : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ),
      Function.Bijective EN ∧ (A.map EN).det ≠ EN A.det := by
  refine ⟨fun x => x+1,0,⟨fun x y h => by dsimp at h; linarith,
    fun y => ⟨y-1,by ring⟩⟩,?_⟩
  norm_num [Matrix.det_fin_two]

theorem cramer_failure :
    ∃ (EN : ℝ → ℝ) (a b : ℝ), Function.Bijective EN ∧ a ≠ 0 ∧ EN a ≠ 0 ∧
      a*(EN b / EN a) ≠ b := by
  exact ⟨fun x => x+1,1,2,⟨fun x y h => by dsimp at h; linarith,
    fun y => ⟨y-1,by ring⟩⟩,by norm_num⟩

theorem open_operations {X : Type*} [TopologicalSpace X] {I J : Type*} [Finite I]
    {u : I → Set X} {v : J → Set X} (hu : ∀ i, IsOpen (u i)) (hv : ∀ j, IsOpen (v j)) :
    IsOpen (⋂ i, u i) ∧ IsOpen (⋃ j, v j) ∧ IsOpen (∅ : Set X) ∧ IsOpen (univ : Set X) :=
  ⟨isOpen_iInter_of_finite hu,isOpen_iUnion hv,isOpen_empty,isOpen_univ⟩

theorem sum_bound (a b x y d e : ℝ) (hd : 0 < d) (he : 0 < e)
    (hx : x ∈ Icc (a-d) (a+d)) (hy : y ∈ Icc (b-e) (b+e)) :
    0 < d+e ∧ x+y ∈ Icc (a+b-(d+e)) (a+b+(d+e)) :=
  ⟨by linarith,by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩

theorem signed_bound_failure :
    ¬ ∀ c a x d : ℝ, 0 < d → x ∈ Icc (a-d) (a+d) →
      c*x ∈ Icc (c*a-c*d) (c*a+c*d) := by
  intro h
  have hh := h (-1) 0 1 1 one_pos (by norm_num)
  norm_num at hh

theorem probability (p q d e : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e) (h : p+q ≤ 1) :
    p-d+q-e ≤ 1 := by linarith

theorem fundamental (a b : ℝ) (f F : ℝ → ℝ) (hc : ContinuousOn f (uIcc a b))
    (hd : ∀ x ∈ uIcc a b, HasDerivAt F (f x) x) :
    (∫ x in a..b, f x) = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable

theorem derivative_failure :
    ∃ f g : ℝ → ℝ, (∀ x, g x = f x + 1) ∧ ¬ Differentiable ℝ g := by
  obtain ⟨f,_,_,hn⟩ := swap_failure
  refine ⟨f, fun x => f x + 1, fun x => rfl, fun h => hn ?_⟩
  have hh : Continuous (fun x => f x + 1 - 1) := h.continuous.sub (continuous_const (y := (1:ℝ)))
  simpa using hh

theorem superposition_failure :
    ∃ f g : ℝ → ℝ, (∀ x, HasDerivAt f (1:ℝ) x) ∧ (∀ x, HasDerivAt g (1:ℝ) x) ∧
      ¬ ∃ r ∈ Icc (-1:ℝ) 1, HasDerivAt (fun x => f x + g x) r 0 := by
  refine ⟨id,id,hasDerivAt_id,hasDerivAt_id,?_⟩
  rintro ⟨r,hr,h⟩
  have := h.unique ((hasDerivAt_id (0:ℝ)).add (hasDerivAt_id (0:ℝ)))
  linarith [hr.2]

theorem rank_varies :
    ∃ A B : Matrix (Fin 1) (Fin 1) ℝ,
      (∀ i j, A i j ∈ Icc (-1:ℝ) 1 ∧ B i j ∈ Icc (-1:ℝ) 1) ∧ A.rank ≠ B.rank := by
  exact ⟨0,1,fun i j => by norm_num [Matrix.one_apply,Subsingleton.elim i j],by simp⟩

theorem transpose_product {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    (A*B).transpose = B.transpose * A.transpose := Matrix.transpose_mul A B

theorem determinant_product {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) :
    (A*B).det = A.det * B.det := Matrix.det_mul A B

theorem determinant_guard {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ)
    (δ : ℝ) (h : |B.det - A.det| ≤ δ) (hδ : δ < |A.det|) : IsUnit B := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro he
  rw [he, zero_sub, abs_neg] at h
  linarith

theorem singular_perturbation :
    ∃ A B : Matrix (Fin 1) (Fin 1) ℝ, IsUnit A ∧
      (∀ i j, B i j ∈ Icc (A i j - 1) (A i j + 1)) ∧ ¬ IsUnit B := by
  refine ⟨1,0,isUnit_one,fun i j => ?_,?_⟩
  · norm_num [Matrix.one_apply,Subsingleton.elim i j]
  · simp

theorem orthogonality_failure :
    ∃ a b d : ℝ, a*a=1 ∧ 0 < d ∧ |b-a| ≤ d ∧ ¬ |b*b-1| ≤ d := by
  exact ⟨1,11/10,1/10,by norm_num⟩


theorem set_example :
    ( {5,15} : Finset ℕ ).card = 2 ∧ ¬ Odd ( {5,15} : Finset ℕ ).card ∧
    ((5+15)/2 : ℝ) = 10 ∧ insert 10 (Icc (1:ℕ) 10) = Icc (1:ℕ) 10 := by
  refine ⟨by decide,?_, by norm_num, insert_eq_of_mem (by norm_num)⟩
  rw [show ({5,15} : Finset ℕ).card = 2 by decide]
  rintro ⟨k,hk⟩
  omega

theorem elastic_and (p q : Bool) :
    (if p && q then p || q else p && q) = (p && q) := by cases p <;> cases q <;> decide

theorem parity_does_not_determine_thirteen :
    4*3 = (12:ℤ) ∧ Odd (13:ℤ) ∧ Odd (11:ℤ) ∧ (11:ℤ) ≠ 13 := by
  exact ⟨by norm_num,⟨6,by norm_num⟩,⟨5,by norm_num⟩,by norm_num⟩

def parityIdentity (a : ℤ) : ℤ := if Even a then a+1 else a-1

theorem group_claim :
    (∀ a b c : ℤ, (a+b)+c = a+(b+c)) ∧
    (∀ a : ℤ, ∃ b : ℤ, a+b = parityIdentity a) ∧
    ¬ (∀ a : ℤ, a + parityIdentity a = a) := by
  refine ⟨add_assoc,fun a => ⟨parityIdentity a - a, by ring⟩,fun h => ?_⟩
  have := h 0
  norm_num [parityIdentity] at this

theorem rational_distance :
    |(1/2:ℝ) - 3/2| = 1 ∧ (1/2:ℝ)*|(1/2:ℝ) - 3/2| = 1/2 := by norm_num

theorem derivative_commutation_failure :
    ∃ EN f : ℝ → ℝ, Function.Bijective EN ∧ Differentiable ℝ EN ∧ Differentiable ℝ f ∧
      deriv (EN ∘ f) 0 ≠ EN (deriv f 0) := by
  refine ⟨fun x => x+1, id, ⟨fun x y h => by dsimp at h; linarith,
    fun y => ⟨y-1,by ring⟩⟩,differentiable_id.add_const _, differentiable_id, ?_⟩
  have he : HasDerivAt ((fun x : ℝ => x+1) ∘ id) (1:ℝ) 0 := (hasDerivAt_id 0).add_const _
  rw [he.deriv, (hasDerivAt_id (0:ℝ)).deriv]
  norm_num

theorem primitive_commutation_failure :
    ∃ EN F f : ℝ → ℝ, (∀ x, HasDerivAt F (f x) x) ∧
      ¬ HasDerivAt (EN ∘ F) (EN (f 0)) 0 := by
  refine ⟨fun x => x+1,id,fun _ => 1,hasDerivAt_id,fun h => ?_⟩
  have he : HasDerivAt ((fun x : ℝ => x+1) ∘ id) (1:ℝ) 0 := (hasDerivAt_id 0).add_const _
  have h' := h.unique he
  norm_num at h'

theorem disjoint_probability_ranges :
    Disjoint (Icc (0:ℝ) (1/3)) (Icc (1/2:ℝ) 1) ∧
    ∃ A B : Finset (Fin 4), A.card = 1 ∧ B.card = 3 ∧
      (A ∩ B).card = 1 ∧ (A ∪ B).card ≠ A.card := by
  refine ⟨Set.disjoint_left.mpr (fun x hx hy => by linarith [hx.2,hy.1]),?_⟩
  exact ⟨{0},{0,1,2},by decide⟩

theorem transpose_step_failure :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, (A * B).transpose ≠ A * B.transpose := by
  refine ⟨!![0,1;0,0],1,fun h => ?_⟩
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num at he

theorem invalid_probability_band :
    ¬ ∀ p d : ℝ, p ∈ Icc (0:ℝ) 1 → 0 < d → Icc (p-d) (p+d) ⊆ Icc (0:ℝ) 1 := by
  intro h
  have hh := h 0 1 (by norm_num) one_pos (show (-1:ℝ) ∈ Icc (0-1:ℝ) (0+1) by norm_num)
  norm_num at hh


/-- The asserted QR uniqueness fails in dimension one. Both factorizations
are exact and satisfy the orthonormal-column test. -/
theorem qr_failure :
    ∃ a q r q' r' : ℝ, a ≠ 0 ∧ q*q=1 ∧ q'*q'=1 ∧ q*r=a ∧ q'*r'=a ∧ q ≠ q' :=
  ⟨1,1,1,-1,-1,by norm_num⟩

/-- Every one-by-one matrix is upper triangular. -/
theorem lu_existence_failure : ∃ a l u : ℝ, l = 1 ∧ l*u=a ∧ a=0 :=
  ⟨0,1,0,by norm_num⟩

theorem lu_unique_failure :
    ∃ a l u v d : ℝ, a ≠ 0 ∧ l = 1 ∧ 0 < d ∧ |a-l*u| ≤ d ∧ |a-l*v| ≤ d ∧ u ≠ v :=
  ⟨1,1,1,11/10,1/10,by norm_num⟩

theorem lp_failure :
    (∃ x : ℝ, -x ≤ 0) ∧ ¬ ∃ y : ℝ, -y ≤ 0 ∧ ∀ x : ℝ, -x ≤ 0 → x ≤ y := by
  refine ⟨⟨0,by simp⟩,?_⟩
  rintro ⟨y,hy,h⟩
  linarith [h (y+1) (by linarith)]

theorem minimax_direction_failure :
    min (max (1:ℝ) (-1)) (max (-1) 1) > max (min (1:ℝ) (-1)) (min (-1) 1) := by norm_num

theorem pure_nash_failure :
    let pay := fun i j : Bool => if i=j then (1:ℝ) else -1
    ¬ ∃ i j : Bool, (∀ i', pay i j ≤ pay i' j) ∧ (∀ j', pay i j' ≤ pay i j) := by
  dsimp only
  rintro ⟨i,j,hi,hj⟩
  have hx := hi (!j)
  have hy := hj i
  cases i <;> cases j <;> first | norm_num at hx; done | norm_num at hy

theorem scalar_closure_failure :
    ∃ S : Set (ℝ × ℝ), (∀ r : ℝ, ∀ x ∈ S, r • x ∈ S) ∧
      ∃ x ∈ S, ∃ y ∈ S, x+y ∉ S := by
  refine ⟨{p | p.1 = 0 ∨ p.2 = 0},?_,(1,0),by simp,(0,1),by simp,by simp⟩
  rintro r x (h|h)
  · exact Or.inl (by simp [h])
  · exact Or.inr (by simp [h])

theorem product_rank {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    (A*B).rank ≤ min A.rank B.rank :=
  le_min (Matrix.rank_mul_le_left A B) (Matrix.rank_mul_le_right A B)

theorem superposition_nonunique :
    ∃ f g : ℝ → ℝ, f 0 = g 0 ∧ f ≠ g ∧ (∀ x, HasDerivAt f (1:ℝ) x) ∧
      (∀ x, HasDerivAt g (0:ℝ) x) := by
  refine ⟨id,fun _ => 0,rfl,fun h => ?_,hasDerivAt_id,fun x => hasDerivAt_const x 0⟩
  have := congrFun h 1
  norm_num at this

theorem elastic_lines :
    ∃ c d : ℝ, c ∈ Icc (-1:ℝ) 1 ∧ d ∈ Icc (-1:ℝ) 1 ∧
      (∃ p : ℝ × ℝ, p.1 = 0 ∧ p.1 = c) ∧ ¬ (∃ p : ℝ × ℝ, p.1 = 0 ∧ p.1 = d) := by
  refine ⟨0,1,by norm_num,by norm_num,⟨(0,0),rfl,rfl⟩,?_⟩
  rintro ⟨p,h,k⟩
  linarith

theorem triangle_area_bounds (x y z : ℝ × ℝ) (a b c d e f : ℝ) (r s t u v w : ℝ)
    (hx : |x.1-a| ≤ r ∧ |x.2-b| ≤ s) (hy : |y.1-c| ≤ t ∧ |y.2-d| ≤ u)
    (hz : |z.1-e| ≤ v ∧ |z.2-f| ≤ w) :
    |(y.1-x.1)*(z.2-x.2) - (z.1-x.1)*(y.2-x.2)| / 2 ≤
      ((|c-a|+t+r)*(|f-b|+w+s)+(|e-a|+v+r)*(|d-b|+u+s))/2 := by
  have edge (p q m n k l : ℝ) (h1 : |p-m| ≤ k) (h2 : |q-n| ≤ l) :
      |p-q| ≤ |m-n|+k+l := by
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,neg_le_abs (m-n),le_abs_self (m-n)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul (edge _ _ _ _ _ _ hy.1 hx.1) (edge _ _ _ _ _ _ hz.2 hx.2)
    (abs_nonneg _) ((abs_nonneg _).trans (edge _ _ _ _ _ _ hy.1 hx.1)))
    (mul_le_mul (edge _ _ _ _ _ _ hz.1 hx.1) (edge _ _ _ _ _ _ hy.2 hx.2)
    (abs_nonneg _) ((abs_nonneg _).trans (edge _ _ _ _ _ _ hz.1 hx.1)))

end Source23
end
end

/-! ## Calculus -/

@[expose] public section
noncomputable section
namespace Source23
open Filter Set Topology

/- 544b6685. Exactly the rational points cannot be the continuity set. -/
theorem rational_continuity_impossible :
    ¬ ∃ f : ℝ → ℝ, ∀ x, ContinuousAt f x ↔ ∃ q : ℚ, (q : ℝ) = x := by
  rintro ⟨f, hf⟩
  have ge : {x | ContinuousAt f x} = range (fun q : ℚ => (q : ℝ)) := Set.ext hf
  have dense : Dense {x | ContinuousAt f x} := ge.symm ▸ Rat.denseRange_cast
  have ev : ∀ᶠ x in residual ℝ, ContinuousAt f x :=
    residual_of_dense_Gδ (IsGδ.setOfPred_continuousAt f) dense
  have off : ∀ᶠ x in residual ℝ, ∀ q : ℚ, x ≠ (q:ℝ) :=
    eventually_countable_forall.mpr fun q =>
      residual_of_dense_open isOpen_compl_singleton (dense_compl_singleton (q:ℝ))
  obtain ⟨x, hx, hi⟩ := (dense_of_mem_residual (s := {x | ContinuousAt f x ∧ ∀ q : ℚ, x ≠ (q:ℝ)}) (ev.and off)).nonempty
  obtain ⟨q, hq⟩ := (hf x).mp hx
  exact hi q hq.symm

/- a17d6c35. Does changing h to 2h change the limit? -/
private theorem step_nonzero {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun h : ℝ => c*h) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := c)).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := {0}ᶜ)))
  · exact eventually_mem_nhdsWithin.mono fun _ hh => mul_ne_zero hc hh

theorem doubled_step (f : ℝ → ℝ) (x d : ℝ) :
    Tendsto (fun h => (f (x+2*h)-f x)/(2*h)) (𝓝[≠] (0:ℝ)) (𝓝 d) ↔
    Tendsto (fun h => (f (x+h)-f x)/h) (𝓝[≠] (0:ℝ)) (𝓝 d) := by
  constructor
  · intro t
    simpa [Function.comp_def, ← mul_assoc] using
      t.comp (step_nonzero (show (2:ℝ)⁻¹ ≠ 0 by norm_num))
  · intro t
    exact t.comp (step_nonzero (show (2:ℝ) ≠ 0 by norm_num))

theorem threshold_one : (10:ℕ) % 3 = 1 ∧ ¬ (10:ℕ) % 3 < 1 := by decide

/- 2df4550b. The exact eigenvalues counted with their multiplicities. -/
theorem trace_and_determinant {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [IsAlgClosed K] (A : Matrix n n K) :
    A.charpoly.roots.sum = A.trace ∧ A.charpoly.roots.prod = A.det :=
  ⟨A.trace_eq_sum_roots_charpoly.symm, A.det_eq_prod_roots_charpoly.symm⟩

theorem center_band (x r : ℝ) : x ∈ Icc (x-r) (x+r) ↔ 0 ≤ r := by simp

theorem union_expands {α : Type*} (A : Set α) (Ξ : Set α → Set α) : A ⊆ A ∪ Ξ A :=
  subset_union_left

/- 11efd086. Test the stated criterion separately from its label. -/
theorem unique_image (E : Type*) (EN : ℝ → E) : ∀ x, ∃! y, y = EN x :=
  fun x => ⟨EN x, rfl, fun _ hy => hy⟩

theorem unique_image_insufficient :
    ∃ EN : ℝ → ℝ, (∀ x, ∃! y, y = EN x) ∧ ¬ Function.Bijective EN := by
  refine ⟨fun _ => 0, unique_image _ _, fun h => ?_⟩
  exact zero_ne_one (h.1 (a₁ := 0) (a₂ := 1) rfl)

/- 65b10988. Test the displayed product of monic factors at degree one. -/
theorem factorization_counterexample :
    ¬ ∃ r : ℝ, ∀ x : ℝ, 2*x = x-r := by
  rintro ⟨r,h⟩
  have h0 := h 0
  have h1 := h 1
  norm_num at h0
  norm_num [h0] at h1

/- fb14839e. The ordinary expansion has exactly zero discrepancy. -/
theorem binomial_discrepancy (x y : ℝ) (n : ℕ) :
    (x+y)^n - ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * x^k * y^(n-k) = 0 := by
  rw [add_pow, sub_eq_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm _ (n.choose i : ℝ), mul_assoc]

/- 0f5ae09c. The November 28 typed postulate and the proof steps. -/
theorem typed_closure (E : Type*) (op : E × E → E) (x y : E) :
    op (x,y) ∈ (Set.univ : Set E) := Set.mem_univ _

theorem continuity_does_not_supply_preimages :
    ∃ EN : ℝ → ℝ, Continuous EN ∧ ¬ Function.Surjective EN := by
  refine ⟨fun _ => 0, continuous_const, fun h => ?_⟩
  obtain ⟨_, he⟩ := h 1
  exact zero_ne_one he

theorem typed_associativity_failure :
    ∃ (EN : ℝ → ℝ) (op : ℝ × ℝ → ℝ), Continuous EN ∧ Function.Surjective EN ∧
      (∀ x y, op (x,y) = op (y,x)) ∧ (∀ x, op (x,0) = x ∧ op (0,x) = x) ∧
      op (op (1,1),2) ≠ op (1,op (1,2)) := by
  refine ⟨id, fun p => p.1+p.2 + p.1*p.2*(p.1+p.2), continuous_id, Function.surjective_id, ?_, ?_, ?_⟩
  · intro x y
    simp only
    rw [add_comm x y, mul_comm x y]
  · intro x
    simp
  · norm_num

/- c34485ba. For every proposed size there is an undirected loop-free
   graph lacking even a two-vertex clique. -/
theorem edgeless_graph (n : ℕ) :
    ∃ edge : Fin n → Fin n → Prop,
      (∀ x, ¬ edge x x) ∧ (∀ x y, edge x y ↔ edge y x) ∧
      ¬ ∃ x y, x ≠ y ∧ edge x y :=
  ⟨fun _ _ => False, fun _ h => h, fun _ _ => Iff.rfl, fun ⟨_,_,_,h⟩ => h⟩

/- ea19bcac. Test the two membership implications literally. -/
theorem conflicting_membership :
    ¬ ∃ S : Set ℝ, (∀ q : ℚ, (q:ℝ) ∈ S) ∧ (∀ z : ℤ, (z:ℝ) ∉ S) := by
  rintro ⟨S, hq, hz⟩
  have q := hq 0
  have z := hz 0
  simp at q z
  exact z q

/- The ordinary plane with a right angle at A and two unit sides. -/
theorem irrational_translation :
    ∃ A B C : ℝ × ℝ, Irrational A.1 ∧ Irrational A.2 ∧
      (B.1-A.1)^2+(B.2-A.2)^2=1 ∧
      (C.1-A.1)^2+(C.2-A.2)^2=1 ∧
      (C.1-B.1)^2+(C.2-B.2)^2=2 := by
  refine ⟨(√2,√2), (√2+1,√2), (√2,√2+1),
    irrational_sqrt_two, irrational_sqrt_two, ?_, ?_, ?_⟩ <;> simp only <;> ring

end Source23
end
end

/-! ## More -/

/-! Additional checks on formulas from October 2023. -/

@[expose] public section
noncomputable section
namespace Source23

/-- No prescribed finite nonnegative error covers all matrices, even in size two. -/
theorem determinant_sum (δ : ℝ) (hd : 0 ≤ δ) :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      δ < |(A+B).det - (A.det + B.det)| := by
  let a := δ+1
  refine ⟨!![a,0;0,a],!![a,0;0,a],?_⟩
  simp [Matrix.det_fin_two]
  apply lt_of_lt_of_le _ (le_abs_self _)
  unfold a
  nlinarith [sq_nonneg δ]

theorem det_and_inverse {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : IsUnit A.det) : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A h

/-- Scalar example for a residual-defined null set. -/
theorem residual_null :
    let E := {x : ℝ | |1*x| ≤ 1}
    (1:ℝ) ∈ E ∧ (1:ℝ) + 1 ∉ E := by norm_num

theorem projection_failure :
    ∃ x p q : ℝ, |x-p| ≤ 1 ∧ |x-q| ≤ 1 ∧ p ≠ q ∧ |x-p| > |x-q| := by
  exact ⟨0,1,0,by norm_num⟩

theorem cholesky_failure :
    ∃ a x y δ : ℝ, 0 < a ∧ 0 < x ∧ 0 < y ∧ 0 < δ ∧
      |a - x*x| ≤ δ ∧ |a - y*y| ≤ δ ∧ x ≠ y := by
  exact ⟨1,1,11/10,1/4,by norm_num⟩

theorem cholesky_necessity_failure :
    ∃ a x δ : ℝ, ¬ 0 < a ∧ 0 < x ∧ 0 < δ ∧ |a-x*x| ≤ δ := by
  exact ⟨0,1,1,by norm_num⟩

theorem equality_spectrum_failure :
    ∃ EN : ℝ → ℝ, Function.Bijective EN ∧
      let A : Matrix (Fin 2) (Fin 2) ℝ := 0
      (A - (0:ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ∧
      ((A.map EN) - (EN 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
  refine ⟨fun x => x+1, ⟨fun x y h => by dsimp at h; linarith,
    fun y => ⟨y-1,by ring⟩⟩,?_⟩
  norm_num [Matrix.det_fin_two, Matrix.one_apply]

/-- Exact factors at every step can yield a stationary QR iterate
with a non-spectral diagonal. The matrix is the real exchange matrix. -/
theorem qr_iteration_failure :
    ∃ A Q R : Matrix (Fin 2) (Fin 2) ℝ,
      A.transpose = A ∧ Q.transpose * Q = 1 ∧ R = 1 ∧ A = Q*R ∧ R*Q = A ∧
      A 0 0 = 0 ∧ A 1 1 = 0 ∧ A.det ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]
  have h : A.transpose = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨A,A,1,h,?_,rfl,(mul_one A).symm,one_mul A,rfl,rfl,?_⟩
  · rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · norm_num [A, Matrix.det_fin_two]

/-- A static power-iteration witness for diagonal (2,1) on the second axis. -/
theorem power_axis :
    let f := fun p : ℝ × ℝ =>
      let n := Real.sqrt ((2*p.1)^2 + p.2^2);
      (2*p.1 / n,p.2 / n)
    ∀ k : ℕ, f^[k] (0,1) = (0,1) ∧
      let z := f^[k] (0,1);
      2*z.1^2 + z.2^2 ≠ 2 := by
  intro f k
  have he : f (0,1) = (0,1) := by norm_num [f]
  have h : f^[k] (0,1) = (0,1) := Function.iterate_fixed he k
  exact ⟨h,by simp [h]⟩

end Source23
end
end

/-! ## November -/

@[expose] public section
noncomputable section
namespace Archive.November

/-- Both drafts require preservation of sequential limits.
Take E = ℝ. The constant zero map satisfies it and misses 1. -/
theorem coverageStep :
    Continuous (fun _ : ℝ => (0:ℝ)) ∧
    ¬ Function.Surjective (fun _ : ℝ => (0:ℝ)) := by
  refine ⟨continuous_const, ?_⟩
  intro h
  obtain ⟨x, hx⟩ := h 1
  exact zero_ne_one hx

/-- EN = id even supplies representatives for every element. An associative
real operation (+) alone does not justify the compatibility substitution. -/
theorem compatibilityStep :
    Continuous (fun x : ℝ => x) ∧ Function.Surjective (fun x : ℝ => x) ∧
    (∀ x y z : ℝ, (x+y)+z=x+(y+z)) ∧
    (∃ x y : ℝ, x-y ≠ x+y) ∧
    (∃ x y z : ℝ, (x-y)-z ≠ x-(y-z)) := by
  exact ⟨continuous_id, Function.surjective_id, add_assoc,
    ⟨0,1,by norm_num⟩, ⟨0,0,1,by norm_num⟩⟩

/-- Verify the last calculation *conditional* on the exact two steps it uses.
These are extra premises of the argument, not retroactive source axioms. -/
theorem lastCalculation {E : Type*} (EN : ℝ → E) (op : E → E → E)
    (realOp : ℝ → ℝ → ℝ) (representatives : Function.Surjective EN)
    (transport : ∀ x y, op (EN x) (EN y) = EN (realOp x y))
    (assoc : ∀ x y z, realOp (realOp x y) z = realOp x (realOp y z)) :
    ∀ a b c, op (op a b) c = op a (op b c) := by
  intro a b c
  obtain ⟨x,rfl⟩ := representatives a
  obtain ⟨y,rfl⟩ := representatives b
  obtain ⟨z,rfl⟩ := representatives c
  simp only [transport,assoc]

/-- 2025-10-05. A real nonzero pole under the printed affine map
can be on Re(s)=1/2 exactly when the real part of the multiplier vanishes. -/
theorem affineLine (z : ℝ) (hz : z ≠ 0) (b : ℂ) :
    (1/2 + b * z : ℂ).re = 1/2 ↔ b.re = 0 := by
  simp [Complex.mul_re, hz]

end Archive.November
end
end

/-! ## Spiral -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace Archive.Spiral

/-- December 15. The archival algebraic displacement identity. -/
theorem radialDifference (a b θ ε : ℝ) :
    (a+b*θ)*(1+ε) - (a+b*θ) = (a+b*θ)*ε := by ring

/-- The first displayed definition of an angular gap contains no amplitude. -/
theorem fixedAngularGap (u v δ : ℝ) :
    deriv (fun _ : ℝ => v-u) δ = 0 := by exact (hasDerivAt_const δ (v-u)).deriv

/-- Exact evaluation as an affine function of amplitude, with the bounds
of integration held fixed as in the displayed partial derivative. -/
theorem radialIntegral (a b k u v δ : ℝ) :
    (∫ x in u..v, (a+b*x)*(1+δ*Real.sin (k*x))) =
    (∫ x in u..v, a+b*x) + δ * (∫ x in u..v, (a+b*x)*Real.sin (k*x)) := by
  have hc : Continuous (fun x : ℝ => a+b*x) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hs : Continuous (fun x : ℝ => δ*((a+b*x)*Real.sin (k*x))) :=
    continuous_const.mul (hc.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have e : (fun x : ℝ => (a+b*x)*(1+δ*Real.sin (k*x))) =
      (fun x : ℝ => a+b*x + δ*((a+b*x)*Real.sin (k*x))) := by
    funext x
    ring
  rw [e, intervalIntegral.integral_add (hc.intervalIntegrable u v) (hs.intervalIntegrable u v),
      intervalIntegral.integral_const_mul]

/-- The differentiation step in message 86adc534. It applies to the
radial integral, independently of whether that integral is an arc length. -/
theorem amplitudeDerivative (a b k u v δ : ℝ) :
    HasDerivAt (fun d : ℝ => ∫ x in u..v, (a+b*x)*(1+d*Real.sin (k*x)))
      (∫ x in u..v, (a+b*x)*Real.sin (k*x)) δ := by
  simp_rw [radialIntegral]
  simpa only [one_mul] using
    (((hasDerivAt_id' δ).mul_const (∫ x in u..v, (a+b*x)*Real.sin (k*x))).const_add
      (∫ x in u..v, a+b*x))

/-- Message 98af4502, triangle inequality for ordered limits. -/
theorem triangleStep (a b k u v : ℝ) (h : u ≤ v) :
    |∫ x in u..v, (a+b*x)*Real.sin (k*x)| ≤ ∫ x in u..v, |a| + |b*x| := by
  refine le_trans (intervalIntegral.abs_integral_le_integral_abs h) ?_
  have c : Continuous (fun x : ℝ => |(a+b*x)*Real.sin (k*x)|) := by fun_prop
  have c' : Continuous (fun x : ℝ => |a| + |b*x|) := by fun_prop
  refine intervalIntegral.integral_mono_on h (c.intervalIntegrable _ _) (c'.intervalIntegrable _ _) ?_
  intro x _
  rw [abs_mul]
  exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) (abs_add_le _ _)

/-- A rising segment with both coefficients positive. -/
theorem positiveResponse :
    0 < ∫ x in (0:ℝ)..Real.pi, (1+1*x)*Real.sin (1*x) := by
  simp only [one_mul]
  refine intervalIntegral.integral_pos Real.pi_pos ?_ ?_ ?_
  · exact ((continuous_const.add continuous_id).mul Real.continuous_sin).continuousOn
  · intro x hx
    exact mul_nonneg (by linarith [hx.1]) (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2)
  · refine ⟨Real.pi/2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    rw [Real.sin_pi_div_two]
    linarith [Real.pi_pos]

/-- The proposed equality after the triangle inequality fails already for
a=1, b=0, k=1 and angular endpoints 0 and 1/2. -/
theorem incorrectAntiderivative :
    (∫ x in (0:ℝ)..(1/2), |(1:ℝ)| + |0*x|) ≠
      (|(1:ℝ)| + |0/(2*1)|)*((1/2)^2 - 0^2) := by
  norm_num [intervalIntegral.integral_const, smul_eq_mul]

/-- At a=1, b=0, k=4π and angles 0 and 1/4 the proposed finite-change
bound 1/16 per unit change is too small, even for arbitrarily small steps. -/
theorem failedIncrementBound (δ step : ℝ) (hs : 0 < step) :
    |(∫ x in (0:ℝ)..(1/4), (1+0*x)*(1+(δ+step)*Real.sin ((4*Real.pi)*x))) -
     (∫ x in (0:ℝ)..(1/4), (1+0*x)*(1+δ*Real.sin ((4*Real.pi)*x)))| >
      (|(1:ℝ)|+|0|/(2*(4*Real.pi)))*((1/4)^2-0^2)*step := by
  have hp := Real.pi_pos
  have ci : Continuous (fun x : ℝ => Real.sin ((4*Real.pi)*x)) := by fun_prop
  have eq : (∫ x in (0:ℝ)..(1/4), Real.sin ((4*Real.pi)*x)) = 2/(4*Real.pi) := by
    let f := fun x : ℝ => -Real.cos ((4*Real.pi)*x)/(4*Real.pi)
    have h : ∀ x ∈ Set.uIcc (0:ℝ) (1/4), HasDerivAt f (Real.sin ((4*Real.pi)*x)) x := by
      intro x _
      convert (((hasDerivAt_id' x).const_mul (4*Real.pi)).cos.neg.div_const (4*Real.pi)) using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (ci.intervalIntegrable _ _)]
    dsimp only [f]
    rw [show (4*Real.pi)*(1/4) = Real.pi by ring, Real.cos_pi, mul_zero, Real.cos_zero]
    ring
  rw [radialIntegral, radialIntegral]
  simp only [zero_mul, add_zero, one_mul, eq, abs_zero, abs_one, zero_div]
  have hq : 1/16 < 2/(4*Real.pi) := by
    apply (lt_div_iff₀ (by linarith : 0 < 4*Real.pi)).mpr
    linarith [Real.pi_le_four]
  apply lt_of_lt_of_le _ (le_abs_self _)
  linarith [mul_lt_mul_of_pos_right hq hs]

/-- The claimed radial integral is not general polar arc length. The
Archimedean case r=1+x has strictly greater integrated polar speed. -/
theorem radialIsNotArc :
    (∫ x in (0:ℝ)..1, 1+x) < ∫ x in (0:ℝ)..1, Real.sqrt ((1+x)^2 + 1^2) := by
  have cf : Continuous (fun x : ℝ => Real.sqrt ((1+x)^2 + 1^2)) := by fun_prop
  have cg : Continuous (fun x : ℝ => 1+x) := by fun_prop
  rw [← sub_pos, ← intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _)]
  have step (x : ℝ) : 0 < Real.sqrt ((1+x)^2 + 1^2) - (1+x) := by
    have he := Real.sq_sqrt (show 0 ≤ (1+x)^2 + 1^2 by positivity)
    nlinarith [Real.sqrt_nonneg ((1+x)^2 + 1^2)]
  exact intervalIntegral.integral_pos zero_lt_one (cf.sub cg).continuousOn
    (fun x _ => (step x).le) ⟨0, ⟨le_rfl, zero_le_one⟩, step 0⟩

/-- In 1c13980d the text calls r_p the standard Archimedean radius.
Use its own base radius, b=1/10, ε=sin(2θ)/10, θ=π/4. -/
theorem inverseFailure :
    Real.pi/4 ≠ 1/(1/10) * ((1+(1/10)*(Real.pi/4)) /
      (1 + Real.sin (2*(Real.pi/4))/10)-1) := by
  rw [show (2:ℝ)*(Real.pi/4) = Real.pi/2 by ring, Real.sin_pi_div_two]
  intro h
  field_simp at h
  linarith [Real.pi_pos]

/-- The claimed top radius 2.5 was multiplied by an exponential. -/
theorem helixEnd :
    (5/2:ℝ) < (5/2) * Real.exp ((1/5)*(20*2*Real.pi)) := by
  have h := Real.one_lt_exp_iff.mpr
    (show 0 < (1/5)*(20*2*Real.pi) by linarith [Real.pi_pos])
  linarith

/-- A nonzero amplitude does not ensure that a reciprocal radius exists. -/
theorem vanishingRadius :
    (1:ℝ) ≠ 0 ∧ (1 + 1*(3*Real.pi/2))*(1 + 1*Real.sin (1*(3*Real.pi/2))) = 0 := by
  rw [one_mul (3*Real.pi/2), show 3*Real.pi/2 = Real.pi/2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two]
  norm_num

/-- The advertised one-mode variance expression cannot identify amplitude
and frequency separately, even if both are positive. -/
theorem varianceCollision :
    ((1/2,1) : ℝ × ℝ) ≠ (1/4,2) ∧
    Real.pi/2 * ((1/2)^2 * 1^2) = Real.pi/2 * ((1/4)^2 * 2^2) := by
  constructor
  · norm_num
  · ring

/-- A fixed positive integer resolution of one, with two turns, labels
the same coordinate twice in the December 18 one-mode formula. -/
theorem repeatedSample :
    ¬ ∃ ψ : ℝ × ℝ → ℕ × ℕ,
      ψ ((1+(1/2)*Real.sin (2*Real.pi))*Real.cos (2*Real.pi),
        (1+(1/2)*Real.sin (2*Real.pi))*Real.sin (2*Real.pi)) = (3,5) ∧
      ψ ((1+(1/2)*Real.sin (4*Real.pi))*Real.cos (4*Real.pi),
        (1+(1/2)*Real.sin (4*Real.pi))*Real.sin (4*Real.pi)) = (5,7) := by
  rintro ⟨ψ,h₁,h₂⟩
  rw [show (4:ℝ)*Real.pi = 2*Real.pi + 2*Real.pi by ring,
    Real.sin_add_two_pi, Real.cos_add_two_pi] at h₂
  exact (by decide : ((3,5) : ℕ × ℕ) ≠ (5,7)) (h₁.symm.trans h₂)

/-- The May 2025 infinite series need not converge. Distinct frequencies
kₙ=4n+1 with k=1, amplitude 1 and angle π/2 produce terms equal to 1. -/
theorem seriesDiverges :
    ¬ Summable (fun n : ℕ => (1:ℝ) * Real.sin ((4*(n+1:ℝ)+1)*1*(Real.pi/2))) := by
  have he : (fun n : ℕ => (1:ℝ) * Real.sin ((4*(n+1:ℝ)+1)*1*(Real.pi/2))) =
      (fun _ : ℕ => (1:ℝ)) := by
    funext n
    rw [show (4*(n+1:ℝ)+1)*1*(Real.pi/2) = Real.pi/2 + ((n+1:ℕ):ℝ)*(2*Real.pi) by
      push_cast; ring, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, one_mul]
  rw [he]
  intro h
  have hz := tendsto_nhds_unique h.tendsto_atTop_zero
    (tendsto_const_nhds (x := (1:ℝ)))
  exact zero_ne_one hz

/-- At x=0 and λ=2 the stated approximation has a negative value. -/
theorem invalidLambdaValue :
    (1:ℝ) - 2*Real.exp (-2*0) < 0 := by norm_num

/-- A strictly positive normal density assigns positive mass below zero.
The witness uses a unit scale and mean one. -/
theorem negativeLengthMass :
    0 < ∫ x in (-1:ℝ)..0,
      1/(1*Real.sqrt (2*Real.pi)) * Real.exp (-((x-1)^2)/(2*1^2)) := by
  have hp := Real.pi_pos
  apply intervalIntegral.integral_pos (by norm_num)
  · apply Continuous.continuousOn
    fun_prop
  · intro x _
    positivity
  · exact ⟨0, ⟨by norm_num,le_rfl⟩, by positivity⟩

/-- The 1000 endpoint-inclusive angles over two turns are 2i/999 turns.
No two integral sample indices differ by precisely one full turn. -/
theorem sampledTurnImpossible (i j : ℤ) :
    2*(i:ℝ)/999 - 2*(j:ℝ)/999 ≠ 1 := by
  intro h
  have e : (2:ℝ)*i - 2*j = 999 := by linarith
  have e' : 2*i - 2*j = (999:ℤ) := by exact_mod_cast e
  omega

end Archive.Spiral
end
end

/-! ## Image -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace Archive.Spiral

/-- A continuous assignment to integer pairs over a whole traced path is
constant. The target has the ordinary subspace topology of integer labels. -/
theorem continuousLabels (k : ℕ) (r : ℝ → ℝ × ℝ)
    (ψ : ℝ × ℝ → ℕ × ℕ)
    (hr : ContinuousOn r (Set.Icc 0 (2*Real.pi*k)))
    (hψ : ContinuousOn ψ (r '' Set.Icc 0 (2*Real.pi*k))) :
    (ψ '' (r '' Set.Icc 0 (2*Real.pi*k))).Subsingleton := by
  exact ((isPreconnected_Icc.image r hr).image ψ hψ).subsingleton

/-- Recovery of the full December 18 parametric shape would recover its
first point. At fixed bit length even this single coordinate is impossible
to recover for all positive scales a, with one nonzero mode and b=1. -/
theorem finiteEncodingImpossible (n : ℕ) :
    ¬ ∃ (code : (ℝ → ℝ × ℝ) → Fin n → Bool) (read : (Fin n → Bool) → ℝ),
      ∀ a : ℝ, 0 < a →
        read (code (fun θ =>
          (a*(1+(1/2)*Real.sin θ)*Real.cos θ, (1+(1/2)*Real.sin θ)*Real.sin θ))) = a := by
  rintro ⟨code, read, h⟩
  let F : ℕ → Fin n → Bool := fun i => code (fun θ =>
    (((i:ℝ)+1)*(1+(1/2)*Real.sin θ)*Real.cos θ, (1+(1/2)*Real.sin θ)*Real.sin θ))
  apply not_injective_infinite_finite F
  intro i j e
  have hi : read (F i) = (i:ℝ)+1 := h _ (by positivity)
  have hj : read (F j) = (j:ℝ)+1 := h _ (by positivity)
  rw [e,hj] at hi
  exact Nat.cast_injective (add_right_cancel hi.symm)

/-- The stated log-runtime difference vanishes at distinct locations
whenever the two observed runtime values agree. -/
theorem equalRuntimes (T : ℝ → ℝ) (x y : ℝ) (h : T x = T y) :
    |Real.log (T x) - Real.log (T y)| = 0 := by rw [h, sub_self, abs_zero]

/-- On a circular helix of fixed radius with z=cθ, the difference of
heights after one turn is 2πc, without a radial term. -/
theorem pitch (c θ : ℝ) :
    c*(θ + 2*Real.pi) - c*θ = 2*Real.pi*c := by ring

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
theorem curvatureFailure :
    deriv (deriv (fun u : ℝ => Real.exp u *
      Real.exp (∫ t in (1:ℝ)..Real.exp u, Real.sin (0*t)))) (Real.log 2) = 2 ∧
    Real.sin (0*Real.log 2) - ((2:ℝ)⁻¹) = -1/2 := by
  have hd : deriv Real.exp = Real.exp := funext fun x => (Real.hasDerivAt_exp x).deriv
  simp only [zero_mul, Real.sin_zero, intervalIntegral.integral_zero, Real.exp_zero, mul_one]
  rw [hd, hd, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

/-- The integrand derivative contributes an extra factor t. -/
theorem amplitudeAtZero :
    HasDerivAt (fun ε : ℝ => ∫ t in (1:ℝ)..2, Real.sin (ε*t)) (3/2) 0 := by
  have der : HasDerivAt (fun ε : ℝ => ∫ t in (1:ℝ)..2, Real.sin (ε*t))
      (∫ t in (1:ℝ)..2, Real.cos (0*t)*t) 0 := by
    let F := fun ε t : ℝ => Real.sin (ε*t)
    let G := fun ε t : ℝ => Real.cos (ε*t)*t
    have c (x : ℝ) : Continuous (F x) := by unfold F; fun_prop
    have c' (x : ℝ) : Continuous (G x) := by unfold G; fun_prop
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := G) (bound := fun t : ℝ => |t|) (μ := volume)
      (a := 1) (b := 2) (x₀ := 0) (s := Set.univ) univ_mem
      (.of_forall fun x => (c x).aestronglyMeasurable)
      ((c 0).intervalIntegrable 1 2) (c' 0).aestronglyMeasurable ?_
      (continuous_abs.intervalIntegrable _ _) ?_).2
    · refine .of_forall fun t _ x _ => ?_
      unfold G
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    · refine .of_forall fun t _ x _ => ?_
      simpa only [F, G, one_mul] using ((hasDerivAt_id' x).mul_const t).sin
  have integ : (∫ t in (1:ℝ)..2, t) = 3/2 := by
    have h : ∀ t ∈ Set.uIcc (1:ℝ) 2, HasDerivAt (fun x : ℝ => x*x/2) t t := by
      intro t _
      convert ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (continuous_id.intervalIntegrable _ _)]
    norm_num
  simpa only [zero_mul, Real.cos_zero, one_mul, integ] using der

/-- Exact normalized susceptibility and the distinct right-hand side
of the same source equation at α=β=ω=1, ε=0 and n=2. -/
theorem susceptibilityFailure :
    (1/(2*Real.exp (∫ t in (1:ℝ)..2, Real.sin (0*t)))) *
      |deriv (fun ε : ℝ => 2 * Real.exp (∫ t in (1:ℝ)..2, Real.sin (ε*t))) 0| = 3/2 ∧
    |Real.exp (∫ t in (1:ℝ)..2, Real.sin (0*t)) *
      (∫ t in (1:ℝ)..2, Real.cos (0*t))| = 1 := by
  rw [(amplitudeAtZero.exp.const_mul 2).deriv]
  norm_num [intervalIntegral.integral_const, smul_eq_mul]

end Archive.LogScale
end
end

/-! ## Rates -/

@[expose] public section
noncomputable section
namespace Archive.Cost

/-- Printed hours and ratio have each been rounded to a hundredth. -/
theorem rounded_seconds (hours factor : ℝ)
    (hh : |hours - 383764182166/100| ≤ 1/200)
    (hf : |factor - 1381551055748563/100| ≤ 1/200) :
    999999/1000000 < hours*3600/factor ∧ hours*3600/factor < 1000001/1000000 := by
  rw [abs_le] at hh hf
  have hp : 0 < factor := by linarith
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

def factor (k : ℕ) : ℝ := 1 + Real.sin (Real.log ((k:ℝ)+1)/2)/10
def running (base : ℝ) : ℕ → ℝ
  | 0 => base
  | k+1 => running base k * factor k

/-- The full recorded 50-epoch sample never reaches a negative
phase. Index zero gives a unit multiplier. -/
theorem positive_phase (k : ℕ) (hk : k < 50) :
    1 ≤ factor k ∧ factor k ≤ 11/10 ∧ (1 < factor k ↔ 0 < k) := by
  have hm : Monotone (fun x : ℝ => x - Real.sin x) := by
    apply monotone_of_deriv_nonneg (differentiable_id.sub Real.differentiable_sin)
    intro x
    exact ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).deriv.symm ▸
      sub_nonneg.mpr (Real.cos_le_one x)
  have hl := hm (show (0:ℝ) ≤ Real.pi / 6 by linarith [Real.pi_pos])
  simp only [Real.sin_pi_div_six, Real.sin_zero] at hl
  have h1 : (k:ℝ) + 1 ≤ 50 := by exact_mod_cast hk
  have h2 := Real.log_lt_log (by positivity : (0:ℝ) < k+1)
    (h1.trans_lt (by norm_num : (50:ℝ) < (3/2:ℝ)^10))
  rw [Real.log_pow] at h2
  norm_num at h2
  have hc : Real.log ((k:ℝ)+1)/2 < Real.pi := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)]
  by_cases hz : k = 0
  · subst k; norm_num [factor]
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  have hs := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [Real.log_pos (show (1:ℝ) < k+1 by linarith)] :
      0 < Real.log ((k:ℝ)+1)/2) hc
  unfold factor
  refine ⟨by linarith, by linarith [Real.sin_le_one (Real.log ((k:ℝ)+1)/2)],
    fun _ => Nat.pos_of_ne_zero hz, fun _ => by linarith⟩

/-- Jan 3, 5, 9. Preserve the direction and the factor in the source.
The sign restrictions are explicit in this diagnostic. -/
theorem afterLarger (before after ε : ℝ) (hb : 0 < before)
    (he : 0 < ε) (he' : ε < 1) (eq : before ≤ (1-ε)*after) :
    before < after := by
  have hp : 0 < after := pos_of_mul_pos_right (hb.trans_le eq) (by linarith)
  nlinarith [mul_pos he hp]

theorem flatImpossible (before after ε : ℝ) (hb : 0 < before) (ha : 0 ≤ after)
    (he : 1 ≤ ε) : ¬ before ≤ (1-ε)*after := by
  exact not_le_of_gt ((mul_nonpos_of_nonpos_of_nonneg (by linarith) ha).trans_lt hb)

/-- Aug 30, 2024. The printed parameters are retained exactly,
interpreting sin and log in the real numbers. -/
def runtime (n : ℕ) : ℝ := 2^n * (1 + 1/10 * Real.sin (1/2 * Real.log (2^n)))

theorem band (n : ℕ) : 9/10 * (2:ℝ)^n ≤ runtime n ∧ runtime n ≤ 11/10 * (2:ℝ)^n := by
  let x : ℝ := 1/2 * Real.log (2^n)
  have hi := mul_le_mul_of_nonneg_left (Real.sin_le_one x) (show (0:ℝ) ≤ 2^n by positivity)
  have lo := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin x) (show (0:ℝ) ≤ 2^n by positivity)
  unfold runtime
  dsimp [x] at hi lo
  constructor <;> linarith

theorem firstPrintedIndex :
    ¬ runtime 1 < 1^2 ∧ ¬ runtime 2 < 2^2 ∧ runtime 3 < 3^2 ∧ (2:ℝ)^3 < 3^2 := by
  have h1 := (band 1).1
  have h2 := (band 2).1
  have h3 := (band 3).2
  have h : (1:ℝ) ≤ 1 + Real.sin (Real.log ((2:ℝ)^2)/2)/10 := by
    have h := (positive_phase 3 (by decide)).1
    norm_num [factor] at h ⊢
    exact h
  have h₂ : runtime 2 = 4*(1 + Real.sin (Real.log ((2:ℝ)^2)/2)/10) := by
    unfold runtime
    rw [show (1/2:ℝ) * Real.log ((2:ℝ)^2) = Real.log ((2:ℝ)^2)/2 by ring]
    ring
  refine ⟨by linarith, by linarith, by linarith, by norm_num⟩

theorem aboveFromFive (n : ℕ) (hn : 5 ≤ n) : (n:ℝ)^2 < runtime n := by
  suffices h : (n:ℝ)^2 < 9/10 * (2:ℝ)^n from h.trans_le (band n).1
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ (2:ℝ) n, Nat.cast_add, Nat.cast_one]
    have h5 : (5:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n:ℝ)-5)]

/-- The cubic comparator in a different message is evaluated separately. -/
theorem cubeAtTwo : runtime 2 < 2^3 ∧ (2:ℝ)^2 < 2^3 := by
  constructor
  · linarith [(band 2).2]
  · norm_num

/-- Verify the printed rounded difference only. -/
theorem logdetPrinted :
    |(-4.9117519360:ℝ) - (-4.9117518523)| = 837 / 10000000000 ∧
    abs (|(-4.9117519360:ℝ) - (-4.9117518523)| - 8.4 / 100000000) ≤ 5 / 10000000000 := by
  norm_num [abs_of_neg, abs_of_pos]

/-- The original vertical arrays contain 1000 samples including the two endpoints.
For the 0..10 lift, the exact five-unit difference cannot occur at two integer indices. -/
theorem fiveNotSampled (i j : ℤ) :
    (10:ℚ)*j/999 - (10:ℚ)*i/999 ≠ 5 := by
  intro h
  have hn : (2:ℚ)*j - 2*i = 999 := by linarith
  have hi : (2:ℤ)*j - 2*i = 999 := by exact_mod_cast hn
  omega

theorem liftDifference (u : ℝ) :
    2*(u+1/2)-2*u = 1 ∧ 10*(u+1/2)-10*u = 5 := by
  constructor <;> ring

/-- Test the actual June formula on all positive real runtimes, explicitly
stating all variable domains. The two-sided bound is a diagnostic. -/
theorem modulation (T ε ω : ℝ) (ht : 0 < T) :
    T*(1-|ε|) ≤ T*(1+ε*Real.sin (ω*Real.log T)) ∧
    T*(1+ε*Real.sin (ω*Real.log T)) ≤ T*(1+|ε|) := by
  have h : |ε*Real.sin (ω*Real.log T)| ≤ |ε| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  rw [abs_le] at h
  constructor <;> apply mul_le_mul_of_nonneg_left _ ht.le <;> linarith

end Archive.Cost
end
end

/-! ## September -/

@[expose] public section
noncomputable section

namespace Elastic.EarlyView

/-- The unclamped positive extension of the September 2025 rule.
Multiplication by exp(5π/2) shifts its phase by exactly one turn. -/
theorem septemberScale (T : ℝ) (hT : 0 < T) :
    (Real.exp (5*Real.pi/2) * T) *
      (1 + (1/4) * Real.sin ((4/5) * Real.log (Real.exp (5*Real.pi/2) * T))) =
    Real.exp (5*Real.pi/2) * (T * (1 + (1/4) * Real.sin ((4/5) * Real.log T))) := by
  rw [Real.log_mul (Real.exp_pos _).ne' hT.ne', Real.log_exp,
    show (4/5) * (5*Real.pi/2 + Real.log T) = (4/5) * Real.log T + 2*Real.pi by ring,
    Real.sin_add_two_pi, mul_assoc]

/-- The positive extension stays in the original quarter-width band. -/
theorem septemberBand (T : ℝ) (hT : 0 < T) :
    (3/4)*T ≤ T * (1 + (1/4) * Real.sin ((4/5) * Real.log T)) ∧
    T * (1 + (1/4) * Real.sin ((4/5) * Real.log T)) ≤ (5/4)*T := by
  have lo := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin ((4/5)*Real.log T)) hT.le
  have hi := mul_le_mul_of_nonneg_left (Real.sin_le_one ((4/5)*Real.log T)) hT.le
  constructor <;> linarith

/-- On the positive branch the derivative lies between 0.55 and 1.45. -/
theorem septemberDerivative (T : ℝ) (hT : 0 < T) :
    ∃ v : ℝ, 11/20 ≤ v ∧ v ≤ 29/20 ∧
      HasDerivAt (fun t : ℝ => t * (1 + (1/4) * Real.sin ((4/5) * Real.log t))) v T := by
  have hsin := ((Real.hasDerivAt_log hT.ne').const_mul (4/5)).sin
  have h := (hasDerivAt_id' T).mul ((hsin.const_mul (1/4)).const_add 1)
  let u := (4/5) * Real.log T
  have hmul : T * ((1/4) * (Real.cos u * ((4/5)*T⁻¹))) = (1/5) * Real.cos u := by
    field_simp
  refine ⟨_, ?_, ?_, h⟩ <;> rw [hmul, one_mul]
  · linarith [Real.neg_one_le_sin u, Real.neg_one_le_cos u]
  · linarith [Real.sin_le_one u, Real.cos_le_one u]

/-- Exact order preservation on all positive inputs. -/
theorem septemberOrder :
    StrictMonoOn (fun t : ℝ => t * (1 + (1/4) * Real.sin ((4/5) * Real.log t)))
      (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro T hT
    obtain ⟨_, _, _, h⟩ := septemberDerivative T hT
    exact h.continuousAt.continuousWithinAt
  · intro T hT
    obtain ⟨v, lo, _, h⟩ := septemberDerivative T (interior_subset hT)
    rw [h.deriv]
    linarith

/-- The archived implementation uses log(max(T,1)). -/
theorem septemberClamp (T : ℝ) :
    T * (1 + (1/4) * Real.sin ((4/5) * Real.log (max T 1))) =
      if T ≤ 1 then T else T * (1 + (1/4) * Real.sin ((4/5) * Real.log T)) := by
  by_cases h : T ≤ 1
  · simp [h]
  · simp [max_eq_left (le_of_not_ge h), h]

/-- The scaling identity holds for the actual clamped rule from 1 onward. -/
theorem septemberClampedScale (T : ℝ) (hT : 1 ≤ T) :
    (Real.exp (5*Real.pi/2) * T) *
      (1 + (1/4) * Real.sin ((4/5) * Real.log (max (Real.exp (5*Real.pi/2) * T) 1))) =
    Real.exp (5*Real.pi/2) * (T * (1 + (1/4) * Real.sin ((4/5) * Real.log (max T 1)))) := by
  have hp : 1 ≤ Real.exp (5*Real.pi/2) := Real.one_le_exp_iff.mpr (by linarith [Real.pi_pos])
  rw [max_eq_left (one_le_mul_of_one_le_of_one_le hp hT), max_eq_left hT]
  exact septemberScale T (by linarith)

/-- Below the clamp the implementation acts by the identity, so it too
orders all positive inputs exactly as before. -/
theorem septemberClampedOrder :
    StrictMonoOn (fun t : ℝ => t * (1 + (1/4) * Real.sin ((4/5) * Real.log (max t 1))))
      (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [septemberClamp, septemberClamp]
  by_cases h : y ≤ 1
  · rw [ite_eq_left h, ite_eq_left (hxy.le.trans h)]
    exact hxy
  rw [ite_eq_right h]
  by_cases k : x ≤ 1
  · rw [ite_eq_left k]
    have hc := septemberOrder (show (1:ℝ) ∈ Set.Ioi 0 from zero_lt_one) hy (lt_of_not_ge h)
    simp only [Real.log_one, mul_zero, Real.sin_zero, add_zero, one_mul] at hc
    exact lt_of_le_of_lt k hc
  · rw [ite_eq_right k]
    exact septemberOrder hx hy hxy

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
theorem gap_order (E₀ E₁ : ℝ) : 0 < gap E₀ E₁ ↔ E₀ < E₁ :=
  sub_pos

/-- The two June 1 examples give the same subtraction. -/
theorem june_example :
    (1.456 : ℝ) - 0.123 = 1.333 ∧ 0 < (1.333 : ℝ) := by norm_num

/-- The finite Gershgorin theorem in the long June and July texts.
The premise spells out the complex eigenvalue equation and a nonzero
eigenvector. The conclusion has an existential disc index. -/
theorem gershgorin (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (hz : ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ i, (∑ j, A i j * v j) = z * v i) :
    ∃ i, ‖z - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
  obtain ⟨v, hv, hAv⟩ := hz
  have hne : ∃ j, v j ≠ 0 := by
    by_contra h
    apply hv
    funext j
    exact by_contradiction (fun hne => h ⟨j, hne⟩)
  obtain ⟨j, hj⟩ := hne
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j, Finset.mem_univ j⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ (fun k => ‖v k‖) hs
  have hpos : 0 < ‖v i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hj) (hmax j (Finset.mem_univ j))
  have he : (z - A i i) * v i = ∑ k ∈ Finset.univ.erase i, A i k * v k := by
    rw [Finset.sum_erase_eq_sub hi, hAv i, sub_mul]
  refine ⟨i, le_of_mul_le_mul_right ?_ hpos⟩
  rw [← norm_mul, he, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro k _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hmax k (Finset.mem_univ k)) (norm_nonneg _)

/-- What follows from the displayed C/a estimate at positive spacing.
The estimate itself is not established by the source. -/
theorem conditional_nonzero (a C Δ : ℝ) (ha : 0 < a) (hc : 0 < C) (hb : C/a ≤ Δ) :
    0 < Δ :=
  lt_of_lt_of_le (div_pos hc ha) hb

/-- As stated in the source, a is positive and tends to zero, and a fixed
positive C is independent of N. With those premises, the asserted lower
bound forces unbounded growth in the very units in which it is written. -/
theorem conditional_limit (a Δ : ℕ → ℝ) (C : ℝ)
    (ha : ∀ n, 0 < a n) (hlim : Tendsto a atTop (𝓝 0))
    (hc : 0 < C) (hb : ∀ n, C / a n ≤ Δ n) :
    Tendsto Δ atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro b
  by_cases h : 0 < b
  · filter_upwards [hlim.eventually_lt_const (div_pos hc h)] with n hn
    refine le_trans ?_ (hb n)
    rw [le_div_iff₀ (ha n), mul_comm]
    exact ((lt_div_iff₀ h).mp hn).le
  · exact Eventually.of_forall (fun n => le_trans (not_lt.mp h)
      (conditional_nonzero _ _ _ (ha n) hc (hb n)).le)

/-- Printed hours in the numerical diagonalization and Monte Carlo columns
at sizes 8, 16, 24 and 32, respectively. -/
theorem reported_hours :
    (0.5 : ℝ) < 2.0 ∧ (2.0 : ℝ) < 12.0 ∧
    (8.0 : ℝ) < 48.0 ∧ (24.0 : ℝ) < 192.0 := by norm_num

/-- Printed memory usage in GB, in the same row order. -/
theorem reported_memory :
    (0.2 : ℝ) < 0.5 ∧ (1.5 : ℝ) < 4.0 ∧
    (8.0 : ℝ) < 20.0 ∧ (32.0 : ℝ) < 80.0 := by norm_num

/-- Exact-arithmetic reading of the 100-point inclusive coupling grid. -/
def grid (k : Fin 100) : ℝ := 0.1 + (2.0 - 0.1) * k.val / 99

/-- The archived first plotting rule. ξ is the sampled normal variate.
No claim is made about the value drawn in a particular execution. -/
def plotted (g ξ : ℝ) := 0.2 * Real.sqrt g + 0.1 * ξ

/-- The archived second plotting rule. The four inputs are separate draws. -/
def plottedBySize (g ξ₈ ξ₁₆ ξ₂₄ ξ₃₂ : ℝ) :=
  (0.2 * Real.sqrt g + 0.02 * ξ₈,
   0.3 * Real.sqrt g + 0.02 * ξ₁₆,
   0.35 * Real.sqrt g + 0.02 * ξ₂₄,
   0.4 * Real.sqrt g + 0.02 * ξ₃₂)

/-- The first formula permits a drop between the first two grid points.
This addresses monotonicity as a property of the formula, not an unseen plot. -/
theorem plot_can_decrease :
    grid 0 < grid 1 ∧ plotted (grid 1) (-1) < plotted (grid 0) 1 := by
  have hs : Real.sqrt (grid 1) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    norm_num [grid]
  constructor
  · norm_num [grid]
  · have hp := Real.sqrt_pos_of_pos (show 0 < grid 0 by norm_num [grid])
    unfold plotted
    linarith


/-- The displayed coefficient, with its ordinary nonzero-denominator domain. -/
def beta (N : ℕ) (g : ℝ) : Option ℝ :=
  if g = 0 then none else some (2*N / g^2)

/-- The four link variables in the order of the written plaquette product.
The caller supplies the links at their indicated lattice sites. -/
def plaquette {N : ℕ} (u v u' v' : Matrix (Fin N) (Fin N) ℂ) :=
  u * v * u'.conjTranspose * v'.conjTranspose

/-- The four-direction action from the August text, written in terms of
the indicated plaquette matrices. The geometric link constraints are
separate from this expression. -/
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
theorem sequence_limit (EN : ℝ → ℝ) (h : Foundation EN)
    (x : ℕ → ℝ) (l : ℝ) (hx : Tendsto x atTop (𝓝 l)) :
    Tendsto (fun n => EN (x n)) atTop (𝓝 (EN l)) := by
  have hc : Continuous EN := (h.2.1.orderIsoOfSurjective EN h.1.2).continuous
  exact (hc.tendsto l).comp hx

theorem order_preserved (EN : ℝ → ℝ) (h : Foundation EN) (x y : ℝ) :
    (EN x < EN y ↔ x < y) ∧ (EN x ≤ EN y ↔ x ≤ y) :=
  ⟨h.2.1.lt_iff_lt, h.2.1.le_iff_le⟩

/-- A single admissible map witnesses each failure below. -/
theorem shift_allowed : Foundation (fun x => x + 1) := by
  have hm : StrictMono (fun x : ℝ => x + 1) := by
    intro x y h
    exact add_lt_add_left h 1
  refine ⟨⟨hm.injective, fun y => ⟨y-1, sub_add_cancel y 1⟩⟩, hm, ?_⟩
  intro a
  exact tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.add continuous_const).tendsto a)

/-- Section 2.1. All three equalities fail even using the same pair (1,1).
The fourth conjunct records the distinct possible zero-denominator defect. -/
theorem arithmetic_failure :
    ∃ EN : ℝ → ℝ, Foundation EN ∧
      EN 1 + EN 1 ≠ EN (1+1) ∧
      EN 1 * EN 1 ≠ EN (1*1) ∧
      ((1:ℝ) ≠ 0 ∧ EN 1 ≠ 0 ∧ EN (1/1) ≠ EN 1 / EN 1) ∧
      ∃ y, y ≠ 0 ∧ EN y = 0 := by
  refine ⟨fun x => x+1, shift_allowed, ?_, ?_, ?_, -1, ?_⟩ <;> norm_num

/-- Section 4.1. For f identically zero, both ordinary derivatives exist.
The derivative of the transformed function is not EN of the derivative. -/
theorem derivative_failure :
    ∃ EN : ℝ → ℝ, Foundation EN ∧
    ∃ f : ℝ → ℝ, ∀ x, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (EN ∘ f) x ∧
      deriv (EN ∘ f) x ≠ EN (deriv f x) := by
  refine ⟨fun x => x+1, shift_allowed, fun _ => 0, ?_⟩
  intro x
  have h := hasDerivAt_const x (0 : ℝ)
  have g := hasDerivAt_const x (0 + 1 : ℝ)
  exact ⟨h.differentiableAt, g.differentiableAt, by
    change deriv (fun _ : ℝ => (0:ℝ) + 1) x ≠ deriv (fun _ : ℝ => (0:ℝ)) x + 1
    rw [g.deriv, h.deriv]
    norm_num⟩

/-- Section 4.1, indefinite integrals. Even EN applied to the zero
antiderivative of the zero function fails to be an antiderivative of EN ∘ f. -/
theorem antiderivative_failure :
    ∃ EN : ℝ → ℝ, Foundation EN ∧
    ∃ f F : ℝ → ℝ, (∀ x, HasDerivAt F (f x) x) ∧
      ∀ x, ¬HasDerivAt (EN ∘ F) (EN (f x)) x := by
  refine ⟨fun x => x+1, shift_allowed, fun _ => 0, fun _ => 0,
    fun x => hasDerivAt_const x _, ?_⟩
  intro x h
  have e := (hasDerivAt_const x (0 + 1 : ℝ)).unique h
  norm_num at e

/-- First October walk. Python range has an exclusive endpoint.
A candidate start 3k is included exactly when 3k < length−3. -/
theorem oct6_first_range (n k : ℕ) :
    3*k < n-3 ↔ k < (n-1)/3 := by omega

/-- Second October walk. Its distinct exclusive endpoint is length−2. -/
theorem oct6_second_range (n k : ℕ) :
    3*k < n-2 ↔ k < n/3 := by omega

/-- The coordinate arithmetic as written in the two separate source cells. -/
def firstCoordinate (d : Fin 10) : ℝ := ((d.val : ℝ) / 9) - 0.5
def secondCoordinate (d : Fin 10) : ℝ := (d.val : ℝ) - 4.5

theorem centered_digits (d : Fin 10) :
    -0.5 ≤ firstCoordinate d ∧ firstCoordinate d ≤ 0.5 ∧
    -4.5 ≤ secondCoordinate d ∧ secondCoordinate d ≤ 4.5 := by
  have h : (d.val : ℝ) ≤ 9 := by exact_mod_cast (show d.val ≤ 9 by omega)
  have h0 : 0 ≤ (d.val : ℝ) := Nat.cast_nonneg _
  unfold firstCoordinate secondCoordinate
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- The actual number of triples selected from inputs of the specified lengths.
This check assumes no particular textual format for π. -/
theorem range_counts :
    ((9999-1)/3 : ℕ) = 3332 ∧ ((10000-1)/3 : ℕ) = 3333 ∧
    (10000/3 : ℕ) = 3333 ∧ (9999/3 : ℕ) = 3333 := by decide

/-- The x,y,z coordinate formulas of 7610004f, 4e543d5d, aad4cc9e and
5c2be70f. Here t is the normalized position in the array. -/
def flatPlot (t : ℝ) : ℝ × ℝ :=
  (20*t*Real.cos (50*Real.pi*t), 20*t*Real.sin (50*Real.pi*t))

def raisedPlot (t : ℝ) : ℝ × ℝ × ℝ :=
  (20*t*Real.cos (50*Real.pi*t), 20*t*Real.sin (50*Real.pi*t), -10+20*t)

def animationPlot (t : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sqrt (2*t)*Real.cos (20*Real.pi*t), Real.sqrt (2*t)*Real.sin (20*Real.pi*t), 2*t)

def constantPlot (t : ℝ) : ℝ × ℝ × ℝ :=
  ((0.5 + 2*t)*Real.cos (2*Real.pi*10*t), (0.5 + 2*t)*Real.sin (2*Real.pi*10*t), -1+2*t)

/-- The recorded animation normalizes depths ranging from 0 to 2. -/
theorem alpha_channel (t : ℝ) :
    ((animationPlot t).2.2-0)/(2-0) = t := by
  unfold animationPlot
  dsimp
  ring

/-- 5c2be70f uses five input arrays and 120 animation frames.
Each input returns every fifth frame at a new azimuth. -/
theorem frame_schedule (frame : ℕ) :
    (frame + 5) % 5 = frame % 5 ∧ (frame + 5)*4 = frame*4 + 20 := by omega


/-- SymPy rendered these residuals without assigning a parameterization.
The two nonzero premises on the division expression record its actual
domain as a partial mathematical expression. -/
def addResidual (EN : ℝ → ℝ) (x y : ℝ) := EN x + EN y - EN (x + y)
def mulResidual (EN : ℝ → ℝ) (x y : ℝ) := EN x * EN y - EN (x * y)
def divResidual (EN : ℝ → ℝ) (x y : ℝ) : Option ℝ :=
  if y = 0 ∨ EN y = 0 then none else some (EN x / EN y - EN (x/y))

/-- Pointwise version of the displayed differential equation. -/
def equationAt (EN x : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt (EN ∘ x) (EN (f t (x t))) t

/-- On the constant zero trajectory with zero field, EN of the derivative
agrees with EN of the field. The ordinary derivative of the composition fails
the same equation. This checks the two alternatives actually printed. -/
theorem ode_alternatives :
    ∃ EN : ℝ → ℝ, Foundation EN ∧
    ∃ x : ℝ → ℝ, ∃ f : ℝ → ℝ → ℝ, ∀ t,
      EN (deriv x t) = EN (f t (x t)) ∧ ¬ equationAt EN x f t := by
  refine ⟨fun x => x+1, shift_allowed, fun _ => 0, fun _ _ => 0, ?_⟩
  intro t
  constructor
  · rw [(hasDerivAt_const t (0:ℝ)).deriv]
  · intro h
    have he := (hasDerivAt_const t (0 + 1 : ℝ)).unique h
    norm_num at he

/-- The archived table's own count columns are d² and 2dr, respectively.
With r = int(512 × 0.2), the claimed 80 percent reduction fails. -/
theorem matrix_claim_fails :
    (512 * 2 / 10 : ℕ) = 102 ∧
    ¬ 5 * (2 * 512 * 102 : ℕ) ≤ 512^2 := by decide

/-- Numerical timings printed in the same table, in hundredths of a millisecond. -/
theorem printed_time_order : (167:ℕ) < 250 := by decide

/-- Part C uses max(T,1) in both logarithms, and T is the actual input
to each function. The susceptibility body omits the supplied eps argument. -/
def runtime (T eps omega : ℝ) :=
  T * (1 + eps * Real.sin (omega * Real.log (max T 1)))

def susceptibility (T _eps omega : ℝ) :=
  |Real.sin (omega * Real.log (max T 1))|

def curvatureProxy (T dT : ℝ) :=
  |dT| / ((1 + T*T) ^ (1.5 : ℝ))

theorem sample_count : (600-10 : ℕ) = 590 := by decide

/-- 2fc451de. Fibonacci terminal digits repeat after 60 terms. -/
theorem fibonacci_last_digit (n : ℕ) :
    Nat.fib (n + 60) % 10 = Nat.fib n % 10 := by
  have hp : ∀ k : ℕ, Nat.fib (k+60) % 10 = Nat.fib k % 10 ∧
      Nat.fib (k+60+1) % 10 = Nat.fib (k+1) % 10 := by
    intro k
    induction k with
    | zero => decide +kernel
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change Nat.fib (k+60+2) % 10 = Nat.fib (k+2) % 10
      rw [Nat.fib_add_two (n := k+60), Nat.fib_add_two (n := k), Nat.add_mod, ih.1, ih.2, ← Nat.add_mod]
  exact (hp n).1


/-- The directions in the ten-point compass are unit vectors. -/
theorem compass_step (d : Fin 10) :
    let θ := (d.val : ℝ) * (2 * Real.pi / 10)
    Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
  dsimp only
  rw [add_comm, Real.sin_sq_add_cos_sq]

/-- The cumulative heading is a different rule. Its steps too have unit length. -/
theorem turning_step (angle : ℝ) (d : Fin 10) :
    let θ := angle + (d.val : ℝ) * (2 * Real.pi / 10)
    Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
  dsimp only
  rw [add_comm, Real.sin_sq_add_cos_sq]

/-- The matrix in f1e80ae7 acts on the previous direction. -/
theorem rotation_step (x y angle : ℝ) :
    (Real.cos angle*x - Real.sin angle*y)^2 +
    (Real.sin angle*x + Real.cos angle*y)^2 = x^2 + y^2 := by
  calc
    _ = (Real.sin angle ^ 2 + Real.cos angle ^ 2) * (x^2 + y^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

/-- A concrete mismatch between a one-based prime position and a zero-based
array subscript equal to that prime. The fourth position is composite. -/
theorem subscript_failure :
    Nat.Prime 3 ∧ ¬ Nat.Prime (3+1) ∧ (3:ℕ) ≠ 3-1 := by decide

/-- A leading integer digit at zero-based index 0 puts the first
decimal digit at index 1. The six indices beginning at 761 omit 767. -/
theorem highlight_indices :
    (761:ℕ) + 6 = 767 ∧ ¬ ((761:ℕ) ≤ 767 ∧ 767 < 761 + 6) := by decide

theorem shell_size : (10000:ℕ) / 100 = 100 ∧ (10000:ℕ) % 100 = 0 := by decide

/-- The division by nine in digit coloring sends the two extreme digits
to the endpoints of the color scale. -/
theorem digit_scale :
    (0:ℝ) / 9 = 0 ∧ (9:ℝ) / 9 = 1 := by norm_num

end Elastic.Source25
end
end

/-! ## Records -/

@[expose] public section
noncomputable section
namespace Archive.Further

/-- No single diagonal in a fourteen by fourteen grid can have twenty-five distinct cells. -/
theorem diagonalLimit (f : Fin 25 → Fin 14 × Fin 14)
    (h : ∀ i, (f i).1.val + (f i).2.val = 13) : ¬ Function.Injective f := by
  intro hf
  have hinj : Function.Injective (fun i => (f i).1) := by
    intro i j he
    apply hf
    apply Prod.ext he
    apply Fin.ext
    have h₁ := h i
    change (f i).1 = (f j).1 at he
    have h₂ := h j
    rw [he] at h₁
    omega
  have := Fintype.card_le_of_injective _ hinj
  simp at this

/-- Already the probability mass at 11 exceeds the claimed entire tail.
The integer comparison uses p=7/25, 1−p=18/25 and clears denominators. -/
theorem binomialMass :
    23 * 25^25 < Nat.choose 25 11 * 7^11 * 18^14 * 100000 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 11 ≤ 25)]
  decide +kernel

/-- For a successor on a spiral indexed by consecutive integers there are
no periodic points. -/
theorem noPeriodicBooths {X : Type*} (T : X → X) (idx : X → ℕ)
    (step : ∀ x, idx (T x) = idx x + 1) (x : X) (k : ℕ) (hk : 0 < k) :
    T^[k] x ≠ x := by
  have e : ∀ m, idx (T^[m] x) = idx x + m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', step, ih, Nat.add_assoc]
  intro h
  have he := e k
  rw [h] at he
  omega

/-- The fixed-point exponential series is identically one in this model. -/
theorem successorZeta {X : Type*} (T : X → X) (idx : X → ℕ)
    (step : ∀ x, idx (T x) = idx x + 1) (primeWeight : X → ℂ) (z : ℂ) :
    Complex.exp (∑' k : ℕ, z^(k+1)/(k+1) *
      ∑' x : {x : X // T^[k+1] x = x}, primeWeight x.val) = 1 := by
  have emptySum (k : ℕ) : (∑' x : {x : X // T^[k+1] x = x}, primeWeight x.val) = 0 := by
    have he : (fun x : {x : X // T^[k+1] x = x} => primeWeight x.val) = fun _ => (0:ℂ) := by
      funext x
      exact (noPeriodicBooths T idx step x.val (k+1) (Nat.succ_pos _) x.property).elim
    rw [he, tsum_zero]
  simp only [emptySum, mul_zero, tsum_zero, Complex.exp_zero]

/-- A radial sum over finitely many vertices vanishes when the window
is zero at all their offsets. -/
theorem shellOutside {I : Type*} [Fintype I] (weight radius : I → ℝ) (window : ℝ → ℝ)
    (r B : ℝ) (h : ∀ x, x < -B → window x = 0) (far : ∀ i, radius i + B < r) :
    (∑ i, window (radius i - r) * weight i) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [h _ (by linarith [far i]), zero_mul]

/-- Index zero and index 4999 of the May plot both have coordinates
(1,0). The 50-point highlight selection includes both. -/
theorem mayEndpoints :
    let r := fun t : ℝ => 1 + (10/100)*Real.sin t + (7/100)*Real.sin (2*t)
      - (5/100)*Real.sin (3*t) + (3/100)*Real.sin (5*t) - (2/100)*Real.sin (8*t)
    let pt := fun t : ℝ => (r t*Real.cos t,r t*Real.sin t)
    pt 0 = (1,0) ∧ pt (2*Real.pi*20) = (1,0) := by
  have h (m : ℕ) : Real.sin (m*(2*Real.pi*20)) = 0 := by
    rw [show (m:ℝ)*(2*Real.pi*20) = 0 + ((m*20:ℕ):ℝ)*(2*Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h5 := h 5
  have h8 := h 8
  have c : Real.cos (2*Real.pi*20) = 1 := by
    rw [show (2:ℝ)*Real.pi*20 = 0 + ((20:ℕ):ℝ)*(2*Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  norm_num at h1 h2 h3 h5 h8
  simp only [h1,h2,h3,h5,h8,c]
  norm_num

/-- The October camera animation uses radius sqrt(z), giving exactly this surface. -/
theorem depthRadius (z θ : ℝ) (hz : 0 ≤ z) :
    (Real.sqrt z * Real.cos θ)^2 + (Real.sqrt z * Real.sin θ)^2 = z := by
  rw [mul_pow, mul_pow, ← mul_add, add_comm, Real.sin_sq_add_cos_sq, mul_one, Real.sq_sqrt hz]

/-- In the September 2024 exponent rewrite, the holomorphic identity
function and σ=t=1 exhibit the missing cross term. -/
theorem exponentMismatch :
    (1 + Complex.I)*(1 + Complex.I) ≠ 1*1 + Complex.I*Complex.I := by
  intro he
  have ha : 2*Complex.I = 0 := by linear_combination he
  exact (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) Complex.I_ne_zero) ha

/-- The allowed entire constant modulation φ=2 gives an ordinary regular
point at s=1 for the continued composition ζ(2s). -/
theorem regularAtOne :
    DifferentiableAt ℂ (fun s : ℂ => riemannZeta (s*2)) 1 := by
  exact (differentiableAt_riemannZeta (by norm_num : (1:ℂ)*2 ≠ 1)).comp 1
    (differentiableAt_id.mul_const (2:ℂ))

/-- Positive constant modulation on the critical line need not be one. -/
theorem positivityNotIdentity : (0:ℝ) < 2 ∧ (2:ℂ) ≠ 1 := by norm_num

/-- A polynomial modulation positive on the critical line can move
the preimage of the classical trivial zero −2 into the open strip. -/
theorem offLineZero :
    ∃ φ : ℂ → ℂ, Differentiable ℂ φ ∧
      (∀ t : ℝ, ∃ y : ℝ, 0 < y ∧ φ (1/2 + t*Complex.I) = y) ∧
      (3/4 : ℂ).re ≠ 1/2 ∧ riemannZeta (3/4 * φ (3/4)) = 0 := by
  refine ⟨fun s => 1 - (176/3)*(s-1/2)^2, ?_, ?_, by norm_num, ?_⟩
  · exact differentiable_const _ |>.sub (differentiable_const _ |>.mul
      ((differentiable_id.sub (differentiable_const _)).pow 2))
  · intro t
    refine ⟨1+(176/3)*t^2, by nlinarith [sq_nonneg t], ?_⟩
    push_cast
    rw [show 1/2 + t*Complex.I - 1/2 = t*Complex.I by ring,
      mul_pow, Complex.I_sq]
    ring
  · convert riemannZeta_neg_two_mul_nat_add_one 0 using 2
    norm_num

/-- A test of the missing distributional assumption. With 16 ones and one
eighteen, choosing a gap uniformly gives the displayed mean and variance.
The tail exceeds the proposed bound. This is not a test of Gaussian data. -/
theorem gapTest :
    (16*1+18)/17 = (2:ℝ) ∧ (16*(1-2)^2+(18-2)^2)/17=(4:ℝ)^2 ∧
    |(1:ℝ)-2| ≤ 15 ∧ |(18:ℝ)-2| > 15 ∧ (1:ℝ)/17 > 2*Real.exp (-(15^2)/(2*4^2)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [neg_div,Real.exp_neg,←div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.exp_pos _)).mpr
  have h1 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h1 6
  have h2 : Real.exp ((6:ℕ) * (1:ℝ)) ≤ Real.exp (15^2/(2*4^2)) :=
    Real.exp_le_exp.mpr (by norm_num)
  rw [Real.exp_natCast_mul] at h2
  have hh := h6.trans h2
  rw [show (2:ℝ)^6 = 64 by norm_num] at hh
  linarith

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
def testPhi (s : ℂ) : ℂ := 1 - 144 * (s - 1/2)^2

theorem entireTest : Differentiable ℂ testPhi := by
  unfold testPhi
  fun_prop

theorem lineValue (t : ℝ) : testPhi (1/2 + t*I) = ↑(1 + 144*t^2 : ℝ) := by
  unfold testPhi
  push_cast
  rw [add_sub_cancel_left, mul_pow, I_sq]
  ring

theorem linePositive (s : ℂ) (hs : s.re = 1/2) :
    (testPhi s).im = 0 ∧ 0 < (testPhi s).re := by
  have he : s = (1/2:ℂ) + ↑s.im * I := by
    simpa [hs] using (re_add_im s).symm
  have hv : testPhi s = ↑(1 + 144*s.im^2 : ℝ) := by
    exact (congrArg testPhi he).trans (lineValue s.im)
  rw [hv, ofReal_im, ofReal_re]
  exact ⟨rfl, by positivity⟩

theorem positiveDoesNotMeanOne : testPhi (1/2 + I) ≠ 1 := by
  have h := lineValue 1
  norm_num at h
  rw [h]
  norm_num

theorem stripZero :
    ∃ z : ℂ, 0 < z.re ∧ z.re < 1 ∧ z.re ≠ 1/2 ∧
      z * testPhi z = -2 ∧ riemannZeta (z * testPhi z) = 0 := by
  have hz : (1/4:ℂ) * testPhi (1/4) = -2 := by unfold testPhi; norm_num
  refine ⟨1/4, by norm_num, by norm_num, by norm_num, hz, ?_⟩
  rw [hz]
  simpa using riemannZeta_neg_two_mul_nat_add_one 0

/-- Line 79 separates the arguments of the elasticity function.
The same polynomial violates that equality already at σ=1/2, t=1. -/
theorem exponentSplit :
    ((1/2:ℂ) + I) * testPhi (1/2 + I) ≠
      (1/2:ℂ) * testPhi (1/2) + I * testPhi I := by
  intro h
  have h' := congrArg Complex.re h
  norm_num [testPhi, pow_two, Complex.mul_re, Complex.mul_im] at h'

theorem noPoleAtOneForTwo :
    DifferentiableAt ℂ (fun z => riemannZeta (z * 2)) 1 := by
  exact (differentiableAt_riemannZeta (s:=1*2) (by norm_num)).comp 1
    (differentiableAt_id.mul_const (2:ℂ))

end Archive.ElasticZeta
end
end

/-!
The early transcript records two different interval products. Compare them
on their own terms. Distributivity for the second product is posed as an
open issue at R00530 line 632. The characterization below answers it for
closed real interval ranges. It is an audit result, not a quotation.

The distinction between EN as a bijection into a separate domain and EN
as a real-valued function with ordinary real operations matters throughout.
-/

@[expose] public section
noncomputable section
namespace OriginalArithmetic

def plus (A B : ℝ × ℝ) : ℝ × ℝ := (A.1+B.1,A.2+B.2)
def times (A B : ℝ × ℝ) : ℝ × ℝ := (A.1*B.1,A.2*B.2)

/-- R00530, lines 249, 258, 279. Matching endpoints only. -/
theorem endpoint_identities (A B C : ℝ × ℝ) :
    plus A (plus B C) = plus (plus A B) C ∧ plus A B = plus B A ∧
    times A (plus B C) = plus (times A B) (times A C) := by
  simp only [plus,times,Prod.mk.injEq]
  exact ⟨⟨(add_assoc _ _ _).symm,(add_assoc _ _ _).symm⟩,
    ⟨add_comm _ _,add_comm _ _⟩,⟨mul_add _ _ _,mul_add _ _ _⟩⟩

theorem endpoint_example : plus (2,3) (1,2) = (3,5) ∧ times (2,3) (1,2) = (2,6) := by
  norm_num [plus,times]

/-- Reachable values. The correspondence with the four-corner rule on
closed real intervals is Elastic.RealRanges.real_interval_ranges in the main archive. -/
def sums (A B : Set ℝ) := Set.image2 (· + ·) A B
def products (A B : Set ℝ) := Set.image2 (· * ·) A B

theorem distributive_inclusion (A B C : Set ℝ) :
    products A (sums B C) ⊆ sums (products A B) (products A C) := by
  rintro _ ⟨x,hx,_,⟨y,hy,z,hz,rfl⟩,rfl⟩
  exact ⟨x*y,⟨x,hx,y,hy,rfl⟩,x*z,⟨x,hx,z,hz,rfl⟩,(mul_add x y z).symm⟩

/-- The universal law for all closed real addends characterizes a singleton multiplier. -/
theorem full_distributivity_iff (l u : ℝ) (ordered : l ≤ u) :
    (∀ a b c d : ℝ, a ≤ b → c ≤ d →
      products (Set.Icc l u) (sums (Set.Icc a b) (Set.Icc c d)) =
      sums (products (Set.Icc l u) (Set.Icc a b))
        (products (Set.Icc l u) (Set.Icc c d))) ↔ l = u := by
  constructor
  · intro h
    have v : u*1 + l*(-1) ∈
        sums (products (Set.Icc l u) (Set.Icc 1 1))
          (products (Set.Icc l u) (Set.Icc (-1) (-1))) :=
      ⟨u*1,⟨u,⟨ordered,le_rfl⟩,1,⟨le_rfl,le_rfl⟩,rfl⟩,
       l*(-1),⟨l,⟨le_rfl,ordered⟩,-1,⟨le_rfl,le_rfl⟩,rfl⟩,rfl⟩
    rw [← h 1 1 (-1) (-1) le_rfl le_rfl] at v
    obtain ⟨x,_,_,⟨y,hy,z,hz,rfl⟩,eq⟩ := v
    rw [Set.Icc_self, Set.mem_singleton_iff] at hy hz
    rw [hy,hz] at eq
    linarith
  · rintro rfl a b c d _ _
    apply Set.Subset.antisymm (distributive_inclusion _ _ _)
    rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,_,⟨t,ht,z,hz,rfl⟩,rfl⟩
    rw [Set.Icc_self, Set.mem_singleton_iff] at hx ht
    exact ⟨l,Set.left_mem_Icc.mpr le_rfl,y+z,⟨y,hy,z,hz,rfl⟩,by rw [hx,ht]; exact mul_add l y z⟩

/-- R00634 line 34. Existence of a unique output for each input
does not imply the heading "Bijectiveness". -/
theorem unique_output_test :
    ∃ f : ℝ → ℝ, (∀ x, ∃! y, y = f x) ∧ ¬ Function.Injective f ∧ ¬ Function.Surjective f := by
  refine ⟨fun _ => 0,fun _ => ⟨0,rfl,fun _ h => h⟩,?_,?_⟩
  · intro h
    exact zero_ne_one (h (a₁:=0) (a₂:=1) rfl)
  · intro h
    obtain ⟨x,hx⟩ := h 1
    exact zero_ne_one hx

theorem single_output {E : Type*} (f : ℝ → E) (x : ℝ) :
    ¬ ∃ a b, a ≠ b ∧ a = f x ∧ b = f x := by
  rintro ⟨a,b,ne,rfl,rfl⟩
  exact ne rfl

/-- R00634 lines 38–42, taking bijectivity as an assumption and giving
distinct names to the two operations identified in the prose. -/
theorem transported_laws_iff {E : Type*} (EN : ℝ ≃ E) (add mul : E → E → E) :
    ((∀ x y, EN (x + y) = add (EN x) (EN y)) ∧
     (∀ x y, EN (x * y) = mul (EN x) (EN y))) ↔
    ((∀ a b, add a b = EN (EN.symm a + EN.symm b)) ∧
     (∀ a b, mul a b = EN (EN.symm a * EN.symm b))) := by
  constructor
  · rintro ⟨h,k⟩
    constructor
    · intro a b
      rw [h,EN.apply_symm_apply, EN.apply_symm_apply]
    · intro a b
      rw [k,EN.apply_symm_apply, EN.apply_symm_apply]
  · rintro ⟨h,k⟩
    constructor
    · intro x y
      rw [h,EN.symm_apply_apply,EN.symm_apply_apply]
    · intro x y
      rw [k,EN.symm_apply_apply,EN.symm_apply_apply]

/-- R01077 lines 10–11, only on the ordinary real arithmetic reading. -/
theorem real_arithmetic_dichotomy (EN : ℝ → ℝ)
    (add : ∀ x y, EN x + EN y = EN (x+y))
    (mul : ∀ x y, EN x * EN y = EN (x*y)) :
    (∀ x, EN x = 0) ∨ (∀ x, EN x = x) := by
  by_cases h : EN 1 = 0
  · left
    intro x
    simpa [h] using (mul x 1).symm
  · right
    have hone : EN 1 = 1 := by
      apply mul_left_cancel₀ h
      simpa only [mul_one] using mul 1 1
    have hzero : EN 0 = 0 := by
      have t := add 0 0
      rw [zero_add] at t
      linarith
    let F : ℝ →+* ℝ :=
      { toFun := EN, map_one' := hone, map_zero' := hzero,
        map_add' := fun x y => (add x y).symm, map_mul' := fun x y => (mul x y).symm }
    exact fun x => Real.ringHom_apply F x

theorem difference_law (EN : ℝ → ℝ)
    (add : ∀ x y, EN x + EN y = EN (x+y)) (x y : ℝ) :
    EN x - EN y = EN (x-y) := by
  have h := add (x-y) y
  rw [sub_add_cancel] at h
  linarith

/-- R02160 line 35. The polynomial itself is distinct from its empirical fit. -/
theorem displayed_quadratic (x : ℝ) :
    0.865 ≤ 0.0002*x^2 - 0.01*x + 0.99 ∧
    (0.0002*x^2 - 0.01*x + 0.99 = 0.865 ↔ x = 25) := by
  have he : 0.0002*x^2 - 0.01*x + 0.99 = 0.865 + 0.0002*(x-25)^2 := by ring
  rw [he]
  refine ⟨by nlinarith [sq_nonneg (x-25)], ?_⟩
  constructor
  · intro h
    have hz : (x-25)^2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  · intro h
    rw [h]
    norm_num

end OriginalArithmetic
end
end

/-!
R02050. A diagnostic of the four numerical rates in the source, using
r = a exp(k t) and a single shared real parameter t. This is narrower
than the general projected intersections of points on different turns.
R02722 and R02735. The last two theorems are conditional on the recorded
differential laws. No energies or entropy dynamics are postulated here.
-/
@[expose] public section
noncomputable section
namespace OriginalSpirals

def radius (a k t : ℝ) := a * Real.exp (k*t)

theorem equal_radius_iff (a b k m t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    radius a k t = radius b m t ↔
      Real.log a + k*t = Real.log b + m*t := by
  unfold radius
  have H : ∀ x y : ℝ, 0 < x → 0 < y → (x = y ↔ Real.log x = Real.log y) := by
    intro x y hx hy
    exact ⟨congrArg Real.log, fun he => by
      simpa [Real.exp_log hx,Real.exp_log hy] using congrArg Real.exp he⟩
  rw [H _ _ (mul_pos ha (Real.exp_pos _)) (mul_pos hb (Real.exp_pos _)),
    Real.log_mul ha.ne' (Real.exp_pos _).ne',Real.log_mul hb.ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp]

theorem four_at_one_parameter (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (t : ℝ) :
    (radius a 0.5 t = radius b 0.75 t ∧
     radius b 0.75 t = radius c 1.0 t ∧
     radius c 1.0 t = radius d 1.25 t) ↔
    (t = 4*(Real.log a - Real.log b) ∧
     Real.log a - Real.log b = Real.log b - Real.log c ∧
     Real.log b - Real.log c = Real.log c - Real.log d) := by
  rw [equal_radius_iff _ _ _ _ _ ha hb,equal_radius_iff _ _ _ _ _ hb hc,
      equal_radius_iff _ _ _ _ _ hc hd]
  constructor <;> rintro ⟨h,k,q⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem four_intersection_criterion (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    (∃! t : ℝ, radius a 0.5 t = radius b 0.75 t ∧
     radius b 0.75 t = radius c 1.0 t ∧
     radius c 1.0 t = radius d 1.25 t) ↔
    (a*c = b*b ∧ b*d = c*c) := by
  have eq : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
      (x*z = y*y ↔ Real.log x - Real.log y = Real.log y - Real.log z) := by
    intro x y z hx hy hz
    have he : (x*z = y*y) ↔ Real.log (x*z) = Real.log (y*y) :=
      ⟨congrArg Real.log, fun h => by
        simpa [Real.exp_log (mul_pos hx hz),Real.exp_log (mul_pos hy hy)] using congrArg Real.exp h⟩
    rw [he, Real.log_mul hx.ne' hz.ne', Real.log_mul hy.ne' hy.ne']
    constructor <;> intro h <;> linarith
  rw [eq a b c ha hb hc, eq b c d hb hc hd]
  simp only [ExistsUnique, four_at_one_parameter a b c d ha hb hc hd]
  constructor
  · rintro ⟨t,⟨_,p,q⟩,_⟩
    exact ⟨p,q⟩
  · rintro ⟨p,q⟩
    exact ⟨_,⟨rfl,p,q⟩,fun _ h => h.1⟩

theorem first_law_consequence (E W : ℝ → ℝ) (he : Differentiable ℝ E)
    (hw : Differentiable ℝ W) (law : ∀ t, deriv E t = deriv W t) (s t : ℝ) :
    E t - W t = E s - W s := by
  have hd (x : ℝ) : HasDerivAt (fun u => E u - W u) 0 x := by
    simpa only [law x,sub_self] using! (he x).hasDerivAt.sub (hw x).hasDerivAt
  apply is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := fun u => E u - W u)
    (fun x => (hd x).differentiableAt)
  intro x
  rw [(hd x).hasFDerivAt.fderiv]
  ext
  simp

theorem second_law_consequence (S : ℝ → ℝ) (hs : Differentiable ℝ S)
    (law : ∀ t, 0 ≤ deriv S t) : Monotone S :=
  monotone_of_deriv_nonneg hs law

end OriginalSpirals
end
end

@[expose] public section
noncomputable section
namespace Elastic.FurtherReadings

/-- October 7, R00850. The identity and the stated equivalence relation
are enough for the condition to hold exactly when every pair is related. -/
theorem all_products_equivalent {G : Type*} (op : G → G → G) (e : G)
    (rightId : ∀ a, op a e = a) (rel : G → G → Prop) (eqv : Equivalence rel) :
    (∀ a b, rel (op a b) e) ↔ ∀ x y, rel x y := by
  constructor
  · intro h x y
    have toId (a : G) : rel a e := by simpa only [rightId] using h a e
    exact eqv.trans (toId x) (eqv.symm (toId y))
  · exact fun h a b => h (op a b) e

/-- October 7, R00850. The notation ± does not uniquely select a real
number at an input where the variation is nonzero. -/
theorem branches_agree (δ ω : ℝ) : δ + ω = δ - ω ↔ ω = 0 := by
  constructor <;> intro h <;> linarith

/-- December 15, R02037. Every finite initial observation can be
retained and the very next value can violate the recurrence. -/
theorem unobserved_successor (n : ℕ) (f : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, (∀ i ≤ n+1, g i = f i) ∧ g (n+2) ≠ g (n+1) + g n := by
  let g := fun i => if i ≤ n+1 then f i else f (n+1) + f n + 1
  refine ⟨g, fun i hi => ite_eq_left hi, ?_⟩
  dsimp only [g]
  rw [ite_eq_right (by omega), ite_eq_left (le_refl _), ite_eq_left (by omega)]
  omega

/-- December 15, R02039. Hold the parameter fixed and use exactly
the stated recurrence. The same first two values force every value. -/
theorem parameter_independent (F : ℕ → ℝ → ℝ)
    (recurrence : ∀ n d, F (n+2) d = F (n+1) d + F n d)
    (d e : ℝ) (h₀ : F 0 d = F 0 e) (h₁ : F 1 d = F 1 e) :
    ∀ n, F n d = F n e := by
  have pair (n : ℕ) : F n d = F n e ∧ F (n+1) d = F (n+1) e := by
    induction n with
    | zero => exact ⟨h₀,h₁⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [recurrence, recurrence n e, ih.1, ih.2]
  exact fun n => (pair n).1

/-- June 11, R06498. The constant is permitted to depend on both
indices. The test is confined to the scalar inequality. -/
theorem pointwise_bound {M : Type*} (C : M → ℕ → ℝ) (m : M) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ C m n ≤ c := by
  exact ⟨max 1 (C m n), lt_of_lt_of_le zero_lt_one (le_max_left _ _), le_max_right _ _⟩

/-- August 16, R07895. An additive constant has no effect on the
gradient equation. This checks only its one-dimensional implication. -/
theorem free_offset (C : ℝ → ℝ) (d x k t : ℝ) (h : HasDerivAt C d x) :
    ∃ ρ : ℝ → ℝ, HasDerivAt ρ (k*d) x ∧ ρ x = t := by
  exact ⟨fun y => k*C y + (t-k*C x), (h.const_mul k).add_const _, by dsimp; ring⟩

end Elastic.FurtherReadings
end
end

@[expose] public section
noncomputable section
namespace Elastic.TheChart

/-- R08781, line 14. The scalar expression before binary rounding. -/
def en (x ε : ℝ) := x * (1 + ε * Real.sin (x / 10))

/-- R08781, line 22. The input to the base-two logarithm. -/
def blue (n : ℕ) (ε : ℝ) := en n ε * (n:ℝ)^2

theorem zeroSetting (n : ℕ) : blue n 0 = (n:ℝ)^3 := by
  unfold blue en
  ring

private theorem piLower : 3 ≤ Real.pi := by
  have h := Real.sin_le (show (0:ℝ) ≤ Real.pi / 6 by positivity)
  rw [Real.sin_pi_div_six] at h
  linarith

theorem phase (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20) :
    0 < Real.sin ((n:ℝ) / 10) := by
  have hlo : (1:ℝ) ≤ n := by exact_mod_cast h
  have hhi : (n:ℝ) ≤ 20 := by exact_mod_cast hh
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [piLower])

theorem envelope (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    (n:ℝ)^3 ≤ blue n ε ∧ blue n ε ≤ 2 * (n:ℝ)^3 := by
  have hs := phase n h hh
  have h0 : 0 ≤ ε * Real.sin ((n:ℝ) / 10) := mul_nonneg hε hs.le
  have h1 := (mul_le_of_le_one_right hε (Real.sin_le_one ((n:ℝ)/10))).trans hε'
  have hc : 0 ≤ (n:ℝ)^3 := by positivity
  unfold blue en
  constructor <;> linarith [mul_le_mul_of_nonneg_left h0 hc, mul_le_mul_of_nonneg_left h1 hc]

theorem strictlyRises (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20) :
    StrictMono (blue n) := by
  intro a b hab
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  unfold blue en
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (add_lt_add_right (mul_lt_mul_of_pos_right hab (phase n h hh)) _) hn) (by positivity)

theorem logarithmicBand (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    Real.log ((n:ℝ)^3) / Real.log 2 ≤ Real.log (blue n ε) / Real.log 2 ∧
    Real.log (blue n ε) / Real.log 2 ≤ Real.log ((n:ℝ)^3) / Real.log 2 + 1 := by
  obtain ⟨hl, hu⟩ := envelope n h hh ε hε hε'
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc : (0:ℝ) < (n:ℝ)^3 := by positivity
  have he := Real.log_le_log hc hl
  have hf := Real.log_le_log (hc.trans_le hl) hu
  rw [Real.log_mul (by norm_num) hc.ne'] at hf
  have hp := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨div_le_div_of_nonneg_right he hp.le, ?_⟩
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith

theorem smallIndices (n : ℕ) (h : 2 ≤ n) (hh : n ≤ 9)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    (2:ℝ)^n < blue n ε := by
  apply lt_of_lt_of_le _ (envelope n (by omega) (by omega) ε hε hε').1
  interval_cases n <;> norm_num

theorem outerIndices (n : ℕ) (h : n = 1 ∨ 12 ≤ n) (hh : n ≤ 20)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    blue n ε < (2:ℝ)^n := by
  rcases h with h|h
  · subst n
    have hs := Real.sin_le (show (0:ℝ) ≤ 1/10 by norm_num)
    have hk := mul_le_of_le_one_left (phase 1 (by decide) (by decide)).le hε'
    norm_num [blue, en] at hk ⊢
    linarith
  apply lt_of_le_of_lt (envelope n (by omega) hh ε hε hε').2
  interval_cases n <;> norm_num

theorem switchingIndices (n : ℕ) (h : n = 10 ∨ n = 11) :
    blue n 0 < (2:ℝ)^n ∧ (2:ℝ)^n < blue n 1 := by
  have hs := Real.sin_ge_sub_cube (show (0:ℝ) ≤ (n:ℝ)/10 by positivity)
  rw [zeroSetting]
  rcases h with rfl|rfl <;> norm_num [blue,en] at hs ⊢ <;> linarith

/-- A continuous slider is a separate real-valued interpretation. The code
sets a step of 0.01, so no interior value is claimed to be a selectable tick. -/
theorem realEquality (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20) :
    (∃ ε ∈ Set.Icc (0:ℝ) 1, blue n ε = (2:ℝ)^n) ↔ n = 10 ∨ n = 11 := by
  constructor
  · rintro ⟨ε, ⟨h0,h1⟩,he⟩
    by_contra hn
    by_cases hb : 2 ≤ n ∧ n ≤ 9
    · exact (smallIndices n hb.1 hb.2 ε h0 h1).ne he.symm
    exact (outerIndices n (by omega) hh ε h0 h1).ne he
  · intro ht
    obtain ⟨a,b⟩ := switchingIndices n ht
    have hc : Continuous (blue n) := by unfold blue en; fun_prop
    exact intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn ⟨a.le,b.le⟩

private theorem sinEleven :
    0.885 < Real.sin (11/10) ∧ Real.sin (11/10) < 0.897 := by
  have hs := Real.sin_bound (show |(11:ℝ)/20| ≤ 1 by norm_num)
  rw [abs_le, abs_of_pos (by norm_num : (0:ℝ)<11/20)] at hs
  have hs1 : 0.521 < Real.sin (11/20) := by linarith
  have hs2 : Real.sin (11/20) < 0.523 := by linarith
  have hc := Real.one_sub_sq_div_two_le_cos (x:=(11:ℝ)/20)
  have hc1 : 0.85 < Real.cos (11/20) := by
    nlinarith [Real.sin_sq_add_cos_sq (11/20)]
  have hc2 : Real.cos (11/20) < 0.855 := by
    nlinarith [Real.sin_sq_add_cos_sq (11/20)]
  rw [show (11:ℝ)/10 = 2*(11/20) by norm_num, Real.sin_two_mul]
  constructor
  · linarith [mul_lt_mul_of_pos_left hs1 (show 0 < Real.cos (11/20) by linarith)]
  · linarith [mul_lt_mul_of_pos_left hs2 (show 0 < Real.cos (11/20) by linarith)]

/-- Exact adjacent ticks of the stated 0.01 grid where the order reverses. -/
theorem stepCrossing :
    blue 10 0.02 < (2:ℝ)^10 ∧ (2:ℝ)^10 < blue 10 0.03 ∧
    blue 11 0.60 < (2:ℝ)^11 ∧ (2:ℝ)^11 < blue 11 0.61 := by
  have h := Real.sin_ge_sub_cube (show (0:ℝ) ≤ 1 by norm_num)
  obtain ⟨hl,hh⟩ := sinEleven
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num [blue,en] <;> linarith [Real.sin_le_one 1]

theorem noGridEquality (n i : ℕ) (hn : 1 ≤ n) (hu : n ≤ 20) (hi : i ≤ 100) :
    blue n ((i:ℝ)/100) ≠ (2:ℝ)^n := by
  intro he
  have h : (i:ℝ) ≤ 100 := by exact_mod_cast hi
  have hm := strictlyRises n hn hu
  obtain ⟨a,b,c,d⟩ := stepCrossing
  have hh : n = 10 ∨ n = 11 :=
    (realEquality n hn hu).mp ⟨_, ⟨by positivity,by linarith⟩, he⟩
  rcases hh with rfl|rfl
  · by_cases j : i ≤ 2
    · have hj : (i:ℝ) ≤ 2 := by exact_mod_cast j
      exact ((hm.monotone (show (i:ℝ)/100 ≤ 0.02 by linarith)).trans_lt a).ne he
    · have hj : (3:ℝ) ≤ i := by exact_mod_cast (show 3 ≤ i by omega)
      exact (b.trans_le (hm.monotone (show 0.03 ≤ (i:ℝ)/100 by linarith))).ne he.symm
  · by_cases j : i ≤ 60
    · have hj : (i:ℝ) ≤ 60 := by exact_mod_cast j
      exact ((hm.monotone (show (i:ℝ)/100 ≤ 0.60 by linarith)).trans_lt c).ne he
    · have hj : (61:ℝ) ≤ i := by exact_mod_cast (show 61 ≤ i by omega)
      exact (d.trans_le (hm.monotone (show 0.61 ≤ (i:ℝ)/100 by linarith))).ne he.symm

/-- R06756. What the stated critical exponent fixes for positive ε. -/
theorem doubling (ε : ℝ) (h : 0 < ε) :
    (1+ε) ^ (1 / (Real.log (1+ε) / Real.log 2)) = (2:ℝ) := by
  have hp := Real.log_pos (show 1 < 1+ε by linarith)
  rw [Real.rpow_def_of_pos (by positivity), one_div, inv_div, mul_div_cancel₀ _ hp.ne',
    Real.exp_log (by norm_num)]

end Elastic.TheChart
end
end

@[expose] public section
noncomputable section
namespace Elastic.SpiralTable

/-- R10197, ten-term series. The input t k stands for the trace of the kth power. -/
def loggedSum (t : ℕ → ℝ) (z : ℝ) :=
  -(∑ j ∈ Finset.range 10, z^(j+1) / ((j:ℝ)+1) * t (j+1))

/-- A consistency condition under the stated additional nonnegativity test. -/
theorem growth (t : ℕ → ℝ) (hn : ∀ k, 1 ≤ k → k ≤ 10 → 0 ≤ t k) :
    loggedSum t 0.3 ≤ (3/2) * loggedSum t 0.2 := by
  unfold loggedSum
  rw [mul_neg, neg_le_neg_iff, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hk := hn (j+1) (by omega) (Nat.lt_succ_iff.mp (by
    have h := Finset.mem_range.mp hj
    omega))
  rw [← mul_assoc, ← mul_div_assoc]
  apply mul_le_mul_of_nonneg_right _ hk
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.2) (by norm_num : (0.2:ℝ) ≤ 0.3) j
  rw [pow_succ,pow_succ]
  linarith

/-- Rounded to six decimal places. A common pair of evaluations in these
rounding intervals is incompatible with nonnegative trace powers. -/
theorem printedPairs (t : ℕ → ℝ) (hn : ∀ k, 1 ≤ k → k ≤ 10 → 0 ≤ t k)
    (u v : ℝ)
    (hp : (u = -5.106770 ∧ v = -5.781457) ∨
          (u = -5.109598 ∧ v = -5.784758) ∨
          (u = -5.114925 ∧ v = -5.790732)) :
    ¬ (|loggedSum t 0.2 - u| ≤ 0.0000005 ∧ |loggedSum t 0.3 - v| ≤ 0.0000005) := by
  rw [abs_le,abs_le]
  rintro ⟨hu,hv⟩
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith [growth t hn]

theorem reportedErrors :
    (3.2:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (6.6:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (4.5:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (8.9:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (8.1:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (9.3:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) := by norm_num

theorem rmsOrder :
    (17.95:ℝ) < 18.92 ∧ (18.92:ℝ) < 20.63 ∧
    (17.74:ℝ) < 18.67 ∧ (18.67:ℝ) < 20.28 ∧
    (17.41:ℝ) < 18.31 ∧ (18.31:ℝ) < 19.90 := by norm_num

theorem colourRange (r lo hi : ℝ) (hl : lo ≤ r) (hh : r ≤ hi) (hne : lo < hi) :
    0 ≤ (r-lo)/(hi-lo) ∧ (r-lo)/(hi-lo) ≤ 1 := by
  exact ⟨div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hne.le),
    (div_le_one (sub_pos.mpr hne)).mpr (by linarith)⟩

end Elastic.SpiralTable
end
end
