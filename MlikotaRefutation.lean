/- Copyright 2026 Han Wu. Released under the Apache License, Version 2.0.

   Two counterexamples to Gaussian autoregression identification.
   The two imported time series definition files are unchanged from PR 7949
   (bocowgill/formal-conjectures, e84642d13908c660fbd3993f565e472d65335dce).
   The original open declarations are deliberately excluded.
   See the final section for the two negations and the exact type checks.
-/

module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import FormalConjecturesForMathlib.Probability.TimeSeries.SampledAutoregression
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Peel
public import Mathlib.Tactic.Abel

@[expose] public section

set_option maxHeartbeats 1500000

/- Bounds -/
/- A first-order enclosure on a four-dimensional cube. All data are integers. -/
noncomputable section Bounds
namespace Cube
abbrev V := Fin 4 → ℝ
structure J where
  c : ℤ
  a : ℤ
  b : ℤ
  d : ℤ
  h : ℤ
  e : ℤ

namespace J
def size (j : J) : ℤ := |j.a| + |j.b| + |j.d| + |j.h| + j.e
def lin (j : J) (x : V) : ℝ := j.a*x 0 + j.b*x 1 + j.d*x 2 + j.h*x 3
def const (n : ℤ) : J := ⟨n,0,0,0,0,0⟩
def add (i j : J) : J :=
  ⟨i.c+j.c,i.a+j.a,i.b+j.b,i.d+j.d,i.h+j.h,i.e+j.e⟩
def neg (i : J) : J := ⟨-i.c,-i.a,-i.b,-i.d,-i.h,i.e⟩
def mul (i j : J) : J :=
  ⟨i.c*j.c,i.c*j.a+j.c*i.a,i.c*j.b+j.c*i.b,i.c*j.d+j.c*i.d,i.c*j.h+j.c*i.h,
    |i.c| * j.e+|j.c| * i.e+2*i.size*j.size⟩

structure Good (j : J) (f : V → ℝ) : Prop where
  nn : 0 ≤ j.e
  val0 : f 0 = j.c
  err : ∀ x y : V, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    |f x - f y - j.lin (x-y)| ≤ j.e * ‖x-y‖

variable {i j : J} {f g : V → ℝ}
theorem Good.sz (u : Good i f) : 0 ≤ i.size := by
  unfold size
  have := u.nn
  positivity

theorem Good.lip (u : Good i f) (x y : V) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |f x - f y| ≤ i.size * ‖x-y‖ := by
  have h (a : ℤ) (k : Fin 4) : |(a:ℝ)*(x-y) k| ≤ |(a:ℝ)| * ‖x-y‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm (x-y) k) (abs_nonneg _)
  have r := u.err x y hx hy
  have p := abs_add_le (f x-f y-i.lin (x-y)) (i.lin (x-y))
  rw [sub_add_cancel] at p
  have linbd : |i.lin (x-y)| ≤
      |(i.a:ℝ)| * ‖x-y‖ + |(i.b:ℝ)| * ‖x-y‖ + |(i.d:ℝ)| * ‖x-y‖ + |(i.h:ℝ)| * ‖x-y‖ :=
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (h i.a 0) (h i.b 1))) (h i.d 2))) (h i.h 3)))
  refine p.trans ((add_le_add r linbd).trans_eq ?_)
  simp only [size, Int.cast_add, Int.cast_abs]
  ring

theorem Good.at0 (u : Good i f) (x : V) (hx : ‖x‖ ≤ 1) : |f x - i.c| ≤ (i.size:ℝ) := by
  have v := u.lip x 0 hx (by simp)
  rw [u.val0, sub_zero] at v
  exact v.trans (mul_le_of_le_one_right (by exact_mod_cast u.sz) hx)

theorem constant (n : ℤ) : Good (const n) (fun _ => n) := by
  constructor <;> simp [const,lin]

theorem affine (c a b d h : ℤ) : Good ⟨c,a,b,d,h,0⟩
    (fun x => (c:ℝ) + (a*x 0 + b*x 1 + d*x 2 + h*x 3)) := by
  constructor
  · exact le_rfl
  · simp
  · intro x y _ _
    simp only [lin, Pi.sub_apply, Int.cast_zero, zero_mul, abs_nonpos_iff]
    ring

theorem Good.add (u : Good i f) (v : Good j g) : Good (i.add j) (fun x => f x + g x) := by
  constructor
  · exact add_nonneg u.nn v.nn
  · simp [J.add,u.val0,v.val0]
  · intro x y hx hy
    rw [show f x + g x - (f y + g y) - (i.add j).lin (x-y) =
        (f x-f y-i.lin (x-y)) + (g x-g y-j.lin (x-y)) by simp only [J.add,lin,Int.cast_add];ring]
    exact (abs_add_le _ _).trans ((add_le_add (u.err x y hx hy)
      (v.err x y hx hy)).trans_eq (by simp [J.add,add_mul]))

theorem Good.neg (u : Good i f) : Good i.neg (fun x => -f x) := by
  constructor
  · exact u.nn
  · simp [J.neg,u.val0]
  · intro x y hx hy
    rw [show -f x - -f y - i.neg.lin (x-y) = -(f x-f y-i.lin (x-y)) by
      simp only [J.neg,lin,Int.cast_neg];ring,abs_neg]
    exact u.err x y hx hy

theorem Good.mul (u : Good i f) (v : Good j g) : Good (i.mul j) (fun x => f x * g x) := by
  constructor
  · have := u.nn
    have := v.nn
    have := u.sz
    have := v.sz
    unfold J.mul
    dsimp
    positivity
  · simp [J.mul,u.val0,v.val0]
  · intro x y hx hy
    rw [show f x * g x - f y * g y - (i.mul j).lin (x-y) =
         ((i.c:ℝ)*(g x-g y-j.lin (x-y)) + (j.c:ℝ)*(f x-f y-i.lin (x-y))) +
         ((f x-f y)*(g x-j.c) + (f y-i.c)*(g x-g y)) by
          simp only [J.mul,lin,Int.cast_add,Int.cast_mul];ring]
    have m1 := mul_le_mul_of_nonneg_left (v.err x y hx hy) (abs_nonneg (i.c:ℝ))
    have m2 := mul_le_mul_of_nonneg_left (u.err x y hx hy) (abs_nonneg (j.c:ℝ))
    have m3 := mul_le_mul (u.lip x y hx hy) (v.at0 x hx)
      (abs_nonneg _) ((abs_nonneg _).trans (u.lip x y hx hy))
    have m4 := mul_le_mul (u.at0 y hy) (v.lip x y hx hy)
      (abs_nonneg _) ((abs_nonneg _).trans (u.at0 y hy))
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans ?_
    simp only [abs_mul]
    exact (add_le_add (add_le_add m1 m2) (add_le_add m3 m4)).trans_eq (by
      simp only [J.mul,Int.cast_mul,Int.cast_add,Int.cast_abs,Int.cast_ofNat];ring)
end J
end Cube
end Bounds

/- Fixed -/
noncomputable section Fixed
namespace Cube
structure Box where
  j : J
  f : V → ℝ
  good : j.Good f
namespace Box
def const (n : ℤ) : Box := ⟨J.const n, _, J.constant n⟩
def affine (w a b c d : ℤ) : Box := ⟨_,_,J.affine w a b c d⟩
instance : Add Box := ⟨fun u v => ⟨_,_,u.good.add v.good⟩⟩
instance : Neg Box := ⟨fun u => ⟨_,_,u.good.neg⟩⟩
instance : Mul Box := ⟨fun u v => ⟨_,_,u.good.mul v.good⟩⟩
@[simp] lemma add_f (u v : Box) (x : V) : (u+v).f x = u.f x+v.f x := rfl
@[simp] lemma mul_f (u v : Box) (x : V) : (u*v).f x = u.f x*v.f x := rfl
@[simp] lemma neg_f (u : Box) (x : V) : (-u).f x = -u.f x := rfl
@[simp] lemma const_f (n : ℤ) (x : V) : (const n).f x = n := rfl

def coord (i : Fin 4) := affine 0 (if i=0 then 1 else 0) (if i=1 then 1 else 0)
  (if i=2 then 1 else 0) (if i=3 then 1 else 0)

@[simp] lemma coord_f (i : Fin 4) (x : V) : (coord i).f x = x i := by
  fin_cases i <;> simp [coord,affine,Fin.ext_iff]

def check (R : ℤ) (B : Box) : Prop := 2 * (|B.j.c| + B.j.size) < R
instance (R : ℤ) (B : Box) : Decidable (check R B) := inferInstanceAs
  (Decidable (2 * (|B.j.c| + B.j.size) < R))

theorem exists_zero (P : Fin 4 → Box) (R : ℤ) (hr : 0 < R)
    (h : ∀ i, check R (const R * coord i + -P i)) :
    ∃ x : V, ‖x‖ ≤ 1 ∧ ∀ i, (P i).f x = 0 := by
  let B := fun i => const R * coord i + -P i
  let T : V → V := fun x i => (B i).f x / R
  let s : Set V := Metric.closedBall 0 1
  have hR : 0 < (R:ℝ) := by exact_mod_cast hr
  have sm (i : Fin 4) : 2 * (|((B i).j.c:ℝ)| + (B i).j.size) < (R:ℝ) := by
    have v : 2 * (|(B i).j.c| + (B i).j.size) < R := h i
    exact_mod_cast v
  have hx {x : V} (h : x ∈ s) : ‖x‖ ≤ 1 := by simpa [s] using h
  have hm : Set.MapsTo T s s := by
    intro x h
    rw [show s = Metric.closedBall (0:V) 1 from rfl,Metric.mem_closedBall,dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    change ‖(B i).f x / (R:ℝ)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hR,div_le_iff₀ hR,one_mul]
    have w := abs_add_le ((B i).f x - (B i).j.c) ((B i).j.c:ℝ)
    rw [sub_add_cancel] at w
    linarith [(B i).good.at0 x (hx h),sm i]
  have hc : ContractingWith (⟨1/2,by norm_num⟩ : NNReal) (hm.restrict T s s) := by
    refine ⟨by change (1:ℝ)/2 < 1; norm_num, lipschitzWith_iff_dist_le_mul.2 ?_⟩
    intro x y
    change dist (T x.val) (T y.val) ≤ (1:ℝ)/2 * dist x.val y.val
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    rw [Real.dist_eq,dist_eq_norm]
    unfold T
    rw [← sub_div,abs_div,abs_of_pos hR,div_le_iff₀ hR]
    refine ((B i).good.lip _ _ (hx x.property) (hx y.property)).trans ?_
    have w : ((B i).j.size:ℝ) ≤ 1/2 * R := by linarith [sm i,abs_nonneg ((B i).j.c:ℝ)]
    exact (mul_le_mul_of_nonneg_right w (norm_nonneg _)).trans_eq (by ring)
  obtain ⟨x,hs,ht,_⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hm hc (show (0:V) ∈ s by simp [s]) (edist_ne_top _ _)
  refine ⟨x,hx hs, fun i => ?_⟩
  have eq : (B i).f x / (R:ℝ) = x i := congrFun ht i
  rw [div_eq_iff hR.ne'] at eq
  simp only [B,add_f,mul_f,coord_f,const_f,neg_f] at eq
  linarith
end Box
end Cube
end Fixed

/- Certificate -/
noncomputable section Certificate
set_option maxRecDepth 5000
set_option maxHeartbeats 8000000
namespace Cube
open Box

def S : ℤ := 10 ^ 36
def R : ℤ := 10 ^ 9 * ((3 * S * S)^4 * S^2)^2
def quad (a l : Box) : ℕ → Box
  | 0 => const (3*S*S)
  | 1 => const (-3*S) * a
  | _ => l
def tailQ (r : ℤ) : ℕ → Box
  | 0 => const (S*S)
  | 1 => const (r*S)
  | _ => const (r*r)

def mul22 (x y : ℕ → Box) : ℕ → Box
  | 0 => x 0 * y 0
  | 1 => x 0 * y 1 + x 1 * y 0
  | 2 => x 0 * y 2 + x 1 * y 1 + x 2 * y 0
  | 3 => x 1 * y 2 + x 2 * y 1
  | _ => x 2 * y 2
def mul42 (x y : ℕ → Box) : ℕ → Box
  | 0 => x 0 * y 0
  | 1 => x 0 * y 1 + x 1 * y 0
  | 2 => x 0 * y 2 + x 1 * y 1 + x 2 * y 0
  | 3 => x 1 * y 2 + x 2 * y 1 + x 3 * y 0
  | 4 => x 2 * y 2 + x 3 * y 1 + x 4 * y 0
  | 5 => x 3 * y 2 + x 4 * y 1
  | _ => x 4 * y 2
def mul46 (x y : ℕ → Box) : ℕ → Box
  | 0 => x 0 * y 0
  | 1 => x 0 * y 1 + x 1 * y 0
  | 2 => x 0 * y 2 + x 1 * y 1 + x 2 * y 0
  | 3 => x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0
  | 4 => x 0 * y 4 + x 1 * y 3 + x 2 * y 2 + x 3 * y 1 + x 4 * y 0
  | 5 => x 0 * y 5 + x 1 * y 4 + x 2 * y 3 + x 3 * y 2 + x 4 * y 1
  | 6 => x 0 * y 6 + x 1 * y 5 + x 2 * y 4 + x 3 * y 3 + x 4 * y 2
  | 7 => x 1 * y 6 + x 2 * y 5 + x 3 * y 4 + x 4 * y 3
  | 8 => x 2 * y 6 + x 3 * y 5 + x 4 * y 4
  | 9 => x 3 * y 6 + x 4 * y 5
  | _ => x 4 * y 6
def gram (x : ℕ → Box) : ℕ → Box
  | 0 => x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5 + x 6 * x 6 + x 7 * x 7 + x 8 * x 8 + x 9 * x 9 + x 10 * x 10
  | 1 => x 0 * x 3 + x 1 * x 4 + x 2 * x 5 + x 3 * x 6 + x 4 * x 7 + x 5 * x 8 + x 6 * x 9 + x 7 * x 10
  | 2 => x 0 * x 6 + x 1 * x 7 + x 2 * x 8 + x 3 * x 9 + x 4 * x 10
  | _ => x 0 * x 9 + x 1 * x 10

structure Data where
  a : ℤ
  r : ℤ
  b : Box
  c : Box
  d : Box
  t : Box
def Data.eqn (z : Data) (i : Fin 4) : Box :=
  let a := const z.a
  let b := z.b
  let c := z.c
  let d := z.d
  let l := a*a+a*b+b*b
  let m := c*c+c*d+d*d
  let fac := fun u v => mul22 (quad u l) (quad v m)
  let h := mul42 (fac (-(a+b)) (-(c+d))) (tailQ z.r)
  let u := mul46 (fac b d) h
  let v := mul46 (fac a c) h
  const S * gram u i.val + -(z.t * gram v i.val)

def stock : Data where
  a := 113160000000000000000000000000000000
  r := 247370000000000000000000000000000000
  b := affine (234869381342379657124802231772001436) (-128392872) (-627338760) (-32198385260) (5301074437393)
  c := affine (-152466126654038113667280660623923949) (-3957224041) (-13241418777) (-123418018279) (52093768435755)
  d := affine (-990493856067938028209415142792115496) (-3958029171) (-17067279859) (-45613012597) (29685407521259)
  t := affine (884785033784723562769813020400867722) (-2659061241) (-8783432925) (-45267173692) (16569774968247)

theorem stock_check (i : Fin 4) : check R (const R * coord i + -stock.eqn i) := by
  fin_cases i <;> decide +kernel

theorem stock_root : ∃ x : V, ‖x‖ ≤ 1 ∧ ∀ i, (stock.eqn i).f x = 0 :=
  exists_zero _ R (by decide +kernel) stock_check

def flow : Data where
  a := 189200000000000000000000000000000000
  r := 1000000000000000000000000000000000000
  b := affine (588779433380620322429205190009065083) (265068058) (42993219) (-1454472814) (-13067019097)
  c := affine (223775547336306975962186623403238208) (-376058245) (26083987) (590709359) (35395002288)
  d := affine (-1428765858628397308040067565932326517) (-2457221332) (-1060154675) (9263027092) (169274259873)
  t := affine (1700728184877630932248084666924086784) (-2881311901) (-871944122) (8694080374) (177685262893)

theorem flow_check (i : Fin 4) : check R (const R * coord i + -flow.eqn i) := by
  fin_cases i <;> decide +kernel

theorem flow_root : ∃ x : V, ‖x‖ ≤ 1 ∧ ∀ i, (flow.eqn i).f x = 0 :=
  exists_zero _ R (by decide +kernel) flow_check

end Cube
end Certificate

/- RealEq -/
noncomputable section RealEq
set_option maxHeartbeats 1800000
namespace Cube
open Box
namespace AR
def mul22 (x y : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0 * y 0
  | 1 => x 0 * y 1 + x 1 * y 0
  | 2 => x 0 * y 2 + x 1 * y 1 + x 2 * y 0
  | 3 => x 1 * y 2 + x 2 * y 1
  | _ => x 2 * y 2
def mul42 (x y : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0 * y 0
  | 1 => x 0 * y 1 + x 1 * y 0
  | 2 => x 0 * y 2 + x 1 * y 1 + x 2 * y 0
  | 3 => x 1 * y 2 + x 2 * y 1 + x 3 * y 0
  | 4 => x 2 * y 2 + x 3 * y 1 + x 4 * y 0
  | 5 => x 3 * y 2 + x 4 * y 1
  | _ => x 4 * y 2
def mul46 (x y : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0 * y 0
  | 1 => x 0 * y 1 + x 1 * y 0
  | 2 => x 0 * y 2 + x 1 * y 1 + x 2 * y 0
  | 3 => x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0
  | 4 => x 0 * y 4 + x 1 * y 3 + x 2 * y 2 + x 3 * y 1 + x 4 * y 0
  | 5 => x 0 * y 5 + x 1 * y 4 + x 2 * y 3 + x 3 * y 2 + x 4 * y 1
  | 6 => x 0 * y 6 + x 1 * y 5 + x 2 * y 4 + x 3 * y 3 + x 4 * y 2
  | 7 => x 1 * y 6 + x 2 * y 5 + x 3 * y 4 + x 4 * y 3
  | 8 => x 2 * y 6 + x 3 * y 5 + x 4 * y 4
  | 9 => x 3 * y 6 + x 4 * y 5
  | _ => x 4 * y 6
def gram (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5 + x 6 * x 6 + x 7 * x 7 + x 8 * x 8 + x 9 * x 9 + x 10 * x 10
  | 1 => x 0 * x 3 + x 1 * x 4 + x 2 * x 5 + x 3 * x 6 + x 4 * x 7 + x 5 * x 8 + x 6 * x 9 + x 7 * x 10
  | 2 => x 0 * x 6 + x 1 * x 7 + x 2 * x 8 + x 3 * x 9 + x 4 * x 10
  | _ => x 0 * x 9 + x 1 * x 10


def radius (a b : ℝ) := (a*a+a*b+b*b)/3
def q (u l : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -u
  | _ => l
def pair (u v l m : ℝ) := mul22 (q u l) (q v m)
def filt (a b c d r : ℝ) :=
  let l := radius a b
  let m := radius c d
  let h := mul42 (pair (-(a+b)) (-(c+d)) l m) (q (-r) (r*r))
  mul46 (pair b d l m) h
def Matches (a b c d r t : ℝ) : Prop :=
  ∀ i : Fin 4, gram (filt a b c d r) i.val = t * gram (filt b a d c r) i.val
def fits (x : V) (s : ℝ) (u : ℕ → Box) (v : ℕ → ℝ) :=
  ∀ i, (u i).f x = s * v i
variable {x : V} {s t : ℝ} {u w : ℕ → Box} {v y : ℕ → ℝ}

theorem fits.m22 (h : fits x s u v) (h' : fits x t w y) :
    fits x (s*t) (Cube.mul22 u w) (mul22 v y) := by
  rintro (_|_|_|_|i) <;>
    simp only [Cube.mul22,mul22,add_f,mul_f,h _,h' _] <;> ring

theorem fits.m42 (h : fits x s u v) (h' : fits x t w y) :
    fits x (s*t) (Cube.mul42 u w) (mul42 v y) := by
  rintro (_|_|_|_|_|_|i) <;>
    simp only [Cube.mul42,mul42,add_f,mul_f,h _,h' _] <;> ring

theorem fits.m46 (h : fits x s u v) (h' : fits x t w y) :
    fits x (s*t) (Cube.mul46 u w) (mul46 v y) := by
  rintro (_|_|_|_|_|_|_|_|_|_|i) <;>
    simp only [Cube.mul46,mul46,add_f,mul_f,h _,h' _] <;> ring


theorem fits.gram (h : fits x s u v) (i : ℕ) :
    (Cube.gram u i).f x = s^2 * AR.gram v i := by
  rcases i with _|_|_|i <;>
    simp only [Cube.gram,AR.gram,add_f,mul_f,h _] <;> ring
def unit (z : Box) (x : V) : ℝ := z.f x / S
theorem sp : 0 < (S:ℝ) := by exact_mod_cast (show 0 < S by decide +kernel)
theorem unit_eq (z : Box) (x : V) : z.f x = S * unit z x := by
  unfold unit
  rw [mul_div_cancel₀ _ sp.ne']
def len (a b : Box) := a*a+a*b+b*b
def sc : ℝ := 3 * S * (S:ℝ)
theorem fits_quad (a b u : Box) (x : V) :
    fits x sc (quad u (len a b)) (q (unit u x) (radius (unit a x) (unit b x))) := by
  rintro (_|_|i) <;> simp only [quad,q,len,sc,const_f,add_f,mul_f,Int.cast_mul,Int.cast_neg,
    Int.cast_ofNat,radius,unit_eq u x,unit_eq a x,unit_eq b x] <;> ring
theorem fits_tail (r : ℤ) (x : V) :
    fits x ((S:ℝ)*S) (tailQ r) (q (-(unit (const r) x)) (unit (const r) x*unit (const r) x)) := by
  have w : (r:ℝ) = S * unit (const r) x := unit_eq (const r) x
  rintro (_|_|i) <;> simp only [tailQ,q,const_f,Int.cast_mul] <;> try rw [w]
  all_goals ring
def F (a b c d : Box) (r : ℤ) :=
  let fac := fun u v => Cube.mul22 (quad u (len a b)) (quad v (len c d))
  let h := Cube.mul42 (fac (-(a+b)) (-(c+d))) (tailQ r)
  Cube.mul46 (fac b d) h
def scale := sc*sc*(sc*sc*((S:ℝ)*S))
theorem fits_F (a b c d : Box) (r : ℤ) (x : V) :
    fits x scale (F a b c d r) (filt (unit a x) (unit b x) (unit c x) (unit d x)
      (unit (const r) x)) := by
  have un (u v : Box) : unit (-(u+v)) x = -(unit u x + unit v x) := by
    simp [unit,neg_div,add_div]
  have h := ((fits_quad a b b x).m22 (fits_quad c d d x)).m46
    (((fits_quad a b (-(a+b)) x).m22 (fits_quad c d (-(c+d)) x)).m42 (fits_tail r x))
  rw [un, un] at h
  exact h
theorem swapF (a b c d : Box) (r : ℤ) (x : V) :
    fits x scale
      (Cube.mul46 (Cube.mul22 (quad a (len a b)) (quad c (len c d)))
        (Cube.mul42 (Cube.mul22 (quad (-(a+b)) (len a b)) (quad (-(c+d)) (len c d))) (tailQ r)))
      (filt (unit b x) (unit a x) (unit d x) (unit c x) (unit (const r) x)) := by
  have un (u v : Box) : unit (-(u+v)) x = -(unit v x + unit u x) := by
    simp [unit,neg_div,add_div,add_comm]
  have h := ((fits_quad a b a x).m22 (fits_quad c d c x)).m46
    (((fits_quad a b (-(a+b)) x).m22 (fits_quad c d (-(c+d)) x)).m42 (fits_tail r x))
  have rad (u v : ℝ) : radius u v = radius v u := by unfold radius; ring
  rw [un,un,rad (unit a x),rad (unit c x)] at h
  exact h
theorem eqMatch (z : Data) (x : V) (e : ∀ i, (z.eqn i).f x = 0) :
    Matches (unit (const z.a) x) (unit z.b x) (unit z.c x) (unit z.d x)
      (unit (const z.r) x) (unit z.t x) := by
  intro i
  have h := e i
  have u := (fits_F (const z.a) z.b z.c z.d z.r x).gram i.val
  have v := (swapF (const z.a) z.b z.c z.d z.r x).gram i.val
  unfold F at u
  simp only [Data.eqn,add_f,mul_f,const_f,neg_f] at h
  unfold len at u v
  dsimp only at u
  rw [u,v,unit_eq z.t x] at h
  have w : (S:ℝ)*scale^2 ≠ 0 := by unfold scale sc; have := sp;positivity
  apply mul_left_cancel₀ w
  linarith only [h]

end AR
end Cube
end RealEq

/- Enclosures -/
noncomputable section Enclosures
namespace Cube.AR
open Box

def narrow (l : ℤ) (u : ℝ) : Prop := l < 1000*u ∧ 1000*u < l+1
theorem inside (l : ℤ) (a : Box) (x : V) (hx : ‖x‖ ≤ 1)
    (h : l*S < 1000*(a.j.c-a.j.size) ∧ 1000*(a.j.c+a.j.size) < (l+1)*S) :
    narrow l (unit a x) := by
  have v := abs_le.mp (a.good.at0 x hx)
  have w : (l:ℝ)*S < 1000*((a.j.c:ℝ)-a.j.size) ∧
      1000*((a.j.c:ℝ)+a.j.size) < (l+1)*(S:ℝ) := by exact_mod_cast h
  unfold narrow unit
  rw [← mul_div_assoc,lt_div_iff₀ sp,div_lt_iff₀ sp]
  constructor <;> linarith

def StockBox (a b c d r t : ℝ) : Prop := a=11316/100000 ∧ r=24737/100000 ∧
  narrow 234 b ∧ narrow (-153) c ∧ narrow (-991) d ∧ narrow 884 t
def FlowBox (a b c d r t : ℝ) : Prop := a=1892/10000 ∧ r=1 ∧
  narrow 588 b ∧ narrow 223 c ∧ narrow (-1429) d ∧ narrow 1700 t

theorem stock_exact : ∃ a b c d r t : ℝ, StockBox a b c d r t ∧ Matches a b c d r t := by
  obtain ⟨x,h,e⟩ := stock_root
  refine ⟨_,_,_,_,_,_,?_,eqMatch stock x e⟩
  refine ⟨?_,?_,inside _ _ _ h ?_,inside _ _ _ h ?_,inside _ _ _ h ?_,inside _ _ _ h ?_⟩
  · norm_num [unit,stock,S]
  · norm_num [unit,stock,S]
  all_goals decide +kernel

theorem flow_exact : ∃ a b c d r t : ℝ, FlowBox a b c d r t ∧ Matches a b c d r t := by
  obtain ⟨x,h,e⟩ := flow_root
  refine ⟨_,_,_,_,_,_,?_,eqMatch flow x e⟩
  refine ⟨?_,?_,inside _ _ _ h ?_,inside _ _ _ h ?_,inside _ _ _ h ?_,inside _ _ _ h ?_⟩
  · norm_num [unit,flow,S]
  · norm_num [unit,flow,S]
  all_goals decide +kernel
end Cube.AR
end Enclosures

/- Region -/
noncomputable section Region
namespace Cube.AR
def separate (a b : ℝ) := a+2*b ≠ 0 ∧ 2*a+b ≠ 0 ∧ a-b ≠ 0
structure Region (a b c d t : ℝ) : Prop where
  lo : 0 < radius a b
  ord : radius a b < radius c d
  hi : radius c d < 1
  ab : separate a b
  cd : separate c d
  pos : 0 < t
  diff : 1 ≠ t
  coef : a+c ≠ b+d

theorem Region.flip {a b c d t : ℝ} (h : Region a b c d t) : Region b a d c t := by
  have e (x y : ℝ) : radius x y = radius y x := by unfold radius; ring
  have w {x y : ℝ} (z : separate x y) : separate y x := by
    obtain ⟨h₁,h₂,h₃⟩ := z
    exact ⟨fun z => h₂ (by linarith),fun z => h₁ (by linarith),fun z => h₃ (by linarith)⟩
  refine ⟨?_,?_,?_,w h.ab,w h.cd,h.pos,h.diff,h.coef.symm⟩
  · rw [e b];exact h.lo
  · rw [e b,e d];exact h.ord
  · rw [e d];exact h.hi

theorem stock_region {a b c d r t : ℝ} (h : StockBox a b c d r t) :
    Region a b c d t ∧ 0 < r ∧ r < 1 := by
  unfold StockBox narrow at h
  obtain ⟨rfl,rfl,⟨h₁,h₂⟩,⟨h₃,h₄⟩,⟨h₅,h₆⟩,h₇,h₈⟩ := h
  norm_num at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have hB := mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)
  have hC := mul_pos (sub_pos.mpr h₃) (sub_pos.mpr h₄)
  have hD := mul_pos (sub_pos.mpr h₅) (sub_pos.mpr h₆)
  refine ⟨⟨?_,?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_⟩,by norm_num,by norm_num⟩
  · unfold radius; nlinarith [sq_nonneg b]
  · unfold radius; nlinarith [sq_nonneg (c+0.153),sq_nonneg (d+0.991),
      mul_pos_of_neg_of_neg (by linarith : c < 0) (by linarith : d < 0)]
  · unfold radius; nlinarith [sq_nonneg (c-d)]
  all_goals linarith

theorem flow_region {a b c d r t : ℝ} (h : FlowBox a b c d r t) :
    Region a b c d t := by
  unfold FlowBox narrow at h
  obtain ⟨rfl,rfl,⟨h₁,h₂⟩,⟨h₃,h₄⟩,⟨h₅,h₆⟩,h₇,h₈⟩ := h
  norm_num at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have hB := mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)
  have hC := mul_pos (sub_pos.mpr h₃) (sub_pos.mpr h₄)
  have hD := mul_pos (sub_pos.mpr h₅) (sub_pos.mpr h₆)
  refine ⟨?_,?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · unfold radius; nlinarith [sq_nonneg b]
  · unfold radius; nlinarith [sq_nonneg (c+d),sq_nonneg (d+1.429),sq_nonneg c]
  · unfold radius; nlinarith [mul_neg_of_pos_of_neg (by linarith : 0<c) (by linarith : d<0)]
  all_goals linarith
end Cube.AR
end Region

/- Roots -/
noncomputable section Roots
namespace Cube.AR
open TimeSeries.Autoregression Polynomial
open scoped ComplexConjugate NNReal

def w (u v : ℝ) : ℂ := ⟨u/2,(u+2*v)*Real.sqrt 3/6⟩
theorem norm_w (u v : ℝ) : Complex.normSq (w u v) = radius u v := by
  rw [Complex.normSq_apply]
  simp only [w,radius]
  have h : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination ((u+2*v)^2 / 36) * h

theorem im_w {u v : ℝ} (h : separate u v) : ((w u v)^3).im ≠ 0 := by
  have e : ((w u v)^3).im = (u+2*v)*(2*u+v)*(u-v)*Real.sqrt 3/18 := by
    simp only [pow_succ,pow_zero,one_mul,Complex.mul_im,Complex.mul_re,w]
    have g : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (-(u+2*v)^3*Real.sqrt 3/216)*g
  rw [e]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.1 h.2.1) h.2.2)
    (by positivity)) (by norm_num)

theorem small_w {u v : ℝ} (lo : 0 < radius u v) (hi : radius u v < 1) :
    w u v ≠ 0 ∧ ‖w u v‖ < 1 := by
  have e := norm_w u v
  constructor
  · intro z
    rw [z,Complex.normSq_zero] at e
    exact lo.ne e
  · rw [Complex.normSq_eq_norm_sq] at e
    nlinarith

def lin (z : ℂ) : Polynomial ℂ := 1-C z*X
def Q (u l : ℝ) : Polynomial ℂ := 1-C (u:ℂ)*X+C (l:ℂ)*X^2
theorem fac (u v : ℝ) : Q u (radius u v) = lin (w u v)*lin (conj (w u v)) := by
  have h : w u v + conj (w u v) = (u:ℂ) := by
    apply Complex.ext <;> simp [w]
  have e : conj (w u v)*w u v = (radius u v:ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self,norm_w]
  unfold Q lin
  rw [← h,← e,map_add,map_mul]
  ring

theorem sep4 {z y : ℂ} (hz : (z^3).im ≠ 0) (hy : (y^3).im ≠ 0)
    (h : Complex.normSq z < Complex.normSq y) :
    Function.Injective (fun i : Fin 4 => (![z,conj z,y,conj y] i)^3) := by
  have n := pow_lt_pow_left₀ h (Complex.normSq_nonneg z) (show 3 ≠ (0:ℕ) by decide)
  have eq : (z^3) ≠ conj (z^3) := fun e => hz (Complex.conj_eq_iff_im.mp e.symm)
  have eq' : (y^3) ≠ conj (y^3) := fun e => hy (Complex.conj_eq_iff_im.mp e.symm)
  have cross {a b : ℂ} (ha : Complex.normSq a = Complex.normSq z ^ 3)
      (hb : Complex.normSq b = Complex.normSq y ^ 3) : a ≠ b := by
    intro e
    rw [e,hb] at ha
    exact n.ne ha.symm
  have c₁ : z^3 ≠ y^3 := cross (by simp) (by simp)
  have c₂ : z^3 ≠ conj (y^3) := cross (by simp) (by simp)
  have c₃ : conj (z^3) ≠ y^3 := cross (by simp) (by simp)
  have c₄ : conj (z^3) ≠ conj (y^3) := cross (by simp) (by simp)
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [← map_pow,eq,eq.symm,eq',eq'.symm,c₁,c₁.symm,c₂,c₂.symm,c₃,c₃.symm,c₄,c₄.symm]

theorem stable {p : ℕ} {θ : Parameter p} (h : θ.HasDistinctPoweredRoots 3) :
    θ.IsStationary := by
  obtain ⟨roots,hf,hn,_⟩ := h
  intro z hz
  rw [hf,Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp only [eval_sub,eval_one,eval_mul,eval_C,eval_X]
  apply sub_ne_zero.mpr
  intro e
  have w := congrArg norm e
  rw [norm_one,norm_mul] at w
  have l : ‖roots i‖*‖z‖ < 1 := (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt (hn i).2
  exact l.ne w.symm
end Cube.AR
end Roots

/- Models -/
noncomputable section Models
namespace Cube.AR
open TimeSeries.Autoregression Polynomial
open scoped ComplexConjugate NNReal
variable {a b c d r t v : ℝ}
def m4 (a b c d v : ℝ) (hv : 0 < v) : Parameter 4 :=
  let l := radius a b
  let m := radius c d
  ⟨![a+c,-(l+a*c+m),a*m+c*l,-(l*m)],⟨v,hv.le⟩,hv⟩
def m5 (a b c d r v : ℝ) (hv : 0 < v) : Parameter 5 :=
  let l := radius a b
  let m := radius c d
  ⟨![r+a+c,-(l+a*c+m+r*(a+c)),a*m+c*l+r*(l+a*c+m),-(l*m+r*(a*m+c*l)),r*l*m],
    ⟨v,hv.le⟩,hv⟩

theorem m4_poly (hv : 0 < v) : (m4 a b c d v hv).polynomial =
    Q a (radius a b) * Q c (radius c d) := by
  simp [Parameter.polynomial,m4,Fin.sum_univ_succ,Q]
  ring
theorem m5_poly (hv : 0 < v) : (m5 a b c d r v hv).polynomial =
    lin (r:ℂ) * (Q a (radius a b) * Q c (radius c d)) := by
  simp [Parameter.polynomial,m5,Fin.sum_univ_succ,Q,lin]
  ring

def four (a b c d : ℝ) : Fin 4 → ℂ := ![w a b,conj (w a b),w c d,conj (w c d)]

theorem four_factors : (∏ i, lin (four a b c d i)) =
    Q a (radius a b) * Q c (radius c d) := by
  rw [fac,fac]
  simp [four,Fin.prod_univ_succ,mul_assoc]

theorem four_ok (h : Region a b c d t) (i : Fin 4) :
    four a b c d i ≠ 0 ∧ ‖four a b c d i‖ < 1 := by
  have x := small_w h.lo (h.ord.trans h.hi)
  have y := small_w (h.lo.trans h.ord) h.hi
  fin_cases i <;> simp [four,x.1,x.2,y.1,y.2]

theorem four_nr (h : Region a b c d t) (i : Fin 4) : ((four a b c d i)^3).im ≠ 0 := by
  fin_cases i <;> simp [four,← map_pow,im_w h.ab, im_w h.cd]

theorem four_inj (h : Region a b c d t) : Function.Injective
    (fun i => (four a b c d i)^3) :=
  sep4 (im_w h.ab) (im_w h.cd) (by rw [norm_w,norm_w];exact h.ord)

theorem adm4 (h : Region a b c d t) (hv : 0 < v) :
    (m4 a b c d v hv).HasExactOrder ∧ (m4 a b c d v hv).HasDistinctPoweredRoots 3 := by
  refine ⟨⟨3,rfl,?_⟩,four a b c d,?_,four_ok h,four_inj h⟩
  · change -(radius a b * radius c d) ≠ 0
    exact neg_ne_zero.mpr (mul_pos h.lo (h.lo.trans h.ord)).ne'
  · rw [m4_poly, ← four_factors];rfl

theorem adm5 (h : Region a b c d t) (hr : 0 < r) (hr' : r < 1) (hv : 0 < v) :
    (m5 a b c d r v hv).HasExactOrder ∧ (m5 a b c d r v hv).HasDistinctPoweredRoots 3 := by
  let z : Fin 5 → ℂ := Fin.cons (r:ℂ) (four a b c d)
  refine ⟨⟨4,rfl,?_⟩,z,?_,?_,?_⟩
  · change r*radius a b*radius c d ≠ 0
    exact (mul_pos (mul_pos hr h.lo) (h.lo.trans h.ord)).ne'
  · change _ = ∏ i, lin (z i)
    rw [m5_poly,← four_factors,Fin.prod_univ_succ (fun i => lin (z i))]
    simp [z]
  · intro i
    cases i using Fin.cases with
    | zero => simp [z,hr.ne',abs_of_pos hr,hr']
    | succ i => simpa [z] using four_ok h i
  · have neq (i : Fin 4) : (four a b c d i)^3 ≠ (r:ℂ)^3 := by
      intro e
      apply four_nr h i
      rw [e,← Complex.ofReal_pow,Complex.ofReal_im]
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [z,neq,Ne.symm (neq _)]
    exact fun e => four_inj h e

end Cube.AR
end Models

/- Gaussian -/
noncomputable section Gaussian
open MeasureTheory ProbabilityTheory Filter TimeSeries.Autoregression
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Noise

def πw : Measure Path := Measure.infinitePi (fun _ : ℤ => gaussianReal 0 1)
instance prob : IsProbabilityMeasure πw := by unfold πw; infer_instance
abbrev E := Lp ℝ 2 πw
def Normal (f : E) := πw.map f = gaussianReal 0 (‖f‖₊^2)
theorem closedNormal : IsClosed {f : E | Normal f} := by
  refine IsSeqClosed.isClosed ?_
  intro u v hu hv
  have h := (tendstoInMeasure_of_tendsto_Lp hv).tendstoInDistribution_of_aemeasurable
    (fun n => (Lp.aestronglyMeasurable (u n)).aemeasurable)
    (Lp.aestronglyMeasurable v).aemeasurable
  change Normal v
  unfold Normal
  apply Measure.ext_of_charFun
  funext t
  have c := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp h.tendsto) t
  change Tendsto (fun n => charFun (πw.map (u n)) t) atTop (𝓝 (charFun (πw.map v) t)) at c
  have he (n : ℕ) : πw.map (u n) = gaussianReal 0 (‖u n‖₊^2) := hu n
  simp only [he,charFun_gaussianReal,NNReal.coe_pow,coe_nnNorm] at c
  rw [charFun_gaussianReal]
  simp only [NNReal.coe_pow,coe_nnNorm]
  have cont : Continuous (fun x : E => Complex.exp ((t:ℂ) * ((0:ℝ):ℂ) * Complex.I -
      ((‖x‖^2:ℝ):ℂ)*(t:ℂ)^2/2)) := by fun_prop
  exact tendsto_nhds_unique c ((cont.tendsto v).comp hv)

def co (t : ℤ) : Path → ℝ := fun x => x t
theorem law (t : ℤ) : HasLaw (co t) (gaussianReal 0 1) πw :=
  ⟨(measurable_pi_apply t).aemeasurable,Measure.infinitePi_map_eval _ _⟩
theorem white : iIndepFun co πw := by
  exact iIndepFun_infinitePi (P := fun _ : ℤ => gaussianReal 0 1) (X := fun _ => id) (fun _ => measurable_id)
def e (t : ℤ) : E := (law t).hasGaussianLaw.memLp_two.toLp (co t)
theorem e_ae (t : ℤ) : ⇑(e t) =ᵐ[πw] co t := MemLp.coeFn_toLp _
theorem mean_zero (t : ℤ) : ∫ x, co t x ∂πw = 0 := by
  have h := integral_map (law t).aemeasurable (aestronglyMeasurable_id (μ:=πw.map (co t)))
  simp only [(law t).map_eq, id_eq, integral_id_gaussianReal] at h
  exact h.symm
end Noise
namespace Noise
lemma normal_of (f : E) (h : HasGaussianLaw (⇑f) πw) (hm : ∫ x, f x ∂πw = 0) :
    Normal f := by
  unfold Normal
  rw [h.map_eq_gaussianReal,hm,variance_eq_integral h.aemeasurable, hm]
  congr 1
  have eq : (∫ x, (f x - 0)^2 ∂πw) = ‖f‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp [pow_two]
  rw [eq]
  exact NNReal.eq (by simp)

lemma comb_ae {ι : Type} [Fintype ι] (u : ι → E) (a : ι → ℝ) :
    ⇑(∑ i, a i • u i : E) =ᵐ[πw] fun x => ∑ i, a i * (u i) x := by
  have v : ∀ᵐ x ∂πw, ∀ i, (a i • u i : E) x = a i * (u i) x :=
    ae_all_iff.mpr fun i => Lp.coeFn_smul (a i) (u i)
  filter_upwards [v,Lp.coeFn_finsetSum Finset.univ (fun i => a i • u i)] with x h h'
  rw [h',Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => h i

def spanW := Submodule.span ℝ (Set.range e)
def H := spanW.topologicalClosure

theorem normal_span {f : E} (hf : f ∈ spanW) : Normal f := by
  obtain ⟨a,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  unfold Finsupp.sum
  rw [← Finset.sum_attach]
  let I := a.support
  let u : I → ℝ := fun i => a i
  have m : ⇑(∑ i : I, u i • e i : E) =ᵐ[πw] fun x => ∑ i : I, u i * co i x := by
    refine (comb_ae (fun i : I => e i) u).trans ?_
    have w : ∀ᵐ x ∂πw, ∀ i, e i x = co i x := ae_all_iff.mpr e_ae
    filter_upwards [w] with x h
    simp only [h]
  have g := (white.precomp (g := fun i : I => i.val) Subtype.val_injective).hasGaussianLaw
    (fun i : I => (law i.val).hasGaussianLaw)
  let L : (I → ℝ) →L[ℝ] ℝ := ∑ i : I, u i • ContinuousLinearMap.proj (R := ℝ) i
  apply normal_of
  · apply HasGaussianLaw.congr (g.map L)
    refine EventuallyEq.trans ?_ m.symm
    exact Filter.Eventually.of_forall fun x => by simp [L]
  · change (∫ x, (∑ i : I, u i • e i : E) x ∂πw) = 0
    rw [integral_congr_ae m,integral_finsetSum]
    · simp [integral_const_mul,mean_zero]
    · intro i _
      exact (law i.val).hasGaussianLaw.integrable.const_mul _
theorem normal_H {f : E} (hf : f ∈ H) : Normal f :=
  closure_minimal (s := (spanW:Set E)) (fun _ h => normal_span h) closedNormal hf

end Noise
end Gaussian

/- Laws -/
noncomputable section Laws
open MeasureTheory ProbabilityTheory Filter TimeSeries.Autoregression
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Noise
abbrev W := ↥H
instance wComplete : CompleteSpace W := spanW.isClosed_topologicalClosure.completeSpace_coe
def rv (f : W) : Path → ℝ := ⇑f.val
@[fun_prop] theorem meas (f : W) : Measurable (rv f) := (Lp.stronglyMeasurable f.val).measurable
theorem normal (f : W) : πw.map (rv f) = gaussianReal 0 (‖f‖₊^2) := normal_H f.property
theorem zeroRV (f : W) : ∫ x, rv f x ∂πw = 0 := by
  have h := integral_map (meas f).aemeasurable (aestronglyMeasurable_id (μ:=πw.map (rv f)))
  simp only [normal,id_eq,integral_id_gaussianReal] at h
  exact h.symm

def eps (t : ℤ) : W := ⟨e t,Submodule.le_topologicalClosure _
  (Submodule.subset_span (Set.mem_range_self _))⟩
theorem eps_norm (i : ℤ) : ‖eps i‖ = 1 := by
  have h := normal (eps i)
  rw [show πw.map (rv (eps i)) = gaussianReal 0 1 from
    (Measure.map_congr (e_ae i)).trans (law i).map_eq] at h
  have a := congrArg (fun μ => Var[id; μ]) h
  simp only [variance_id_gaussianReal,NNReal.coe_one,NNReal.coe_pow,coe_nnNorm] at a
  nlinarith [norm_nonneg (eps i)]
theorem orth (i j : ℤ) : ⟪eps i,eps j⟫ = if i=j then 1 else 0 := by
  split
  · subst j;rw [real_inner_self_eq_norm_sq,eps_norm,one_pow]
  next h =>
    change ⟪e i,e j⟫ = 0
    rw [L2.inner_def]
    have a := (white.indepFun h).integral_fun_mul_eq_mul_integral
      (law i).aemeasurable.aestronglyMeasurable (law j).aemeasurable.aestronglyMeasurable
    rw [mean_zero,zero_mul] at a
    refine (integral_congr_ae ?_).trans a
    filter_upwards [e_ae i,e_ae j] with x u v
    simp [u,v,mul_comm]

section
variable {I : Type} [Fintype I] [DecidableEq I]
def lc (L : (I → ℝ) →L[ℝ] ℝ) (i : I) := L (Pi.single i 1)
theorem linear_sum (L : (I → ℝ) →L[ℝ] ℝ) (f : I → ℝ) :
    L f = ∑ i, lc L i * f i := by
  conv => lhs; rw [← Finset.univ_sum_single f,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have s : Pi.single (M:=fun _ : I => ℝ) i (f i) = f i • Pi.single i (1:ℝ) := by
    funext j
    by_cases h : j=i <;> simp [h]
  rw [s,map_smul,smul_eq_mul,mul_comm]
  rfl

def joint (X : I → W) (x : Path) : I → ℝ := fun i => rv (X i) x
omit [Fintype I] [DecidableEq I] in
@[fun_prop] theorem measJoint (X : I → W) : Measurable (joint X) :=
  Measurable.of_eval fun i => meas (X i)

theorem pushL (X : I → W) (L : (I → ℝ) →L[ℝ] ℝ) :
    (πw.map (joint X)).map L = gaussianReal 0 (‖∑ i, lc L i • X i‖₊^2) := by
  rw [Measure.map_map L.continuous.measurable (measJoint X),← normal]
  apply Measure.map_congr
  have h := comb_ae (fun i => (X i).val) (lc L)
  unfold rv
  rw [show (∑ i, lc L i • X i : W).val = ∑ i, lc L i • (X i).val by simp]
  refine EventuallyEq.trans ?_ h.symm
  exact Eventually.of_forall fun x => linear_sum L (joint X x)

theorem jointNormal (X : I → W) : IsGaussian (πw.map (joint X)) :=
  isGaussian_of_map_eq_gaussianReal fun L => ⟨_,_, pushL X L⟩

theorem jointEq (X Y : I → W) (h : ∀ i j, ⟪X i,X j⟫ = ⟪Y i,Y j⟫) :
    πw.map (joint X) = πw.map (joint Y) := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,pushL,pushL]
  have a : ‖∑ i, lc L i • X i‖₊^2 = ‖∑ i, lc L i • Y i‖₊^2 := by
    apply NNReal.eq
    simp only [NNReal.coe_pow,coe_nnNorm,← real_inner_self_eq_norm_sq,
      sum_inner,inner_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hh (x y : W) (s t : ℝ) : ⟪s • x,t • y⟫ = s*(t*⟪x,y⟫) :=
      (real_inner_smul_left x (t • y) s).trans (congrArg (s * ·) (real_inner_smul_right x y t))
    rw [hh,hh,h]
  rw [a]
end

def pathLaw (X : ℤ → W) := πw.map (joint X)
theorem pathEq (X Y : ℤ → W) (h : ∀ i j, ⟪X i,X j⟫ = ⟪Y i,Y j⟫) :
    pathLaw X = pathLaw Y := by
  apply (map_eq_iff_forall_finset_map_restrict_eq (X:=fun i => rv (X i))
    (Y:=fun i => rv (Y i)) (measJoint X).aemeasurable (measJoint Y).aemeasurable).mpr
  exact fun I => jointEq (fun i : I => X i) (fun i : I => Y i) fun i j => h i j

end Noise
end Laws

/- Process -/
noncomputable section Process
open MeasureTheory ProbabilityTheory Filter TimeSeries.Autoregression
open scoped NNReal ENNReal RealInnerProductSpace
namespace Noise
variable {p : ℕ} (θ : Parameter p) (X : ℤ → W)
def resid (t : ℤ) : W :=
  X t - ∑ j : Fin p, θ.coefficient j • X (t - (j.val + 1 : ℕ))
theorem resid_rv (t : ℤ) :
    innovation θ t ∘ joint X =ᵐ[πw] rv (resid θ X t) := by
  let Y : Fin p → W := fun j => X (t - (j.val + 1 : ℕ))
  have a := comb_ae (fun j => (Y j).val) θ.coefficient
  have b := Lp.coeFn_sub (X t).val (∑ j, θ.coefficient j • (Y j).val)
  have e : (resid θ X t).val = (X t).val - (∑ j, θ.coefficient j • (Y j).val) := by
    simp [resid,Y]
  unfold rv
  rw [e]
  refine EventuallyEq.trans ?_ b.symm
  filter_upwards [a] with x hx
  simp only [Pi.sub_apply,hx]
  rfl

instance lawprob : IsProbabilityMeasure (pathLaw X) :=
  (Measure.isProbabilityMeasure_map_iff (μ := πw) (measJoint X).aemeasurable).mpr prob

theorem isAR {s : ℝ} (hs : s^2 = (θ.innovationVariance:ℝ))
    (stat : ∀ k i j : ℤ, ⟪X (i+k),X (j+k)⟫ = ⟪X i,X j⟫)
    (ar : ∀ i, resid θ X i = s • eps i) :
    IsGaussianARLaw θ (pathLaw X) := by
  have hr (i : ℤ) : innovation θ i ∘ joint X =ᵐ[πw] rv (s • eps i) := ar i ▸ resid_rv θ X i
  constructor
  · infer_instance
  · intro k
    unfold pathLaw
    rw [Measure.map_map (measurable_shift k) (measJoint X)]
    exact pathEq (fun i => X (i+k)) X (stat k)
  · constructor
    intro I
    refine ⟨(Finset.measurable_restrict I).aemeasurable, ?_⟩
    unfold pathLaw
    rw [Measure.map_map (Finset.measurable_restrict _) (measJoint X)]
    exact jointNormal (fun i : I => X i)
  · intro t
    unfold pathLaw
    rw [integral_map (measJoint X).aemeasurable (measurable_pi_apply t).aestronglyMeasurable]
    exact zeroRV _
  · have hv : iIndepFun (fun i => innovation θ i ∘ joint X) πw := by
      refine iIndepFun.congr ?_ (white.comp (fun _ (x : ℝ) => s*x) (by intro;fun_prop))
      intro i
      refine EventuallyEq.trans ?_ (hr i).symm
      change _ =ᵐ[πw] ⇑(s • e i : E)
      refine EventuallyEq.trans ?_ (Lp.coeFn_smul s (e i)).symm
      filter_upwards [e_ae i] with x hx
      simp [hx]
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (measurable_innovation θ)]
    unfold pathLaw
    rw [Measure.map_map (Measurable.of_eval (f := fun x i => innovation θ i x) (measurable_innovation θ)) (measJoint X)]
    simp_rw [Measure.map_map (measurable_innovation θ _) (measJoint X)]
    exact hv.map_fun_eq_infinitePi_map (fun i => (measurable_innovation θ i).comp (measJoint X))
  · intro i
    unfold pathLaw
    rw [Measure.map_map (measurable_innovation θ i) (measJoint X), Measure.map_congr (hr i),normal]
    have e : ‖s • eps i‖₊^2 = θ.innovationVariance := by
      apply NNReal.eq
      rw [NNReal.coe_pow,coe_nnNorm,norm_smul,Real.norm_eq_abs,eps_norm,mul_one,sq_abs,hs]
    rw [e]

def obs (flow : Bool) (X : ℤ → W) (k : ℤ) : W :=
  if flow then ∑ s ∈ Finset.range 3, X (3*k-s) else X (3*k)
def readout (flow : Bool) := if flow then blockSum 3 else snapshot 3
theorem obsLaw (flow : Bool) : (pathLaw X).map (readout flow) = pathLaw (obs flow X) := by
  unfold pathLaw
  have m : Measurable (readout flow) := by cases flow <;> simp [readout] <;> fun_prop
  rw [Measure.map_map m (measJoint X)]
  apply Measure.map_congr
  suffices h : ∀ᵐ x ∂πw, ∀ k, (readout flow ∘ joint X) x k = joint (obs flow X) x k from
    h.mono fun _ h => funext h
  apply ae_all_iff.mpr
  · intro k
    cases flow
    · simp [readout,snapshot,obs,joint]
    · have a := Lp.coeFn_finsetSum (Finset.range 3) (fun s => (X (3*k-s)).val)
      filter_upwards [a] with x hx
      simp [readout,blockSum,obs,joint,rv,Finset.sum_apply] at hx ⊢
      exact hx.symm
end Noise
end Process

/- Inversion -/
noncomputable section Inversion
open BoundedContinuousFunction
open scoped NNReal RealInnerProductSpace
namespace Noise
variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
def Bd (X : ℤ → E') := ∃ C : ℝ, ∀ n, ‖X n‖ ≤ C
variable {X Y : ℤ → E'} {a b : ℝ}
omit [NormedSpace ℝ E'] in
theorem Bd.add (h : Bd X) (g : Bd Y) : Bd (X+Y) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,g⟩ := g
  exact ⟨C+D,fun n => (norm_add_le _ _).trans (add_le_add (h n) (g n))⟩
theorem Bd.smul (h : Bd X) (r : ℝ) : Bd (r • X) := by
  obtain ⟨C,h⟩ := h
  refine ⟨‖r‖ * C, fun n => ?_⟩
  rw [Pi.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left (h n) (norm_nonneg _)
omit [NormedSpace ℝ E'] in
theorem Bd.comp (h : Bd X) (k : ℤ → ℤ) : Bd (fun n => X (k n)) := by
  obtain ⟨C,h⟩ := h
  exact ⟨C,fun n => h (k n)⟩
def mkBd (h : Bd X) : BoundedContinuousFunction ℤ E' :=
  mkOfBound ⟨X,continuous_of_discreteTopology⟩ (h.choose + h.choose)
    (fun i j => (dist_le_norm_add_norm _ _).trans (add_le_add (h.choose_spec i) (h.choose_spec j)))
def T (a b : ℝ) (k : ℤ) (X : ℤ → E') (n : ℤ) :=
  X n + a • X (n-k) + b • X (n-k-k)
theorem Bd.T (h : Bd X) (a b : ℝ) (k : ℤ) : Bd (Noise.T a b k X) :=
  (h.add ((h.comp (·-k)).smul a)).add ((h.comp (fun n => n-k-k)).smul b)

def step (a b : ℝ) (k : ℤ) (h : Bd X) (U : BoundedContinuousFunction ℤ E') :
    BoundedContinuousFunction ℤ E' :=
  let g : Bd (fun n => U n) := ⟨‖U‖,fun i => norm_coe_le_norm _ i⟩
  mkBd ((h.add ((g.comp (·-k)).smul (-a))).add ((g.comp (fun n => n-k-k)).smul (-b)))
theorem contract (k : ℤ) (h : Bd X) (w : |a| + |b| < 1) :
    ContractingWith (⟨|a|+|b|,by positivity⟩ : ℝ≥0) (step a b k h) := by
  refine ⟨w,lipschitzWith_iff_dist_le_mul.2 ?_⟩
  intro U V
  change dist _ _ ≤ (|a|+|b|)*dist U V
  apply (BoundedContinuousFunction.dist_le (by positivity)).2
  intro n
  change dist (X n + (-a) • U (n-k) + (-b) • U (n-k-k))
    (X n + (-a) • V (n-k) + (-b) • V (n-k-k)) ≤ _
  rw [add_mul]
  refine (dist_add_add_le _ _ _ _).trans (add_le_add ?_ ?_)
  · rw [dist_add_left,dist_eq_norm,← smul_sub,norm_smul,norm_neg,Real.norm_eq_abs,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (dist_coe_le_dist _) (abs_nonneg _)
  · rw [dist_eq_norm,← smul_sub,norm_smul,norm_neg,Real.norm_eq_abs,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (dist_coe_le_dist _) (abs_nonneg _)

theorem solveT [CompleteSpace E'] (k : ℤ) (h : Bd X) (w : |a|+|b| < 1) :
    ∃ U : ℤ → E', Bd U ∧ T a b k U = X := by
  let hc := contract k h w
  let U := ContractingWith.fixedPoint _ hc
  refine ⟨U,⟨‖U‖,fun n => norm_coe_le_norm _ _⟩,?_⟩
  funext n
  have e : X n + (-a) • U (n-k) + (-b) • U (n-k-k) = U n :=
    congrArg (fun f : BoundedContinuousFunction ℤ E' => f n) hc.fixedPoint_isFixedPt
  unfold T
  simp only [neg_smul] at e
  calc
    _ = (X n + (- (a • U (n-k))) + (- (b • U (n-k-k)))) +
        a • U (n-k) + b • U (n-k-k) := by rw [e]
    _ = _ := by abel

theorem cancelT [CompleteSpace E'] {k : ℤ} (w : |a|+|b| < 1) (h : Bd X) (g : Bd Y)
    (e : T a b k X = T a b k Y) : X = Y := by
  have hc := contract k (h.T a b k) w
  have xf : Function.IsFixedPt (step a b k (h.T a b k)) (mkBd h) := by
    apply BoundedContinuousFunction.ext
    intro n
    change T a b k X n + (-a) • X (n-k) + (-b) • X (n-k-k) = X n
    simp only [T,neg_smul]
    abel
  have yf : Function.IsFixedPt (step a b k (h.T a b k)) (mkBd g) := by
    apply BoundedContinuousFunction.ext
    intro n
    change T a b k X n + (-a) • Y (n-k) + (-b) • Y (n-k-k) = Y n
    rw [e]
    simp only [T,neg_smul]
    abel
  exact congrArg (fun f : BoundedContinuousFunction ℤ E' => (f : ℤ → E'))
    ((hc.fixedPoint_unique xf).trans (hc.fixedPoint_unique yf).symm)

def GE (U V : ℤ → W) := ∀ i j, ⟪U i,U j⟫ = ⟪V i,V j⟫
variable {U V : ℤ → W}
lemma bdI (h : Bd U) (z : W) : Bd (fun n => ⟪U n,z⟫) := by
  obtain ⟨C,h⟩ := h
  refine ⟨C*‖z‖,fun n => ?_⟩
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h n) (norm_nonneg _))

lemma leftT {k : ℤ} (w : |a|+|b| < 1) (h : Bd U) (g : Bd V) (u v : W)
    (e : ∀ n, ⟪T a b k U n,u⟫ = ⟪T a b k V n,v⟫) :
    ∀ n, ⟪U n,u⟫ = ⟪V n,v⟫ := by
  apply congrFun (cancelT (k:=k) w (bdI h u) (bdI g v) ?_)
  funext n
  have m (r : ℝ) (x y : W) : ⟪r • x,y⟫ = r * ⟪x,y⟫ := real_inner_smul_left x y r
  simpa only [T,inner_add_left,m,smul_eq_mul] using e n

theorem geT {k : ℤ} (w : |a|+|b| < 1) (h : Bd U) (g : Bd V)
    (e : GE (T a b k U) (T a b k V)) : GE U V := by
  intro i j
  apply leftT (k:=k) w h g (U j) (V j) _ i
  intro n
  rw [real_inner_comm,real_inner_comm (V j)]
  exact leftT w h g _ _ (fun m => e m n) j
end Noise
end Inversion

/- Factors -/
noncomputable section Factors
open Cube.AR TimeSeries.Autoregression
open scoped RealInnerProductSpace
namespace Noise
variable (a b c d r v : ℝ) (X : ℤ → W)
lemma commute (l m : ℝ) (i j : ℤ) (Y : ℤ → W) :
    T a l i (T b m j Y) = T b m j (T a l i Y) := by
  funext n
  simp only [T, show n-i-j=n-j-i by omega,
    show n-i-i-j=n-j-i-i by omega,show n-j-i-j=n-j-j-i by omega,
    show n-j-i-i-j=n-j-j-i-i by omega]
  module

def tr (a b : ℝ) := a*b*(a+b)
def ls (a b : ℝ) := (radius a b)^3
def D (a b : ℝ) (k : ℤ) := @T W _ _ (tr a b) (ls a b) k
def ct (r : ℝ) (k : ℤ) := @T W _ _ (-(r^3)) 0 k
def Hf (r : ℝ) := @T W _ _ r (r*r) 1
def P (a b c d r : ℝ) (k : ℤ) (X : ℤ → W) :=
  D a b k (D c d k (ct r k X))
def aux (a b c d : ℝ) (X : ℤ → W) :=
  T (-b) (radius a b) 1 (T (-d) (radius c d) 1
    (T (a+b) (radius a b) 1 (T (c+d) (radius c d) 1 X)))
def ar4 (a b c d : ℝ) (X : ℤ → W) :=
  T (-a) (radius a b) 1 (T (-c) (radius c d) 1 X)
lemma fact (Y : ℤ → W) :
    T (-a) (radius a b) 1 (T (-b) (radius a b) 1 (T (a+b) (radius a b) 1 Y)) =
    D a b 3 Y := by
  funext n
  simp only [D,T,tr,ls,sub_sub]
  norm_num
  unfold radius
  module

lemma factR : T (-r) 0 1 (Hf r X) = ct r 3 X := by
  funext n
  simp only [T,Hf,ct,zero_smul,add_zero,sub_sub]
  norm_num
  module
lemma ct_zero : ct 0 3 X = X := by funext n;simp [ct,T]
lemma ar_aux : ar4 a b c d (aux a b c d X) = D a b 3 (D c d 3 X) := by
  rw [← fact,← fact]
  simp only [ar4,aux,commute]
lemma ar_aux5 : T (-r) 0 1 (ar4 a b c d (Hf r (aux a b c d X))) = P a b c d r 3 X := by
  unfold P
  rw [← factR,← ar_aux]
  simp only [ar4,aux,Hf,commute]
lemma commute_aux (s : ℝ) :
    P a b c d s 3 (Hf r (aux a b c d X)) = Hf r (aux a b c d (P a b c d s 3 X)) := by
  simp only [P,D,ct,Hf,aux,commute]

lemma resid4 (hv : 0 < v) : resid (m4 a b c d v hv) X = ar4 a b c d X := by
  funext n
  simp [resid,ar4,T,m4,Fin.sum_univ_succ,sub_sub]
  module
lemma resid5 (hv : 0 < v) : resid (m5 a b c d r v hv) X = T (-r) 0 1 (ar4 a b c d X) := by
  funext n
  simp [resid,ar4,T,m5,Fin.sum_univ_succ,sub_sub]
  module

lemma period (k : ℤ) :
    T a b 1 (fun i => X (3*i)) k = T a b 3 X (3*k) := by
  simp only [T,show 3*(k-1)=3*k-3 by omega,show 3*(k-1-1)=3*k-3-3 by omega]

def down (X : ℤ → W) (i : ℤ) := X (3*i)
lemma downP : P a b c d r 1 (down X) = down (P a b c d r 3 X) := by
  have f (s t : ℝ) (Y : ℤ → W) : T s t 1 (down Y) = down (T s t 3 Y) := funext (period s t Y)
  simp only [P,D,ct,f]
lemma downFlow : obs true X = down (Hf 1 X) := by
  funext n
  simp [obs,down,Hf,T,Finset.sum_range_succ,sub_sub]

lemma downStock : obs false X = down X := rfl
lemma swapP (k : ℤ) : P b a d c r k X = P a b c d r k X := by
  have h (x y : ℝ) : tr y x = tr x y := by unfold tr;ring
  have l (x y : ℝ) : ls y x = ls x y := by unfold ls radius;ring
  unfold P D
  rw [h a b,h c d,l a b,l c d]
end Noise
end Factors

/- Stationary -/
noncomputable section Stationary
open Cube.AR
open scoped RealInnerProductSpace
namespace Noise
def Safe (a b c d r : ℝ) := |tr a b| + |ls a b| < 1 ∧
  |tr c d| + |ls c d| < 1 ∧ |-(r^3)| + |(0:ℝ)| < 1
variable {a b c d r : ℝ} {X Y : ℤ → W}
theorem Safe.cancel (s : Safe a b c d r) {k : ℤ} (x : Bd X) (y : Bd Y)
    (h : GE (P a b c d r k X) (P a b c d r k Y)) : GE X Y := by
  exact geT (k:=k) s.2.2 x y (geT (k:=k) s.2.1 (x.T _ _ _) (y.T _ _ _)
    (geT (k:=k) s.1 ((x.T _ _ _).T _ _ _) ((y.T _ _ _).T _ _ _) h))
def Stat (X : ℤ → W) := ∀ k i j : ℤ, ⟪X (i+k),X (j+k)⟫ = ⟪X i,X j⟫
theorem Stat.T (h : Stat X) (a b : ℝ) (k : ℤ) : Stat (Noise.T a b k X) := by
  intro n i j
  have u (s : ℝ) (x y : W) : ⟪s • x,y⟫ = s * ⟪x,y⟫ := real_inner_smul_left x y s
  have v (s : ℝ) (x y : W) : ⟪x,s • y⟫ = s * ⟪x,y⟫ := real_inner_smul_right x y s
  have f (t : ℤ) : t+n-k=t-k+n := by omega
  unfold Stat at h
  simp only [Noise.T, f,inner_add_left,inner_add_right,u,v,h]
lemma Safe.build (s : Safe a b c d r) (v : ℝ) :
    ∃ Z : ℤ → W, Bd Z ∧ Stat Z ∧ P a b c d r 3 Z = v • eps := by
  have be : Bd eps := ⟨1,fun i => (eps_norm i).le⟩
  obtain ⟨U,bu,hu⟩ := solveT 3 (be.smul v) s.1
  obtain ⟨V,bv,hv⟩ := solveT 3 bu s.2.1
  obtain ⟨Z,bz,hz⟩ := solveT 3 bv s.2.2
  have hz' : P a b c d r 3 Z = v • eps := by unfold P D ct;rw [hz,hv,hu]
  refine ⟨Z,bz,?_,hz'⟩
  intro k
  refine s.cancel (k:=3) (bz.comp (·+k)) bz ?_
  have f (s t : ℝ) (Y : ℤ → W) :
      T s t 3 (fun i => Y (i+k)) = fun i => (T s t 3 Y) (i+k) := by
    funext i
    simp only [T,show i+k-3=i-3+k by omega,show i-3+k-3=i-3-3+k by omega]
  have e : P a b c d r 3 (fun i => Z (i+k)) = fun i => (P a b c d r 3 Z) (i+k) := by
    simp only [P,D,ct,f]
  rw [e,hz']
  intro i j
  have u (s : ℝ) (x y : W) : ⟪s • x,y⟫ = s * ⟪x,y⟫ := real_inner_smul_left x y s
  have w (s : ℝ) (x y : W) : ⟪x,s • y⟫ = s * ⟪x,y⟫ := real_inner_smul_right x y s
  simp only [Pi.smul_apply,u,w,orth,add_left_inj]

theorem Bd.aux (h : Bd X) (a b c d : ℝ) : Bd (Noise.aux a b c d X) :=
  (((h.T _ _ _).T _ _ _).T _ _ _).T _ _ _
theorem Stat.aux (h : Stat X) (a b c d : ℝ) : Stat (Noise.aux a b c d X) :=
  (((h.T _ _ _).T _ _ _).T _ _ _).T _ _ _
theorem Bd.Hf (h : Bd X) (r : ℝ) : Bd (Noise.Hf r X) := h.T _ _ _
theorem Stat.Hf (h : Stat X) (r : ℝ) : Stat (Noise.Hf r X) := h.T _ _ _
theorem Bd.down (h : Bd X) : Bd (Noise.down X) := h.comp (3*·)
end Noise
end Stationary

/- Safety -/
noncomputable section Safety
open Cube.AR
namespace Noise
lemma safe_pair {x y u v w : ℝ} (a : |x| ≤ u) (b : |y| ≤ v) (c : |x+y| ≤ w)
    (h : (u^2+v^2+w^2)/6 ≤ 3/5) (h' : u*v*w+(3/5:ℝ)^3 < 1) :
    |tr x y| + |ls x y| < 1 := by
  have i := (abs_nonneg x).trans a
  have j := (abs_nonneg y).trans b
  have k := (abs_nonneg _).trans c
  have p : |radius x y| ≤ 3/5 := by
    rw [abs_le]
    unfold radius
    have a' := pow_le_pow_left₀ (abs_nonneg _) a 2
    have b' := pow_le_pow_left₀ (abs_nonneg _) b 2
    have c' := pow_le_pow_left₀ (abs_nonneg _) c 2
    rw [sq_abs] at a' b' c'
    constructor <;> nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg (x+y)]
  unfold tr ls
  rw [abs_mul,abs_mul,abs_pow]
  refine lt_of_le_of_lt ?_ h'
  gcongr
lemma safe_ab {x y : ℝ} (a : |x| ≤ 1/5) (b : |y| ≤ 3/5) :
    |tr x y| + |ls x y| < 1 :=
  safe_pair a b ((abs_add_le _ _).trans (add_le_add a b)) (by norm_num) (by norm_num)
lemma safe_cd {x y : ℝ} (a : |x| ≤ 23/100) (b : |y| ≤ 143/100) (c : |x+y| ≤ 121/100) :
    |tr x y| + |ls x y| < 1 := safe_pair a b c (by norm_num) (by norm_num)
variable {a b c d r t : ℝ}
theorem safe_stock (h : StockBox a b c d r t) : Safe a b c d r := by
  unfold StockBox narrow at h
  norm_num at h
  obtain ⟨ha,hr,hb,hc,hd,ht⟩ := h
  refine ⟨safe_ab ?_ ?_, safe_cd ?_ ?_ ?_,?_⟩
  · rw [abs_le];constructor <;> linarith
  · rw [abs_le];constructor <;> linarith
  · rw [abs_le];constructor <;> linarith
  · rw [abs_le];constructor <;> linarith
  · rw [abs_le];constructor <;> linarith
  · rw [hr];norm_num
theorem safe_flow (h : FlowBox a b c d r t) : Safe a b c d 0 := by
  unfold FlowBox narrow at h
  norm_num at h
  obtain ⟨ha,hr,hb,hc,hd,ht⟩ := h
  refine ⟨safe_ab ?_ ?_, safe_cd ?_ ?_ ?_,by norm_num⟩
  all_goals rw [abs_le];constructor <;> linarith
end Noise
end Safety

/- Filters -/
noncomputable section Filters
open Cube.AR
open scoped RealInnerProductSpace
namespace Noise
set_option maxHeartbeats 6000000

def run2 (f : ℕ → ℝ) (X : ℤ → W) (t : ℤ) :=
  f 0 • X (t - 0) +
  f 1 • X (t - 1) +
  f 2 • X (t - 2)
def run4 (f : ℕ → ℝ) (X : ℤ → W) (t : ℤ) :=
  f 0 • X (t - 0) +
  f 1 • X (t - 1) +
  f 2 • X (t - 2) +
  f 3 • X (t - 3) +
  f 4 • X (t - 4)
def run6 (f : ℕ → ℝ) (X : ℤ → W) (t : ℤ) :=
  f 0 • X (t - 0) +
  f 1 • X (t - 1) +
  f 2 • X (t - 2) +
  f 3 • X (t - 3) +
  f 4 • X (t - 4) +
  f 5 • X (t - 5) +
  f 6 • X (t - 6)
def run10 (f : ℕ → ℝ) (X : ℤ → W) (t : ℤ) :=
  f 0 • X (t - 0) +
  f 1 • X (t - 1) +
  f 2 • X (t - 2) +
  f 3 • X (t - 3) +
  f 4 • X (t - 4) +
  f 5 • X (t - 5) +
  f 6 • X (t - 6) +
  f 7 • X (t - 7) +
  f 8 • X (t - 8) +
  f 9 • X (t - 9) +
  f 10 • X (t - 10)
theorem combine22 (f g : ℕ → ℝ) (X : ℤ → W) :
    run2 f (run2 g X) = run4 (mul22 f g) X := by
  funext t
  simp only [run2,run4,mul22,sub_sub]
  norm_num
  module

theorem combine42 (f g : ℕ → ℝ) (X : ℤ → W) :
    run4 f (run2 g X) = run6 (mul42 f g) X := by
  funext t
  simp only [run4,run2,run6,mul42,sub_sub]
  norm_num
  module

theorem combine46 (f g : ℕ → ℝ) (X : ℤ → W) :
    run4 f (run6 g X) = run10 (mul46 f g) X := by
  funext t
  simp only [run4,run6,run10,mul46,sub_sub]
  norm_num
  module


lemma as_q (u l : ℝ) (X : ℤ → W) : T (-u) l 1 X = run2 (q u l) X := by
  funext t
  simp only [T, run2, q, sub_zero, one_smul, sub_sub, show (1 : ℤ) + 1 = 2 by decide]
lemma asH (r : ℝ) (X : ℤ → W) : Hf r X = run2 (q (-r) (r*r)) X := by
  simpa only [neg_neg,Hf] using as_q (-r) (r*r) X
theorem full (a b c d r : ℝ) (X : ℤ → W) :
    Hf r (aux a b c d X) = run10 (filt a b c d r) X := by
  unfold filt pair
  simp only [← combine46,← combine42,← combine22,← as_q]
  simp only [neg_neg,Hf,aux,commute]

lemma scale10 (f : ℕ → ℝ) (s : ℝ) (X : ℤ → W) (n : ℤ) :
    run10 f (s • X) n = s • run10 f X n := by
  simp only [run10,Pi.smul_apply]
  module

lemma smulL (r : ℝ) (x y : W) : ⟪r • x,y⟫ = r * ⟪x,y⟫ := real_inner_smul_left x y r
lemma smulR (r : ℝ) (x y : W) : ⟪x,r • y⟫ = r * ⟪x,y⟫ := real_inner_smul_right x y r
def delta (x y : ℤ) : ℝ := if x=y then 1 else 0
def corr (f : ℕ → ℝ) (h : ℤ) : ℝ :=
    f 0 * (f 0 * delta h (0:ℤ) + f 1 * delta h (1:ℤ) + f 2 * delta h (2:ℤ) + f 3 * delta h (3:ℤ) + f 4 * delta h (4:ℤ) + f 5 * delta h (5:ℤ) + f 6 * delta h (6:ℤ) + f 7 * delta h (7:ℤ) + f 8 * delta h (8:ℤ) + f 9 * delta h (9:ℤ) + f 10 * delta h (10:ℤ)) +
    f 1 * (f 0 * delta h (-1:ℤ) + f 1 * delta h (0:ℤ) + f 2 * delta h (1:ℤ) + f 3 * delta h (2:ℤ) + f 4 * delta h (3:ℤ) + f 5 * delta h (4:ℤ) + f 6 * delta h (5:ℤ) + f 7 * delta h (6:ℤ) + f 8 * delta h (7:ℤ) + f 9 * delta h (8:ℤ) + f 10 * delta h (9:ℤ)) +
    f 2 * (f 0 * delta h (-2:ℤ) + f 1 * delta h (-1:ℤ) + f 2 * delta h (0:ℤ) + f 3 * delta h (1:ℤ) + f 4 * delta h (2:ℤ) + f 5 * delta h (3:ℤ) + f 6 * delta h (4:ℤ) + f 7 * delta h (5:ℤ) + f 8 * delta h (6:ℤ) + f 9 * delta h (7:ℤ) + f 10 * delta h (8:ℤ)) +
    f 3 * (f 0 * delta h (-3:ℤ) + f 1 * delta h (-2:ℤ) + f 2 * delta h (-1:ℤ) + f 3 * delta h (0:ℤ) + f 4 * delta h (1:ℤ) + f 5 * delta h (2:ℤ) + f 6 * delta h (3:ℤ) + f 7 * delta h (4:ℤ) + f 8 * delta h (5:ℤ) + f 9 * delta h (6:ℤ) + f 10 * delta h (7:ℤ)) +
    f 4 * (f 0 * delta h (-4:ℤ) + f 1 * delta h (-3:ℤ) + f 2 * delta h (-2:ℤ) + f 3 * delta h (-1:ℤ) + f 4 * delta h (0:ℤ) + f 5 * delta h (1:ℤ) + f 6 * delta h (2:ℤ) + f 7 * delta h (3:ℤ) + f 8 * delta h (4:ℤ) + f 9 * delta h (5:ℤ) + f 10 * delta h (6:ℤ)) +
    f 5 * (f 0 * delta h (-5:ℤ) + f 1 * delta h (-4:ℤ) + f 2 * delta h (-3:ℤ) + f 3 * delta h (-2:ℤ) + f 4 * delta h (-1:ℤ) + f 5 * delta h (0:ℤ) + f 6 * delta h (1:ℤ) + f 7 * delta h (2:ℤ) + f 8 * delta h (3:ℤ) + f 9 * delta h (4:ℤ) + f 10 * delta h (5:ℤ)) +
    f 6 * (f 0 * delta h (-6:ℤ) + f 1 * delta h (-5:ℤ) + f 2 * delta h (-4:ℤ) + f 3 * delta h (-3:ℤ) + f 4 * delta h (-2:ℤ) + f 5 * delta h (-1:ℤ) + f 6 * delta h (0:ℤ) + f 7 * delta h (1:ℤ) + f 8 * delta h (2:ℤ) + f 9 * delta h (3:ℤ) + f 10 * delta h (4:ℤ)) +
    f 7 * (f 0 * delta h (-7:ℤ) + f 1 * delta h (-6:ℤ) + f 2 * delta h (-5:ℤ) + f 3 * delta h (-4:ℤ) + f 4 * delta h (-3:ℤ) + f 5 * delta h (-2:ℤ) + f 6 * delta h (-1:ℤ) + f 7 * delta h (0:ℤ) + f 8 * delta h (1:ℤ) + f 9 * delta h (2:ℤ) + f 10 * delta h (3:ℤ)) +
    f 8 * (f 0 * delta h (-8:ℤ) + f 1 * delta h (-7:ℤ) + f 2 * delta h (-6:ℤ) + f 3 * delta h (-5:ℤ) + f 4 * delta h (-4:ℤ) + f 5 * delta h (-3:ℤ) + f 6 * delta h (-2:ℤ) + f 7 * delta h (-1:ℤ) + f 8 * delta h (0:ℤ) + f 9 * delta h (1:ℤ) + f 10 * delta h (2:ℤ)) +
    f 9 * (f 0 * delta h (-9:ℤ) + f 1 * delta h (-8:ℤ) + f 2 * delta h (-7:ℤ) + f 3 * delta h (-6:ℤ) + f 4 * delta h (-5:ℤ) + f 5 * delta h (-4:ℤ) + f 6 * delta h (-3:ℤ) + f 7 * delta h (-2:ℤ) + f 8 * delta h (-1:ℤ) + f 9 * delta h (0:ℤ) + f 10 * delta h (1:ℤ)) +
    f 10 * (f 0 * delta h (-10:ℤ) + f 1 * delta h (-9:ℤ) + f 2 * delta h (-8:ℤ) + f 3 * delta h (-7:ℤ) + f 4 * delta h (-6:ℤ) + f 5 * delta h (-5:ℤ) + f 6 * delta h (-4:ℤ) + f 7 * delta h (-3:ℤ) + f 8 * delta h (-2:ℤ) + f 9 * delta h (-1:ℤ) + f 10 * delta h (0:ℤ))
lemma dot10 (f : ℕ → ℝ) (t u : ℤ) :
    ⟪run10 f eps t,run10 f eps u⟫ = corr f (t-u) := by
  have sub (a b : ℤ) : t-a = u-b ↔ t-u = a-b := by omega
  simp only [run10,inner_add_left,inner_add_right,smulL,smulR,orth,sub,corr,delta]
  norm_num only [mul_add]
end Noise
end Filters

/- Gram -/
noncomputable section Gram
open Cube.AR
open scoped RealInnerProductSpace
namespace Noise
set_option maxHeartbeats 4200000

theorem corrFour (u : ℕ → ℝ) (i : Fin 4) : corr u (3 * (i.val:ℤ)) = gram u i.val := by
  fin_cases i <;> norm_num [corr,delta,gram]
theorem corrZero (u : ℕ → ℝ) (n : ℤ) (h : 10 < n) : corr u n = 0 := by
  have e (m : ℤ) (w : m ≤ 10 := by norm_num) : delta n m = 0 := ite_eq_right (ne_of_gt (w.trans_lt h))
  unfold corr
  simp only [e (-10),e (-9),e (-8),e (-7),e (-6),e (-5),e (-4),e (-3),e (-2),e (-1),e (0),e (1),e (2),e (3),e (4),e (5),e (6),e (7),e (8),e (9),e (10),mul_zero,add_zero]

theorem corrMatch {a b c d r t : ℝ} (h : Matches a b c d r t) (n : ℤ) (hn : 0 ≤ n) :
    corr (filt a b c d r) (3*n) = t * corr (filt b a d c r) (3*n) := by
  by_cases small : n < 4
  · let i : Fin 4 := ⟨n.toNat, by omega⟩
    have eq : n = (i.val:ℤ) := by simp [i,hn]
    rw [eq,corrFour,corrFour,h]
  · rw [corrZero _ _ (by omega),corrZero _ _ (by omega),mul_zero]

theorem filtersGE {a b c d r t s : ℝ} (h : Matches a b c d r t) (hs : s^2 = t) :
    GE (down (Hf r (aux a b c d ((1:ℝ) • eps)))) (down (Hf r (aux b a d c (s • eps)))) := by
  rw [one_smul,full,full]
  intro i j
  wlog hij : j ≤ i generalizing i j
  · rw [real_inner_comm,real_inner_comm (down (run10 (filt b a d c r) (s • eps)) j)]
    exact this j i (by omega)
  simp only [down,scale10,smulL,smulR,dot10]
  rw [← mul_assoc,← pow_two,hs,← mul_sub]
  exact corrMatch h _ (by omega)
end Noise
end Gram

/- Counterexamples -/
noncomputable section Counterexamples
open MeasureTheory TimeSeries.Autoregression Cube.AR
open scoped RealInnerProductSpace
namespace Noise
variable {a b c d r t w s : ℝ} {X Y : ℤ → W}

theorem pass (e : P a b c d w 3 X = s • eps) :
    P a b c d w 1 (down (Hf r (aux a b c d X))) =
      down (Hf r (aux a b c d (s • eps))) := by
  rw [downP,commute_aux,e]

theorem observational (h : Matches a b c d r t) (hs : s^2 = t) (z : Safe a b c d w)
    (x : Bd X) (y : Bd Y) (e : P a b c d w 3 X = (1:ℝ) • eps)
    (f : P a b c d w 3 Y = s • eps) :
    pathLaw (down (Hf r (aux a b c d X))) = pathLaw (down (Hf r (aux b a d c Y))) := by
  apply pathEq
  refine z.cancel (k:=1) ((x.aux a b c d).Hf r).down ((y.aux b a d c).Hf r).down ?_
  have f' : P b a d c w 3 Y = s • eps := by rw [swapP,f]
  have g := pass (r:=r) f'
  rw [swapP] at g
  rw [pass e,g]
  exact filtersGE h hs

def Bad (p : ℕ) (read : Path → Path) : Prop :=
  ∃ (θ ψ : Parameter p) (μ ν : Measure Path), θ.IsStationary ∧
    θ.HasExactOrder ∧ θ.HasDistinctPoweredRoots 3 ∧ IsGaussianARLaw θ μ ∧
    ψ.IsStationary ∧ ψ.HasExactOrder ∧ ψ.HasDistinctPoweredRoots 3 ∧ IsGaussianARLaw ψ ν ∧
    μ.map read = ν.map read ∧ θ.innovationVariance ≠ ψ.innovationVariance ∧
    θ.coefficient ≠ ψ.coefficient

theorem stock_bad : Bad 5 (snapshot 3) := by
  obtain ⟨a,b,c,d,r,t,h,m⟩ := stock_exact
  obtain ⟨u,l,r'⟩ := stock_region h
  have z := safe_stock h
  let s := Real.sqrt t
  have sq : s^2 = t := Real.sq_sqrt u.pos.le
  obtain ⟨X,x,xs,e⟩ := z.build 1
  obtain ⟨Y,y,ys,f⟩ := z.build s
  have f' : P b a d c r 3 Y = s • eps := by rw [swapP,f]
  have v := observational m sq z x y e f
  have m₁ := adm5 u l r' (show (0:ℝ) < 1 by norm_num)
  have m₂ := adm5 u.flip l r' u.pos
  let L := Hf r (aux a b c d X)
  let R := Hf r (aux b a d c Y)
  refine ⟨_,_,pathLaw L,pathLaw R,stable m₁.2,m₁.1,m₁.2,?_,stable m₂.2,m₂.1,m₂.2,?_,?_,?_,?_⟩
  · apply isAR _ _ (s:=1) (by rw [one_pow];rfl) ((xs.aux a b c d).Hf r)
    rw [resid5]
    exact fun i => congrFun ((ar_aux5 a b c d r X).trans e) i
  · apply isAR _ _ sq ((ys.aux b a d c).Hf r)
    rw [resid5]
    exact fun i => congrFun ((ar_aux5 b a d c r Y).trans f') i
  · change (pathLaw L).map (readout false) = (pathLaw R).map (readout false)
    rw [obsLaw,obsLaw,downStock,downStock]
    exact v
  · exact fun e => u.diff (congrArg (fun x : NNReal => x.val) e)
  · intro g
    have eq : r+a+c = r+b+d := congrFun g 0
    apply u.coef
    linarith

theorem flow_bad : Bad 4 (blockSum 3) := by
  obtain ⟨a,b,c,d,r,t,h,m⟩ := flow_exact
  have u := flow_region h
  have z := safe_flow h
  rw [h.2.1] at m
  let s := Real.sqrt t
  have sq : s^2 = t := Real.sq_sqrt u.pos.le
  obtain ⟨X,x,xs,e⟩ := z.build 1
  obtain ⟨Y,y,ys,f⟩ := z.build s
  have f' : P b a d c 0 3 Y = s • eps := by rw [swapP,f]
  have v := observational m sq z x y e f
  have m₁ := adm4 u (show (0:ℝ) < 1 by norm_num)
  have m₂ := adm4 u.flip u.pos
  let L := aux a b c d X
  let R := aux b a d c Y
  refine ⟨_,_,pathLaw L,pathLaw R,stable m₁.2,m₁.1,m₁.2,?_,stable m₂.2,m₂.1,m₂.2,?_,?_,?_,?_⟩
  · apply isAR _ _ (s:=1) (by rw [one_pow];rfl) (xs.aux a b c d)
    rw [resid4]
    unfold P at e
    rw [ct_zero] at e
    exact fun i => congrFun ((ar_aux a b c d X).trans e) i
  · apply isAR _ _ sq (ys.aux b a d c)
    rw [resid4]
    unfold P at f'
    rw [ct_zero] at f'
    exact fun i => congrFun ((ar_aux b a d c Y).trans f') i
  · change (pathLaw L).map (readout true) = (pathLaw R).map (readout true)
    rw [obsLaw,obsLaw,downFlow,downFlow]
    exact v
  · exact fun e => u.diff (congrArg (fun x : NNReal => x.val) e)
  · exact fun g => u.coef (congrFun g 0)
end Noise
end Counterexamples

/- Refutation -/
/-! Negations of the two conjectures in PR 7949, with the same quantifiers,
observation maps, parameter spaces, and Gaussian path laws. Only the definition
modules are imported. The conjectures themselves are not assumed. -/

namespace Arxiv.«2608.13224»
open MeasureTheory TimeSeries.Autoregression

theorem not_stock_identified_set :
    ¬ (∀ {p q : ℕ} (_hp : 0 < p) (_hq : 0 < q)
    (θ : Parameter p) (_hstationary : θ.IsStationary) (_hexact : θ.HasExactOrder)
    (_hroots : θ.HasDistinctPoweredRoots q) (μ : Measure Path) (_hμ : IsGaussianARLaw θ μ),
    stockIdentifiedSet p q μ = if Even q then {θ, θ.signFlip} else {θ}) := by
  intro claim
  obtain ⟨θ,ψ,μ,ν,hs,he,hr,hl,hs',_,_,hl',eq,hv,_⟩ := Noise.stock_bad
  have member : ψ ∈ stockIdentifiedSet 5 3 μ := ⟨hs',ν,hl',eq.symm⟩
  have answer := @claim 5 3 (by decide) (by decide) θ hs he hr μ hl
  rw [ite_eq_right (show ¬ Even (3 : ℕ) by rintro ⟨k,hk⟩; omega)] at answer
  rw [answer,Set.mem_singleton_iff] at member
  exact hv (congrArg Parameter.innovationVariance member.symm)

theorem not_flow_identified_set :
    ¬ (∀ {p q : ℕ} (_hp : 0 < p) (_hq : 0 < q)
    (θ : Parameter p) (_hstationary : θ.IsStationary) (_hexact : θ.HasExactOrder)
    (_hroots : θ.HasDistinctPoweredRoots q) (μ : Measure Path) (_hμ : IsGaussianARLaw θ μ),
    flowIdentifiedSet p q μ = {θ}) := by
  intro claim
  obtain ⟨θ,ψ,μ,ν,hs,he,hr,hl,hs',_,_,hl',eq,hv,_⟩ := Noise.flow_bad
  have member : ψ ∈ flowIdentifiedSet 4 3 μ := ⟨hs',ν,hl',eq.symm⟩
  rw [@claim 4 3 (by decide) (by decide) θ hs he hr μ hl,Set.mem_singleton_iff] at member
  exact hv (congrArg Parameter.innovationVariance member.symm)

end Arxiv.«2608.13224»

namespace ExactTypes

open MeasureTheory TimeSeries.Autoregression

-- Retain the original names of all hypotheses in the negated telescope.
set_option linter.unusedVariables false in
theorem reject_stock_identified_set :
    ¬ (∀ {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (θ : Parameter p) (hstationary : θ.IsStationary) (hexact : θ.HasExactOrder)
    (hroots : θ.HasDistinctPoweredRoots q) (μ : Measure Path) (hμ : IsGaussianARLaw θ μ),
    stockIdentifiedSet p q μ = if Even q then {θ, θ.signFlip} else {θ}) :=
  Arxiv.«2608.13224».not_stock_identified_set

#print axioms reject_stock_identified_set

-- Retain the original names of all hypotheses in the negated telescope.
set_option linter.unusedVariables false in
theorem reject_flow_identified_set :
    ¬ (∀ {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (θ : Parameter p) (hstationary : θ.IsStationary) (hexact : θ.HasExactOrder)
    (hroots : θ.HasDistinctPoweredRoots q) (μ : Measure Path) (hμ : IsGaussianARLaw θ μ),
    flowIdentifiedSet p q μ = {θ}) :=
  Arxiv.«2608.13224».not_flow_identified_set

#print axioms reject_flow_identified_set

end ExactTypes
