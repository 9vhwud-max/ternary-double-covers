import Init

/-! Numerical profiles admitted by size, volume and previous prices. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

structure Counts where
  a : Nat
  b : Nat
  c : Nat
  t : Nat
  r : Nat
  z : Nat
deriving DecidableEq, Repr

def Counts.sum (x : Counts) := x.a+x.b+x.c+x.t+x.r+x.z
def Counts.vol (x : Counts) := x.a+2*x.b+4*x.c+8*x.t+16*x.r+32*x.z
def Counts.K (x : Counts) := x.b+2*x.c+3*x.t+4*x.r+5*x.z

def eligible (x : Counts) : Bool :=
  decide (x.K ≤ 127) &&
  decide (6 ≤ 3*x.a+2*x.b) &&
  decide (90 ≤ 15*x.a+14*x.b+6*x.c) &&
  decide (126 ≤ 9*x.a+14*x.b+8*x.c) &&
  decide (690 ≤ 35*x.a+38*x.b+36*x.c+24*x.t) &&
  decide (1438 ≤ 181*x.a+122*x.b+68*x.c+24*x.t) &&
  (x.a != 0 ||
    ((x.b != 3 || (decide (14 ≤ x.c) && decide (52 ≤ 3*x.c+2*x.t))) &&
     (x.b != 5 || decide (11 ≤ x.c)) &&
     (x.b != 7 || decide (6 ≤ x.c))))

/-- Inclusive interval; an inverted interval is empty. -/
def segment (a b : Nat) : List Nat := List.range' a (b+1-a)

theorem segment_in {x a b : Nat} (l : a ≤ x) (u : x ≤ b) : x ∈ segment a b := by
  simp only [segment,List.mem_range'_1]
  omega

def fill (c t r z : Nat) : Counts :=
  ⟨2*c+6*t+14*r+30*z-404,445-(3*c+7*t+15*r+31*z),c,t,r,z⟩

/-- Use size and volume to determine ranks zero and one.
At fixed t,r,z the lower bound k on the incidence sum cuts off c from above. -/
def profiles (k : Nat) :=
  (segment 0 14).flatMap fun z =>
    (segment 0 ((445-31*z)/15)).flatMap fun r =>
      (segment 0 ((445-31*z-15*r)/7)).flatMap fun t =>
        let lo := 202-15*z-7*r-3*t
        let hi := min ((445-31*z-15*r-7*t)/3) (445-26*z-11*r-4*t-k)
        if hi < lo then [] else
          ((segment lo hi).map fun c => fill c t r z).filter fun x =>
            decide (k ≤ x.K) && eligible x

theorem profiles_in {x : Counts} {k : Nat} (s : x.sum=41) (v : x.vol=486)
    (l : k ≤ x.K) (e : eligible x=true) : x ∈ profiles k := by
  obtain ⟨a,b,c,t,r,z⟩ := x
  simp only [Counts.sum,Counts.vol,Counts.K] at s v l
  have h : b+3*c+7*t+15*r+31*z=445 := by omega
  unfold profiles
  refine List.mem_flatMap.mpr ⟨z,segment_in (by omega) (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨r,segment_in (by omega) (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨t,segment_in (by omega) (by omega),?_⟩
  dsimp only
  rw [ite_eq_right (by omega)]
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨c,segment_in (by omega) (by omega),?_⟩,
    by rw [Bool.and_eq_true]; exact ⟨decide_eq_true l,e⟩⟩
  have A : 2*c+6*t+14*r+30*z-404 = a := by omega
  have B : 445-(3*c+7*t+15*r+31*z) = b := by omega
  simp only [fill,A,B]

end Ternary.Thorn
