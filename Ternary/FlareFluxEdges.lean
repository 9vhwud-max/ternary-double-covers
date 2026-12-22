import Ternary.EmberJoint

/-! Internal and cross incidences of three lists on a projection line.
The lists may contain repetitions. -/
namespace Ternary.FlareFlux
open Lower Chart SupportCode CometInd CometCore DawnMix EmberPattern EmberLedger Active Active.Refine Beacon
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat}

abbrev Kernel (d : Nat) := Box d → Box d → Nat
abbrev Triple (d : Nat) := I → List (Box d)

def bridge (U V : List (Box d)) (f : Kernel d) :=
  total U (fun b => total V (f b))

def across (L : Triple d) (f : Kernel d) :=
  bridge (L 0) (L 1) f + bridge (L 0) (L 2) f + bridge (L 1) (L 2) f

theorem bridgePrice (U V : List (Box d)) :
    census 1 1 (fun x => bridge U V (lit x)) = 2^d * bridge U V adj := by
  unfold bridge
  rw [census_total 1 1 U (fun x b => total V (lit x b))]
  have t (b : Box d) : census 1 1 (fun x => total V (lit x b)) = 2^d * total V (adj b) := by
    rw [census_total 1 1 V (fun x => lit x b)]
    simp only [amount,total_scale]
  simp only [t,total_scale]

theorem acrossPrice (L : Triple d) :
    census 1 1 (fun x => across L (lit x)) = 2^d * across L adj := by
  simp only [across,census_add,bridgePrice,Nat.mul_add]

theorem acrossParity (U V : List (Box d)) (x : Window d) :
    mass x (fun t => tally U t * tally V t) % 2 = bridge U V (lit x) % 2 := by
  have row (b : Box d) : mass x (fun t => hit b t * tally V t) % 2 =
      total V (lit x b) % 2 := by
    induction V with
    | nil =>
      have t := mass_mul x 0 (fun _ => 1)
      simpa [tally] using congrArg (·%2) t
    | cons c V ih =>
      have h (t) : tally (c::V) t = hit c t + tally V t := by rfl
      simp only [h,Nat.mul_add,mass_add,total_cons,lit,trace] at ih ⊢
      unfold inter
      omega
  induction U with
  | nil =>
    have t := mass_mul x 0 (fun _ => 1)
    simpa [tally,bridge] using congrArg (·%2) t
  | cons b U ih =>
    have h (t) : tally (b::U) t = hit b t + tally U t := by rfl
    simp only [h,Nat.add_mul,mass_add,total_cons,bridge] at ih ⊢
    have := row b
    omega

theorem withinParity (U : List (Box d)) (x : Window d) :
    mass x (fun t => (tally U t * tally U t - tally U t)/2) % 2 =
    duos U (lit x) % 2 := by
  have bit (n a : Nat) (h : a=0 ∨ a=1) :
      ((a+n)*(a+n)-(a+n))/2 = a*n + (n*n-n)/2 := by
    rcases h with rfl|rfl
    · simp
    · have v : (1+n)*(1+n) = 1+n+n+n*n := by grind
      have t : n ≤ n*n := by
        cases n with
        | zero => decide
        | succ n => rw [Nat.mul_succ];omega
      omega
  induction U with
  | nil =>
    have t := mass_mul x 0 (fun _ => 1)
    simpa [tally,duos] using congrArg (·%2) t
  | cons b U ih =>
    have h (t) : (tally (b::U) t * tally (b::U) t - tally (b::U) t)/2 =
        hit b t * tally U t + (tally U t * tally U t - tally U t)/2 :=
      bit (tally U t) (hit b t) (hitBit b t)
    have z := acrossParity [b] U x
    simp only [tally,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,bridge,total_cons,total_nil] at z
    simp only [h,mass_add,duos]
    change mass x (fun t => hit b t * tally U t) % 2 = total U (lit x b) % 2 at z
    omega

end Ternary.FlareFlux
