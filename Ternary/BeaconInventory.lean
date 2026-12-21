import Ternary.BeaconCover

namespace Ternary.Beacon
open Active Active.Refine Stream Lower Chart SupportCode
open Active.Refine.Foot Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 2200000
variable {d : Nat} {L : List (Box d)} {i : Fin d} {r : Nat} {x : Window d}

variable {F : Box d → Nat} {G : Box d → Box d → Nat}

def jointSize (b c : Box d) := census 1 1 fun x => oddHit x b * oddHit x c

def expense (L : List (Box d)) (F : Box d → Nat) (G : Box d → Box d → Nat) :=
  2^d*total L F + duos L (fun b c => jointSize b c * G b c)

private theorem singlesAt (L : List (Box d)) (F : Box d → Nat) (x : Window d) :
    total (atPoint L x) F = total L (fun b => oddHit x b * F b) := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    unfold atPoint at *
    by_cases m : oddHit x b = 1
    · simp [m,ih]
    have z : oddHit x b = 0 := by unfold oddHit at *;omega
    simp [z,ih]

private theorem pairsAt (G : Box d → Box d → Nat) (L : List (Box d)) :
    census 1 1 (fun x => duos (atPoint L x) G) =
      duos L (fun b c => jointSize b c * G b c) := by
  induction L with
  | nil => simp [atPoint,duos,census_const]
  | cons b l ih =>
    have p (x : Window d) : duos (atPoint (b::l) x) G =
        total l (fun c => G b c*(oddHit x b * oddHit x c)) + duos (atPoint l x) G := by
      by_cases e : oddHit x b = 1
      · have y : atPoint (b::l) x = b::atPoint l x := by simp [atPoint,e]
        simp only [y,duos,singlesAt,e,Nat.one_mul,Nat.mul_comm (G b _)]
      have z : oddHit x b = 0 := by unfold oddHit at *;omega
      simp [atPoint,z,total_const]
    rw [funext p,census_add,ih,census_total 1 1 l
      (fun x c => G b c*(oddHit x b*oddHit x c)),duos]
    simp only [census_mul,jointSize]
    simp only [Nat.mul_comm (G b _)]

theorem invoice (L : List (Box d)) (F : Box d → Nat) (G : Box d → Box d → Nat) :
    census 1 1 (rent L F G) ≤ expense L F G := by
  have e (x : Window d) : rent L F G x ≤
      total L (fun b => oddHit x b * F b) + duos (atPoint L x) G := by
    rw [rent,singlesAt];exact Nat.add_le_add_left (Nat.div_le_self _ _) _
  have p := census_mono 1 1 e
  rw [census_add,pairsAt,census_total 1 1 L (fun x b => oddHit x b * F b)] at p
  simp only [Nat.mul_comm _ (F _),census_mul,odd_count] at p
  simpa only [expense,Nat.mul_comm (F _) (2^d),total_scale] using p

/-- Exact payment estimate in arbitrary dimension. There is no SCC bound. -/
theorem unrestricted (h : Double L) (a : Fees L F G) :
    6*4^d + 6*census 1 1 (Stream.heavy L) +
      3*census 1 1 (fun x => count L x - 4) + 6*census 1 1 (idle L) ≤
      6*(2^d*L.length) + expense L F G := by
  have := localBound h a
  have := invoice L F G
  omega

theorem pooled (h : Double L) (a : Fees L F G)
    (s : expense L F G ≤ 6*census 1 1 (Stream.heavy L) +
      3*census 1 1 (fun x => count L x - 4) + 6*census 1 1 (idle L)) :
    2^d ≤ L.length := by
  have := unrestricted h a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

end Ternary.Beacon
