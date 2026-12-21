import Ternary.CometPlane

/-! Use independently certified joint-plane bounds at any collection
of leaves, or retain the older parity/volume bound. -/
namespace Ternary.CometPlane
open Active Chart Lower SupportCode AuroraDense BeaconCut
open scoped Classical
variable {n d k : Nat}
set_option maxHeartbeats 3000000


/-- A finite cut proof with arbitrary certified parity prices. -/
inductive Pays : {d : Nat} → Sketch d → (Window d → Nat) → Nat → Prop where
 | basic {d : Nat} (F : Window d → Nat) : Pays .stop F (chargeLeaf F)
 | joint {d : Nat} {F : Window d → Nat} {k : Nat} (h : Cert F k) : Pays .stop F k
 | split {n : Nat} (i : Fin (n+1)) (R : List (Box n)) (A : Fin 3 → List (Box n))
     (next : Fin 3 → Sketch n) (F : Window (n+1) → Nat) (p : Fin 3 → Nat)
     (child : ∀ a, Pays (next a) (descend i a F R (A a)) (p a)) :
     Pays (.split i R A next) F (R.length + sum3 p)

theorem bound {T : Sketch d} {F : Window d → Nat} (p : Pays T F k)
    (L : List (Box d)) (r : Realizes T L) (e : F = profile L) : k ≤ L.length := by
  induction p with
  | basic F => rw [e];exact leaf_bound _
  | joint h => rw [e] at h;exact h _ (profileRep L)
  | split i R A next F p _ ih =>
    rw [Realizes] at r
    obtain ⟨rfl,a,b⟩ := r
    have s (u) := ih u _ (b u) (by rw [e,a,descend_eq])
    have := s 0;have := s 1;have := s 2
    have t := bin_sum L i
    simp only [sum3,singles] at t ⊢
    omega

theorem cutPrice {L : List (Box d)} {T : Sketch d} (h : Double L) (r : Realizes T L)
    (p : Pays T (fun y => mass y (fun _ => 2)) k) : k ≤ L.length :=
  bound p L r (root h).symm

theorem original {L : List (Box d)} {T : Sketch d} (h : Double L) (r : Realizes T L)
    (p : Pays T (fun y => mass y (fun _ => 2)) k) (a : 2^d ≤ k) : 2^d ≤ L.length :=
  Nat.le_trans a (cutPrice h r p)

theorem dominates (T : Sketch d) (F : Window d → Nat) : Pays T F (charge T F) := by
  induction T with
  | stop => exact Pays.basic _
  | split i R A next ih =>
    rw [charge]
    exact Pays.split i R A next F _ (fun a => ih a _)

end Ternary.CometPlane
