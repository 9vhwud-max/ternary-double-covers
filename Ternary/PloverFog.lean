import Ternary.PloverHull

/-! The ternary mixing operator never changes a star. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

/-- Change a letter but never change the star set. -/
def turn (v : Window d) (i : Fin d) (z : Fin 3) :=
  put v i (if axis v i = none then none else some z)

def mist (a : Nat) (i : Fin d) (f : Weight d) : Weight d :=
  fun v => (a-1)^2*f v + a*sum3 (fun z => f (turn v i z))

def fog (a : Nat) : List (Fin d) → Weight d → Weight d
  | [], f => f
  | i::l, f => mist a i (fog a l f)

theorem turn_comm (v : Window d) {i j : Fin d} (ne : i≠j) (z t : Fin 3) :
    turn (turn v i z) j t = turn (turn v j t) i z := by
  unfold turn
  rw [axis_put_other _ i j _ ne,axis_put_other _ j i _ (Ne.symm ne),put_comm _ i j _ _ ne]

theorem turn_flip (b : Box d) (v : Window d) {i j : Fin d} (ne : i≠j) (z : Fin 3) :
    turn (flip b v i) j z = flip b (turn v j z) i := by
  unfold turn Chart.flip
  rw [axis_put_other _ i j _ ne,axis_put_other _ j i _ (Ne.symm ne),put_comm _ i j _ _ ne]

theorem fog_add (a : Nat) (J : List (Fin d)) (f g : Weight d) :
    fog a J (fun v => f v+g v) = fun v => fog a J f v + fog a J g v := by
  induction J with
  | nil => rfl
  | cons i l ih => funext v; simp only [fog,ih,mist,sum3]; grind

theorem fog_total (a : Nat) (J : List (Fin d)) (L : List (Box d)) (f : Box d → Weight d) :
    fog a J (fun v => total L (fun x => f x v)) =
      fun v => total L (fun x => fog a J (f x) v) := by
  induction L with
  | nil =>
    induction J with
    | nil => rfl
    | cons i l ih => rw [fog,ih]; funext v; simp [mist,sum3]
  | cons u l ih => simp only [total_cons,fog_add,ih]

theorem reweight {a : Nat} (ha : 1 ≤ a) : (a-1)^2 + 3*a = fogMass a := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [show 1+n-1=n by omega]
  unfold fogMass; grind

theorem mist_bound {a : Nat} (ha : 1 ≤ a) (P Q : Nat) (c : Window d) {i : Fin d}
    (hi : i∈I) (f : Weight d) :
    panel P Q I c (mist a i f) ≤ fogMass a * panel P Q I c f := by
  have hg (v : Window d) (z : Fin 3) : gate I c (child v i z) = gate I c v :=
    gate_invariant ((same I v).update hi _) c
  have he := reweight ha
  unfold panel
  rw [←census_mul]
  apply grouped P Q i
  · intro v h
    have ht (z : Fin 3) : turn v i z = v := by
      simp only [turn,h,ite_true]
      simpa only [h] using put_back v i
    simp only [mist,sum3,ht]
    rw [←he]
    exact Nat.le_of_eq (by grind)
  · intro v _
    have hx (u z : Fin 3) : turn (child v i u) i z = child v i z := by
      simp [turn,child,put_twice,axis_put_self]
    simp only [mist,sum3,hg,hx]
    rw [←he]
    exact Nat.le_of_eq (by grind)

theorem fog_bound {a : Nat} (ha : 1 ≤ a) (P Q : Nat) (c : Window d) (hj : J ⊆ I)
    (f : Weight d) :
    panel P Q I c (fog a J f) ≤ fogMass a^J.length * panel P Q I c f := by
  induction J with
  | nil => simp [fog]
  | cons i l ih =>
    have ht : i∈I := hj List.mem_cons_self
    have hl : l ⊆ I := fun _ hz => hj (List.mem_cons_of_mem _ hz)
    rw [fog,List.length_cons,Nat.pow_succ]
    apply Nat.le_trans (mist_bound ha P Q c ht _)
    have := Nat.mul_le_mul_left (fogMass a) (ih hl)
    grind

end Ternary.Plover
