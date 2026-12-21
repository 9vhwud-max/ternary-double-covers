import Ternary.BeaconCutEdges

/-! Lower bound for any box representation of a binary odd-hit tensor.
The seven child bounds are coupled by four degree parities. -/
namespace Ternary.BeaconCut
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Chart Lower SupportCode AuroraDense
open scoped Classical
variable {n d : Nat}


def parityUp (k r : Nat) := k + (k+r)%2

private theorem parity_ok {k r v : Nat} (h : k ≤ v) (p : v%2 = r%2) :
    parityUp k r ≤ v := by
  unfold parityUp;omega

private def both (f : Nat → Nat) := min (f 0) (f 1)

private theorem either (f : Nat → Nat) (v : Nat) :
    both f ≤ f (v%2) := by
  rcases (show v%2=0 ∨ v%2=1 by omega) with h|h <;> rw [h]
  · exact Nat.min_le_left _ _
  · exact Nat.min_le_right _ _

def pay (S : Cut → Nat) (P : Fin 3 → Nat) (t a b c : Nat) :=
  let x := parityUp (S none) t + parityUp (S (some 0)) a +
    parityUp (S (some 1)) b + parityUp (S (some 2)) c
  let y := parityUp (P 0) (t+a) + parityUp (P 1) (t+b) + parityUp (P 2) (t+c)
  (max x y + 1)/2

def coupled (S : Cut → Nat) (P : Fin 3 → Nat) :=
  both fun t => both fun a => both fun b => both fun c => pay S P t a b c

theorem coupled_le (S : Cut → Nat) (P : Fin 3 → Nat) (s : Cut → Nat) (p : Fin 3 → Nat)
    (m : Nat) (b : ∀ u, S u ≤ s u) (d : ∀ a, P a ≤ p a)
    (bs : sum4 s = 2*m) (bp : sum3 p = 2*m)
    (e : ∀ a, p a%2=(s none + s (some a))%2) :
    coupled S P ≤ m := by
  unfold coupled
  refine Nat.le_trans (either _ (s none)) ?_
  refine Nat.le_trans (either _ (s (some 0))) ?_
  refine Nat.le_trans (either _ (s (some 1))) ?_
  refine Nat.le_trans (either _ (s (some 2))) ?_
  have q (u) := parity_ok (b u) (r:=s u % 2) (by omega)
  have r (a) := parity_ok (d a) (r:=s none % 2 + s (some a) % 2) (by rw [e,←Nat.add_mod])
  have := q none;have := q (some 0);have := q (some 1);have := q (some 2)
  have := r 0;have := r 1;have := r 2
  simp only [sum4,sum3,pay] at bs bp ⊢
  omega

theorem four_le (S : Cut → Nat) (P : Fin 3 → Nat) :
    sum4 S ≤ 2*coupled S P := by
  have g (f : Nat → Nat) (h : ∀ t, sum4 S ≤ 2*f t) : sum4 S ≤ 2*both f := by
    unfold both;have := h 0;have := h 1;omega
  unfold coupled
  apply g;intro t;apply g;intro a;apply g;intro b;apply g;intro c
  simp only [pay,sum4,sum3,parityUp];omega

def tariff : {d : Nat} → (Window d → Nat) → Nat
  | 0, q => q () % 2
  | d+1, q => coupled
      (fun u => tariff (d:=d) (fun y => q (u,y)))
      (fun a => tariff (d:=d) (fun y => q (none,y) + q (some a,y)))

theorem tariff_le (L : List (Box d)) (q : Window d → Nat)
    (h : ∀ y, q y%2 = count L y%2) : tariff q ≤ L.length := by
  induction d with
  | zero =>
    rw [tariff]
    refine Nat.le_trans (Nat.le_of_eq (h _)) ?_
    have s : count L () = L.length := by
      change total L (fun _ => 1) = L.length
      rw [total_const,Nat.one_mul]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_of_eq s)
  | succ d ih =>
    rw [tariff]
    refine coupled_le _ _ (fun u => (oddSlice L 0 u).length)
      (fun a => (branch L 0 a).length) _ ?_ ?_
      (oddSlice_sizes _ _) (branch_sizes _ _) (linked _ _)
    · intro u;apply ih;intro y;rw [oddSlice_count]
      cases d <;> exact h _
    · intro a;apply ih;intro y;rw [branch_count]
      have z (u : Cut) : q (u,y) % 2 = count L (extendAt y 0 u)%2 := by
        cases d <;> exact h _
      have := z none;have := z (some a);omega

theorem tariff_mass (q : Window d → Nat) :
    census 1 1 (fun y => q y%2) ≤ 2^d * tariff q := by
  induction d with
  | zero => simp [census,tariff]
  | succ d ih =>
    rw [tariff,census,Nat.pow_succ,Nat.mul_assoc]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (four_le _ _))
    have k (u : Cut) := ih (fun y => q (u,y))
    have := k none;have := k (some 0);have := k (some 1);have := k (some 2)
    simp only [sum4,sum3,Nat.mul_add,Nat.one_mul,census_add];omega

end Ternary.BeaconCut
