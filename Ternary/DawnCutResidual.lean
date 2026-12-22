import Ternary.DawnCutShadow
import Ternary.CometIndCut

/-! Cancel all edges touching marked vertices before paying
for odd degrees on the remaining graph. -/
namespace Ternary.DawnCut
open Active Active.Refine Lower Chart SupportCode Beacon CometInd CometCore
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 1700000
variable {d : Nat} {L : List (Box d)} {x : Window d}

variable {k : Nat} {p : Box d → Box d → Nat}

def bright (x : Window d) (b c : Box d) :=
  if oddHit x b = 1 ∧ oddHit x c = 1 then lit x b c else 0

def residue (L : List (Box d)) (x : Window d) (b : Box d) :=
  total L (silent x b) % 2

def boundary (L : List (Box d)) (x : Window d) := total L (residue L x)

def isolated (L : List (Box d)) := census 1 1 fun x => duos L (bright x)
def bulk (L : List (Box d)) := census 1 1 fun x => duos L (silent x)
def excess (L : List (Box d)) := census 1 1 (boundary L)

theorem sym (x : Window d) (b c : Box d) : silent x b c = silent x c b := by
  rw [silent,silent,litSwap];simp only [and_comm]

theorem diag (x : Window d) (b : Box d) : silent x b b = 0 := by
  by_cases h : oddHit x b = 0
  · simp only [silent,h,lit,loop,true_and,ite_true];exact h
  simp [silent,h]

theorem remainder (h : Double L) (x : Window d) :
    (duos L (bright x) + duos L (silent x)) % 2 = 1 := by
  have y := cutParity h (oddHit x) (fun b => by unfold oddHit;omega) x
  have d1 : charge (oddHit x) L x = count L x := by
    have b (c) : oddHit x c * oddHit x c = oddHit x c := by
      rcases (show oddHit x c = 0 ∨ oddHit x c = 1 by unfold oddHit;omega) with g|g <;> rw [g] <;> rfl
    unfold charge count
    simp only [b]
  have d2 : duos L (repair (oddHit x) x) = duos L (bright x) + duos L (silent x) := by
    have f (a c : Box d) : repair (oddHit x) x a c = bright x a c + silent x a c := by
      rcases (show oddHit x c = 0 ∨ oddHit x c = 1 by unfold oddHit;omega) with g|g <;>
        rcases (show oddHit x a = 0 ∨ oddHit x a = 1 by unfold oddHit;omega) with z|z <;>
        simp [repair,bright,silent,g,z]
    suffices ∀ A : List (Box d), duos A (repair (oddHit x) x) =
          duos A (bright x) + duos A (silent x) from this L
    intro A
    induction A with
    | nil => rfl
    | cons b A ih => rw [duos,duos,duos,funext (f b),total_plus,ih];omega
  rw [d1,d2,markedParity (fun t => Or.inr (h t))] at y
  omega

theorem hand (L : List (Box d)) (x : Window d) (p : Box d → Nat) :
    total L (fun b => p b * total L (silent x b)) =
      duos L (fun b c => (p b+p c)*silent x b c) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have r (c) : p c * total (b::L) (silent x c) =
        p c * silent x b c + p c * total L (silent x c) := by
      rw [total_cons,Nat.mul_add,sym x c b]
    have e : total L (fun c => (p b+p c)*silent x b c) =
        p b * total L (silent x b) + total L (fun c => p c * silent x b c) := by
      simp only [Nat.add_mul,total_plus,total_scale]
    rw [total_cons,funext r,total_plus,ih,total_cons,Nat.mul_add,duos,e,diag,Nat.mul_zero]
    omega

theorem evenBoundary (L : List (Box d)) (x : Window d) : boundary L x % 2 = 0 := by
  have u := hand L x (fun _ => 1)
  simp only [Nat.one_mul,show 1+1=2 by rfl,scale] at u
  have y := totalMod L (fun b => total L (silent x b))
  rw [u] at y
  change boundary L x % 2 = _ at y
  omega

theorem single (L : List (Box d)) (x : Window d) (j : duos L (silent x) = 1) :
    2 ≤ boundary L x := by
  obtain ⟨b,m,c,n,e,_⟩ := onePair (f:=silent x) (G:=silent x) (L:=L) (by omega)
  have u := rowBudget (sym x) m (diag x b)
  have v := member (silent x b) n
  have w : total L (silent x b)%2 ≤ boundary L x := member (residue L x) m
  have := evenBoundary L x
  omega

theorem debit (h : Double L) (price : TrianglePrice L k p) (x : Window d) :
    5*k ≤ k * (5*duos L (bright x) + duos L (silent x) + 2*boundary L x) +
      2*discounted p L x := by
  have a := remainder h x
  have b := evenBoundary L x
  have c := single L x
  by_cases t : 5 ≤ 5*duos L (bright x) + duos L (silent x) + 2*boundary L x
  · have := Nat.mul_le_mul_left k t
    rw [Nat.mul_comm 5 k];omega
  have g : duos L (silent x) = 3 := by omega
  have z : boundary L x = 0 := by omega
  have kk : k ≤ discounted p L x := by
    refine tripodGeneral (sym x) ?_ ?_ price (fun b _ => diag x b) ?_ g
    · intro i j;unfold silent lit;split <;> omega
    · intro b c v
      apply Classical.byContradiction; intro no
      simp [silent,vanished no x] at v
    · intro b m
      have u : total L (silent x b)%2 ≤ boundary L x := member (residue L x) m
      omega
  rw [g,z,show duos L (bright x) = 0 by omega]
  omega

theorem residualFive (h : Double L) (price : TrianglePrice L k p) :
    5*k*4^d ≤ k * (5*isolated L + bulk L + 2*excess L) + 2*rate p L := by
  have y := census_mono 1 1 (debit h price)
  simp only [census_const,census_add,census_mul,discountedTotal] at y
  exact y

end Ternary.DawnCut
