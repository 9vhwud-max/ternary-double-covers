import Ternary.DawnCutResidual

/-! Locate the cancelled endpoints precisely. -/
namespace Ternary.DawnCut
open Active Active.Refine Lower Chart SupportCode Beacon CometInd CometCore
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 1700000
variable {d : Nat} {L : List (Box d)} {x : Window d}


def mixed (x : Window d) (b c : Box d) :=
  if oddHit x b = 0 ∧ oddHit x c = 1 then lit x b c else 0

def arrivals (L : List (Box d)) (x : Window d) (b : Box d) := total L (mixed x b)

def refund (L : List (Box d)) (x : Window d) :=
  total L fun b => arrivals L x b / 2

def pairsSaved (L : List (Box d)) := census 1 1 (refund L)

private theorem oddUnit {b : Box d} (a : oddHit x b = 1) : vol x b = 1 := by
  unfold oddHit at a
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [vol] at *
    rcases overlap_cases x.1 b.1 with e|e|e <;> rw [e] at a ⊢
    · omega
    · rw [Nat.one_mul];rw [Nat.one_mul] at a;exact ih a
    · omega

theorem markDegree (h : Double L) (b : Box d) (m : b ∈ L) (a : oddHit x b = 1) :
    total L (lit x b) = 2 := by
  have z : total L (lit x b) ≤ total L (trace x b) :=
    total_le L _ _ fun c _ => Nat.mod_le _ _
  rw [row h,oddUnit a] at z
  have y := member (lit x b) m
  rw [lit,loop,oddUnit a] at y
  have := rowParity h b x
  omega

private theorem val (x : Window d) (b : Box d) : oddHit x b = 0 ∨ oddHit x b = 1 := by
  unfold oddHit;omega

theorem parityAt (h : Double L) (x : Window d) (b : Box d) :
    residue L x b = arrivals L x b % 2 := by
  have y := rowParity h b x
  rcases val x b with e|e
  · have f (c) : lit x b c = silent x b c + mixed x b c := by
      rcases val x c with t|t <;> simp [silent,mixed,e,t]
    rw [funext f,total_plus] at y
    unfold residue arrivals;omega
  have u : silent x b = mixed x b := by funext c; simp [silent,mixed,e]
  rw [residue,arrivals,u]

theorem paidArrivals (h : Double L) (x : Window d) :
    total L (arrivals L x) = boundary L x + 2*refund L x := by
  have y (b) : arrivals L x b = residue L x b + 2*(arrivals L x b /2) := by
    rw [parityAt h x b];omega
  conv => lhs; rw [funext y,total_plus,total_scale]
  rfl

private theorem sumRows (A : List (Box d)) (g : Box d → Box d → Nat) :
    total A (fun b => total A (g b)) = total A (fun b => g b b) +
      duos A (fun b c => g b c + g c b) := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    have y (c) : total (b::A) (g c) = g c b + total A (g c) := by rw [total_cons]
    rw [total_cons,funext y,total_plus,ih,total_cons,total_cons,duos,total_plus]
    omega

private theorem duoPlus (A : List (Box d)) (g f : Box d → Box d → Nat) :
    duos A (fun b c => g b c + f b c) = duos A g + duos A f := by
  induction A with
  | nil => rfl
  | cons b A ih => simp only [duos,total_plus,ih];omega

private theorem collect (L : List (Box d)) (x : Window d) :
    duos L (fun b c => mixed x b c + mixed x c b) = total L (arrivals L x) := by
  have z (b : Box d) : mixed x b b = 0 := by rcases val x b with e|e <;> simp [mixed,e]
  have y := sumRows L (mixed x)
  simp only [z,total_const,Nat.zero_mul,Nat.zero_add] at y
  exact y.symm

theorem localEdges (h : Double L) (x : Window d) :
    duos L (lit x) = duos L (bright x) + duos L (silent x) +
      boundary L x + 2*refund L x := by
  have y : lit x = fun b c => bright x b c + silent x b c +
      (mixed x b c + mixed x c b) := by
    funext b c
    rcases val x b with e|e <;> rcases val x c with t|t <;>
      simp [bright,silent,mixed,e,t,litSwap x c b]
  rw [y,duoPlus,duoPlus,collect,paidArrivals h];omega

theorem localMarks (h : Double L) (x : Window d) :
    count L x = 2*duos L (bright x) + boundary L x + 2*refund L x := by
  let G := fun b c => oddHit x b * lit x b c
  have a : total L (fun b => total L (G b)) = 2*count L x := by
    have y (b) (m : b ∈ L) : total L (G b) = 2*oddHit x b := by
      unfold G
      rw [total_scale]
      rcases val x b with e|e
      · simp [e]
      rw [markDegree h b m e,Nat.mul_comm]
    unfold count;rw [←total_scale]
    exact Nat.le_antisymm (total_le L _ _ fun b m => Nat.le_of_eq (y b m))
      (total_le L _ _ fun b m => Nat.le_of_eq (y b m).symm)
  have z (b) : G b b = oddHit x b := by
    have v : lit x b b = oddHit x b := by rw [lit,loop];rfl
    unfold G;rw [v];rcases val x b with e|e <;> rw [e] <;> rfl
  have u : (fun b c => G b c + G c b) =
      (fun b c => 2*bright x b c + (mixed x b c + mixed x c b)) := by
    funext b c
    rcases val x b with e|e <;> rcases val x c with t|t <;>
      simp [G,bright,mixed,e,t,litSwap x c b] <;> omega
  rw [sumRows,u,funext z,duoPlus,scale,collect,paidArrivals h] at a
  unfold count at *
  omega

theorem edgesTotal (h : Double L) :
    2^d*CometInd.edges L = isolated L + bulk L + excess L + 2*pairsSaved L := by
  have a := congrArg (census 1 1) (funext (localEdges h))
  rw [liveCount,census_add,census_add,census_add,census_mul] at a
  exact a

theorem marksTotal (h : Double L) :
    2^d*L.length = 2*isolated L + excess L + 2*pairsSaved L := by
  have a := congrArg (census 1 1) (funext (localMarks h))
  rw [census_count,census_add,census_add,census_mul,census_mul] at a
  exact a

end Ternary.DawnCut
