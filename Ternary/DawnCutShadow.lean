import Ternary.DawnCutBill

/-! The triangle surcharge is due only on a marked edge neither
of whose endpoints is marked. Price those edges separately. -/
namespace Ternary.DawnCut
open Active Active.Refine Lower Chart SupportCode Beacon CometInd CometCore
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 1700000
variable {d : Nat} {L : List (Box d)} {x : Window d}

variable {V : List (Box d)} {k : Nat} {p : Box d → Box d → Nat}

def silent (x : Window d) (b c : Box d) :=
  if oddHit x b = 0 ∧ oddHit x c = 0 then lit x b c else 0

def shadow (b c : Box d) := census 1 1 fun x => silent x b c

def rate (p : Box d → Box d → Nat) (L : List (Box d)) :=
  duos L fun b c => p b c * shadow b c

def discounted (p : Box d → Box d → Nat) (L : List (Box d)) (x : Window d) :=
  duos L fun b c => p b c * silent x b c

theorem discountedTotal (p : Box d → Box d → Nat) (L : List (Box d)) :
    census 1 1 (discounted p L) = rate p L := by
  unfold discounted rate
  rw [allPairs (fun x b c => p b c * silent x b c)]
  simp only [census_mul,shadow]

private theorem subsetLe {T : List (Box d)} (sub : ∀ b ∈ T, b ∈ L)
    {f g : Box d → Box d → Nat} (pay : ∀ b ∈ L, ∀ c ∈ L, f b c ≤ g b c) :
    duos T f ≤ duos T g := by
  induction T with
  | nil => simp [duos]
  | cons b A ih =>
    rw [duos,duos]
    have u := sub b (List.mem_cons_self ..)
    have v (c) (m : c ∈ A) := sub c (List.mem_cons_of_mem _ m)
    exact Nat.add_le_add (total_le A _ _ (fun c m => pay b u c (v c m))) (ih v)

theorem cheaper (p : Box d → Box d → Nat) (L : List (Box d)) :
    rate p L ≤ 2^d * budget p L := by
  rw [←discountedTotal,←priceTotal]
  apply census_mono
  intro x
  apply subsetLe (L:=L) (fun _ m => m)
  intro b _ c _
  apply Nat.mul_le_mul_left
  unfold silent;split <;> omega

private theorem priceAtHole (h : Twice L) (price : TrianglePrice L k p)
    (three : duos L (lit x) = 3) (hole : count L x = 0) : k ≤ discounted p L x := by
  apply Nat.le_trans (tripleAtZero h price three hole)
  apply subsetLe (L:=L) (fun _ m => m)
  intro b m c n
  have a : oddHit x b ≤ count L x := member (oddHit x) m
  have y : oddHit x c ≤ count L x := member (oddHit x) n
  simp [silent,show oddHit x b = 0 by omega,show oddHit x c = 0 by omega]

private theorem oneEnded {b c : Box d} (h : Twice L) (m : b ∈ L) (n : c ∈ L)
    (p : lit x b c ≠ 0) (s : duos L (lit x) = 1) : oddHit x b = 1 := by
  have := member (lit x b) n
  have := incident m x
  have := rowZero h b m x
  unfold oddHit at *;omega

private theorem oneBudget (h : Twice L) (j : duos L (lit x) = 1) :
    1 ≤ duos L (capacity x) := by
  rw [←j]
  apply subsetLe (L:=L) (fun _ m => m)
  intro b m c n
  by_cases z : lit x b c = 0
  · omega
  have l : live b c := Classical.byContradiction (fun v => z (vanished v x))
  have u := oneEnded h m n z j
  have v := oneEnded h n m (by rw [litSwap];exact z) j
  simp [capacity,adj,l,u,v]
  unfold lit;omega

noncomputable def joint (L : List (Box d)) :=
  duos L fun b c => adj b c * jointSize b c

theorem jointTotal (L : List (Box d)) :
    census 1 1 (fun x => duos L (capacity x)) = joint L := by
  rw [allPairs]
  simp only [capacity,census_mul,jointSize,joint]

theorem sharpLocal (h : Rooted L V) (price : TrianglePrice (L++V) k p)
    (x : Window d) :
    5*k*CometCore.load L x ≤ k * (duos (L++V) (lit x) + count L x +
      2*count V x + 2*duos (L++V) (capacity x)) + 2*discounted p (L++V) x := by
  have a := localThree h x
  have b := markedParity (close h) x
  rw [show count (L++V) x = count L x + count V x by
    simp [count,total]] at b
  have := rootParity h x
  have := h.width
  have : count V x ≤ V.length := by
    have y := total_le V (oddHit x) (fun _ => 1) (fun b _ => by unfold oddHit;omega)
    rw [total_const,Nat.one_mul] at y
    exact y
  have o : duos (L++V) (lit x) = 1 → 1 ≤ duos (L++V) (capacity x) :=
    oneBudget (x:=x) (close h)
  by_cases e : 5*CometCore.load L x ≤ duos (L++V) (lit x) + count L x +
      2*count V x + 2*duos (L++V) (capacity x)
  · have q := Nat.mul_le_mul_left k e
    rw [Nat.mul_left_comm k 5,←Nat.mul_assoc] at q
    omega
  have t : duos (L++V) (lit x) = 3 := by omega
  have s : count L x = 0 := by omega
  have v : count V x = 0 := by omega
  have w := priceAtHole (close h) price t (by
    rw [show count (L++V) x = count L x + count V x by simp [count,total],s,v])
  rw [t,s,v,show CometCore.load L x = 1 by omega,Nat.mul_one,Nat.mul_add k]
  omega

theorem sharp (h : Rooted L V) (price : TrianglePrice (L++V) k p) :
    5*k*CometCore.bill L ≤ k * (2^d*(CometInd.edges (L++V) + L.length + 2*V.length) +
      2*joint (L++V)) + 2*rate p (L++V) := by
  have a := census_mono 1 1 (sharpLocal h price)
  simp only [census_mul,census_add,liveCount,census_count,jointTotal,discountedTotal] at a
  unfold CometCore.bill
  grind

end Ternary.DawnCut
