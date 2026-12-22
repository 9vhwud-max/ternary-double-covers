import Ternary.DawnCutTripod

/-! Root-sensitive odd loads. An edge of the marked graph need not
have any marked end. Its parity is the trace of the actual overlap. -/
namespace Ternary.DawnCut
open Active Active.Refine Lower Chart SupportCode Beacon CometInd CometCore
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 1700000
variable {d : Nat} {L : List (Box d)} {x : Window d}

variable {V : List (Box d)} {k : Nat} {p : Box d → Box d → Nat}

private theorem rowT (h : Twice L) (b : Box d) (hb : b ∈ L) (x : Window d) :
    total L (trace x b) = 2*vol x b := by
  have a (T : List (Box d)) :
      total T (trace x b) = mass x (fun t => hit b t * tally T t) := by
    induction T with
    | nil =>
      have y := mass_mul x 0 (fun _ => 1)
      simpa [tally] using y.symm
    | cons c T ih =>
      have y (t) : tally (c::T) t = hit c t + tally T t := by simp [tally]
      simp only [y,Nat.mul_add,mass_add,total_cons,ih,trace];rfl
  have z (t) : hit b t * tally L t = 2*hit b t := by
    have u : hit b t ≤ tally L t := member (fun c => hit c t) hb
    have := h t
    rcases hitBit b t with e|e <;> rw [e] <;> simp <;> omega
  rw [a,funext z,mass_mul,mass_hit]


theorem rowZero (h : Twice L) (b : Box d) (m : b ∈ L) (x : Window d) :
    total L (lit x b) % 2 = 0 := by
  have w := totalMod L (trace x b)
  rw [rowT h b m] at w
  change total L (lit x b) % 2 = _ at w
  omega

private theorem addCount (L V : List (Box d)) (x : Window d) :
    count (L++V) x = count L x + count V x := by
  induction L with
  | nil => simp [count]
  | cons b A ih => simp only [count,List.cons_append,total_cons] at *; omega

private theorem countSmall (V : List (Box d)) (x : Window d) :
    count V x ≤ V.length := by
  unfold count
  have p := total_le V (oddHit x) (fun _ => 1) (fun b _ => by unfold oddHit;omega)
  rw [total_const,Nat.one_mul] at p
  exact p

theorem markedParity (h : Twice L) (x : Window d) :
    count L x % 2 = 0 := (totalMod L (vol x)).trans (even h x)

theorem rootParity (h : Rooted L V) (x : Window d) :
    CometCore.load L x = (duos (L++V) (lit x) + count V x) % 2 := by
  have f : tally (L++V) = fun t => 2*(inner L t + tally V t) := by
    funext t
    have a : tally (L++V) t = tally L t + tally V t := by simp [tally]
    have := h.odd t;unfold inner; omega
  have a := totalMod V (vol x)
  change count V x % 2 = _ at a
  have w := edgeBit (close h) x
  rw [bit,←mass_tally,f,mass_mul,mass_add,mass_tally] at w
  unfold CometCore.load;omega

private theorem noEdges (h : Twice L) (j : duos L (lit x) = 0) : count L x = 0 := by
  have u (b : Box d) (m : b ∈ L) : oddHit x b = 0 := by
    have a := rowZero h b m x
    have t := incident m x
    have y := member (lit x b) m
    rw [lit,loop] at y
    unfold oddHit at *;omega
  have y := total_le L (oddHit x) (fun _ => 0) (fun b m => Nat.le_of_eq (u b m))
  rw [total_const,Nat.zero_mul] at y
  exact Nat.eq_zero_of_le_zero y

/-- One edge with a root mark does not contribute to the desired CometCore.load.
In particular one never needs to add the root as a separate paid box. -/
theorem localThree (h : Rooted L V) (x : Window d) :
    3*CometCore.load L x ≤ duos (L++V) (lit x) + count L x := by
  have a := localCost (close h) x
  rw [←edgeBit (close h),addCount] at a
  have b := markedParity (close h) x
  rw [addCount] at b
  have := rootParity h x
  have := h.width
  have := countSmall V x
  by_cases e : duos (L++V) (lit x) = 0
  · have := noEdges (close h) e
    rw [addCount] at this;omega
  omega

theorem tripleAtZero (h : Twice L) (price : TrianglePrice L k p)
    (j : duos L (lit x) = 3) (z : count L x = 0) : k ≤ Paid p L x := by
  apply tripod price _ (fun b m => rowZero h b m x) j
  intro b m
  have a : oddHit x b ≤ count L x := member (oddHit x) m
  rw [lit,loop]
  exact Nat.eq_zero_of_le_zero (Nat.le_trans a (Nat.le_of_eq z))

theorem localFive (h : Rooted L V) (price : TrianglePrice (L++V) k p)
    (x : Window d) :
    5*k*CometCore.load L x ≤ k * (duos (L++V) (lit x) + 2*count L x + count V x) +
      2*Paid p (L++V) x := by
  have a := localThree h x
  have b := markedParity (close h) x
  rw [addCount] at b
  have := rootParity h x
  have := h.width
  have := countSmall V x
  by_cases e : 5*CometCore.load L x ≤ duos (L++V) (lit x) + 2*count L x + count V x
  · have q := Nat.mul_le_mul_left k e
    rw [Nat.mul_left_comm k 5,←Nat.mul_assoc] at q
    omega
  have t : duos (L++V) (lit x) = 3 := by omega
  have s : count L x = 0 := by omega
  have v : count V x = 0 := by omega
  have w := tripleAtZero (close h) price t (by rw [addCount,s,v])
  rw [t,s,v,show CometCore.load L x = 1 by omega,Nat.mul_one]
  omega

theorem three (h : Rooted L V) : 3*CometCore.bill L ≤ 2^d * (CometInd.edges (L++V) + L.length) := by
  have a := census_mono 1 1 (localThree h)
  rw [census_mul,census_add,liveCount,census_count,←Nat.mul_add] at a
  exact a

theorem five (h : Rooted L V) (price : TrianglePrice (L++V) k p) :
    5*k*CometCore.bill L ≤ 2^d * (k * (CometInd.edges (L++V) + 2*L.length + V.length) +
      2*budget p (L++V)) := by
  have a := census_mono 1 1 (localFive h price)
  simp only [census_mul,census_add,liveCount,census_count,priceTotal] at a
  unfold CometCore.bill
  grind

end Ternary.DawnCut
