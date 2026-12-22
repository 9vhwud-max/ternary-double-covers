import Ternary.CometCore
import Ternary.FlareCut
import Ternary.FlarePick

/-! An off-slice parity replacement.  The omitted ordinary class
can be used as a joint witness with the masks on the opposite slice. -/
namespace Ternary.GaleLift
open Lower Chart DawnMix EmberPattern CometCore FlareCut FlarePick
set_option maxHeartbeats 1500000
variable {d : Nat} {A B C N : List (Box d)}

/-- Keep cancellations between the off-slice witness and the actual masks. -/
theorem offSlice (h : ∀ t, tally A t + tally B t + 2*tally N t = 2)
    (p : ∀ t, tally A t % 2 = tally C t % 2) :
    2^d*2^d + credit (N++C) ≤ 2^d*(N.length + C.length) + CometCore.bill A + CometCore.bill B := by
  have point (t : Point d) :
      (2*(tally (N++C) t + inner A t + inner B t)) % 4 = 2 % 4 := by
    rw [Cycle.count_join];unfold inner
    have := p t;have := h t;omega
  have localCost (x : Window d) :
      1 ≤ Lower.mass x (tally (N++C)) % 2 + load A x + load B x := by
    have a := congruent x point
    rw [mass_mul,mass_add,mass_add,mass_two] at a
    unfold load;omega
  have a := census_mono 1 1 localCost
  rw [census_const,Nat.one_mul,show 1+3*1=2*2 by rfl,Nat.mul_pow,census_add,census_add] at a
  have b := creditPaid (N++C)
  rw [List.length_append] at b
  unfold w at b;unfold CometCore.bill;omega

def group (L : List (Box (d+1))) (i : Letter) : List (Box d) :=
  EmberAxis.select (EmberAxis.pairAt i) L

private theorem colours (L : List (Box (d+1))) (p : ∀ b ∈ L, size b.1 = 2) :
    tri (fun i => (group L i).length) = L.length ∧
    ∀ t, tally L (0,t) = tally (group L 1) t + tally (group L 2) t ∧
         tally L (1,t) = tally (group L 2) t + tally (group L 0) t ∧
         tally L (2,t) = tally (group L 0) t + tally (group L 1) t := by
  induction L with
  | nil => exact ⟨rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩
  | cons b L ih =>
    obtain ⟨hl,ht⟩ := ih (fun a n => p a (List.mem_cons_of_mem _ n))
    let u (i : Letter) := EmberAxis.pairAt i b.1
    have side (s : Side) (e : size s = 2) :
        tri (fun i => EmberAxis.pairAt i s) = 1 ∧
        s.hit 0 = EmberAxis.pairAt 1 s + EmberAxis.pairAt 2 s ∧
        s.hit 1 = EmberAxis.pairAt 2 s + EmberAxis.pairAt 0 s ∧
        s.hit 2 = EmberAxis.pairAt 0 s + EmberAxis.pairAt 1 s := by
      cases s with
      | one i | omitOne i => revert e i;decide
    obtain ⟨tot,h0,h1,h2⟩ := side b.1 (p b (by simp))
    have join (i) : group (b::L) i = List.replicate (u i) b.2 ++ group L i := by
      simp [group,EmberAxis.select,u]
    constructor
    · simp only [tri,join,List.length_append,List.length_replicate,List.length_cons,u] at *
      omega
    intro t
    have add (i) : tally (group (b::L) i) t = u i * hit b.2 t + tally (group L i) t := by
      rw [join,Cycle.count_join];simp [tally]
    have step (i : Letter) : tally (b::L) (i,t) = b.1.hit i * hit b.2 t + tally L (i,t) := rfl
    obtain ⟨e0,e1,e2⟩ := ht t
    simp only [step,add,h0,h1,h2,Nat.add_mul,u]
    omega

variable {L M : List (Box (d+3))}

def refunds (L M : List (Box (d+3))) :=
  tri (fun i => credit (face i M ++ group L i))

def bills (L : List (Box (d+3))) :=
  tri (fun i => CometCore.bill (group L i))

private theorem masks (L : List (Box (d+3))) :
    tri (fun i => (face i L).length) + debit L = 2*L.length := by
  have a := priceFace L (fun _ => 1)
  simp only [total_const,Nat.one_mul,Nat.mul_one] at a
  rw [a,debit,←total_plus,←total_const]
  apply congrArg (total L);funext b
  have h : size b.1 ≤ 2 := by
    cases b.1 with
    | one t | omitOne t => revert t;decide
  unfold first;omega

/-- Three off-slice substitutions, with each internal bill reused twice. -/
theorem axis (h : Mixed L M) (p : Pairs L) :
    2^(d+2)*(3*2^(d+2) + debit M + L.length) + refunds L M ≤
      2^(d+2)*(2*(L.length+M.length)) + 2*bills L := by
  obtain ⟨len,c⟩ := colours L (fun b n => (p b n).1)
  have q0 (t) : tally (group L 1) t + tally (group L 2) t + 2*tally (face 0 M) t = 2 := by
    rw [faceMass,←(c t).1];exact h _
  have q1 (t) : tally (group L 2) t + tally (group L 0) t + 2*tally (face 1 M) t = 2 := by
    rw [faceMass,←(c t).2.1];exact h _
  have q2 (t) : tally (group L 0) t + tally (group L 1) t + 2*tally (face 2 M) t = 2 := by
    rw [faceMass,←(c t).2.2];exact h _
  have a := offSlice (C:=group L 0) q0 (fun t => by have := q2 t;omega)
  have b := offSlice (C:=group L 1) q1 (fun t => by have := q0 t;omega)
  have e := offSlice (C:=group L 2) q2 (fun t => by have := q1 t;omega)
  have z := congrArg (2^(d+2)*·) len
  have w := congrArg (2^(d+2)*·) (masks M)
  simp only [refunds,bills,tri,Nat.mul_add,Nat.mul_left_comm (2^(d+2)) 2,
    Nat.mul_left_comm (2^(d+2)) 3] at a b e z w ⊢
  omega

private theorem turnPairs (p : Pairs L) : Pairs (L.map shift) := by
  intro b n
  obtain ⟨c,r,rfl⟩ := List.mem_map.mp n
  have a := p c r
  exact ⟨a.2.1,a.2.2,a.1⟩

def jointCredit (L M : List (Box (d+3))) :=
  refunds L M + refunds (L.map shift) (M.map shift) +
    refunds ((L.map shift).map shift) ((M.map shift).map shift)

def jointBill (L : List (Box (d+3))) :=
  bills L + bills (L.map shift) + bills ((L.map shift).map shift)

theorem nine (h : Mixed L M) (p : Pairs L) :
    2^(d+2)*(36*2^d + alpha M + 3*L.length) + jointCredit L M ≤
      2^(d+2)*(6*(L.length+M.length)) + 2*jointBill L := by
  have e : alpha M = debit M + debit (M.map shift) + debit ((M.map shift).map shift) := by
    unfold alpha debit
    clear h
    induction M with
    | nil => rfl
    | cons b M ih =>
      rw [List.map_cons,List.map_cons,total_cons,total_cons,total_cons,total_cons]
      rw [ih]
      unfold singles first second third shift
      dsimp only
      ac_rfl
  have a := axis h p
  have b := axis (rotate h) (turnPairs p)
  have c := axis (rotate (rotate h)) (turnPairs (turnPairs p))
  have scale : 2^(d+2)*2^(d+2)=4*(2^(d+2)*2^d) := by
    rw [Nat.mul_left_comm 4,Nat.mul_comm 4,Nat.pow_add 2 d 2]
  rw [e]
  simp only [List.length_map,jointCredit,jointBill,Nat.mul_add,
    Nat.mul_left_comm (2^(d+2)) 2,Nat.mul_left_comm (2^(d+2)) 3,
    Nat.mul_left_comm (2^(d+2)) 6,Nat.mul_left_comm (2^(d+2)) 36] at a b c ⊢
  omega

/-- The strengthened inequality is unconditional: it does not use Floor. -/
theorem bound (h : Mixed L M) (p : Pairs L) :
    2^(d+2)*(117*2^d + 3*free M + 6*L.length) + 2*jointCredit L M ≤
      2^(d+2)*(15*(L.length+M.length)) + 4*jointBill L := by
  have a := nine h p
  have s : 45*2^d + 3*free M ≤ 3*(L.length + M.length) + 2*alpha M := by
    have := combinedGlobal h p;have := counts M;omega
  have b := Nat.mul_le_mul_left (2^(d+2)) s
  simp only [Nat.mul_add,Nat.mul_left_comm (2^(d+2)) 2,Nat.mul_left_comm (2^(d+2)) 3,
    Nat.mul_left_comm (2^(d+2)) 6,Nat.mul_left_comm (2^(d+2)) 15,
    Nat.mul_left_comm (2^(d+2)) 36,Nat.mul_left_comm (2^(d+2)) 45,
    Nat.mul_left_comm (2^(d+2)) 117] at a b ⊢
  omega

theorem sufficient (h : Mixed L M) (p : Pairs L)
    (s : 2^(d+2)*(3*2^d) + 4*jointBill L ≤
      2^(d+2)*(3*free M + 6*L.length) + 2*jointCredit L M) :
    2^(d+3) ≤ L.length+M.length := by
  have a := bound h p
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (d+2))
  rw [Nat.pow_add 2 d 3, Nat.mul_comm (2^d) (2^3)]
  simp only [Nat.mul_add,Nat.mul_left_comm (2^(d+2)) 3,
    Nat.mul_left_comm (2^(d+2)) 6,Nat.mul_left_comm (2^(d+2)) 15,
    Nat.mul_left_comm (2^(d+2)) 117,Nat.mul_left_comm (2^(d+2)) (2^3)] at s a ⊢
  omega

/-- When a window is either empty or busy, a pair-only class has
at most six odd traces there (and none at empty windows). -/
def Busy (L : List (Box (d+3))) :=
  ∀ x : Window d, data x L = 0 ∨ 6 ≤ data x L

private theorem zeroMark (p : Pairs L) (i : Letter) (u v : Cut) (x : Window d)
    (s : u = none ∨ v = none ∨ data x L = 0) :
    Lower.mass (d:=d+2) (u,v,x) (tally (group L i)) % 2 = 0 := by
  rw [mass_tally (d:=d+2) (u,v,x) (group L i)]
  have e (b : Box (d+2)) (a : b ∈ group L i) : vol (d:=d+2) (u,v,x) b % 2 = 0 := by
    obtain ⟨c,hc,hb⟩ := List.mem_flatMap.mp a
    have bc : b = c.2 := (List.mem_replicate.mp hb).2
    rw [bc]
    change (overlap u c.2.1 * (overlap v c.2.2.1 * vol x c.2.2.2)) % 2 = 0
    rcases s with rfl|rfl|z
    · rw [show overlap none c.2.1 = 2 from (p c hc).2.1]
      simp
    · rw [show overlap none c.2.2.1 = 2 from (p c hc).2.2,Nat.mul_left_comm]
      simp
    have y : vol x c.2.2.2 % 2 = 0 := by
      unfold data EmberPattern.marked tailVol tail at z
      have part (G : List (Box (d+3))) (a : c ∈ G) :
          vol x c.2.2.2 % 2 ≤ total G (fun b => vol x b.2.2.2 % 2) := by
        induction G with
        | nil => simp at a
        | cons r G ih =>
          rw [total_cons]
          rcases List.mem_cons.mp a with rfl|a
          · omega
          have := ih a;omega
      have := part L hc;omega
    simp [Nat.mul_mod,y]
  have z (G : List (Box (d+2))) (g : ∀ b ∈ G, vol (d:=d+2) (u,v,x) b % 2 = 0) :
      total G (vol (d:=d+2) (u,v,x)) % 2 = 0 := by
    induction G with
    | nil => rfl
    | cons b G ih =>
      rw [total_cons]
      have := g b (by simp)
      have := ih (fun a n => g a (List.mem_cons_of_mem _ n))
      omega
  exact z _ e

def shortfall (k : Nat) := if k = 0 then 0 else 6-k

def defect (L : List (Box (d+3))) :=
  census 1 1 (fun x => shortfall (data x L))

theorem flexWeight (p : Pairs L) (i : Letter) :
    w (tally (group L i)) ≤ 2^d * L.length + defect L := by
  let f (u v : Cut) (x : Window d) := Lower.mass (d:=d+2) (u,v,x) (tally (group L i)) % 2
  let row (v : Cut) (x : Window d) :=
    f none v x + (f (some 0) v x + f (some 1) v x + f (some 2) v x)
  have r (v) (x) : row v x ≤ 2 := by
    have k := zeroMark p i none v x (.inl rfl)
    unfold row f
    rw [k]
    simp only [Lower.mass] at k ⊢;omega
  have star (x) : row none x = 0 := by
    have a (u) : f u none x = 0 := zeroMark p i u none x (.inr (.inl rfl))
    simp [row,a]
  have u (x) : row none x + (row (some 0) x + row (some 1) x + row (some 2) x) ≤
      data x L + shortfall (data x L) := by
    by_cases e : data x L = 0
    · have a (u v) : f u v x = 0 := zeroMark p i u v x (.inr (.inr e))
      simp [row,a]
    · have := r (some 0) x;have := r (some 1) x;have := r (some 2) x
      rw [star x];simp only [shortfall,e,↓reduceIte];omega
  have a := census_mono 1 1 u
  rw [census_add 1 1 (fun x => data x L) (fun x => shortfall (data x L))] at a
  unfold data at a
  rw [marksTotal] at a
  rw [w,census,census]
  simp only [Nat.one_mul]
  exact a

private theorem subadd (U V : List (Box d)) :
    w (tally (U++V)) ≤ w (tally U) + w (tally V) := by
  unfold w;rw [←census_add];apply census_mono
  intro x
  rw [show tally (U++V) = (fun t => tally U t + tally V t) from funext (Cycle.count_join U V),
      mass_add];omega

theorem flexRefund (M : List (Box (d+3))) (p : Pairs L) :
    2^d * L.length ≤ refunds L M + 3*defect L := by
  have a (i : Letter) : 2^(d+2)*(group L i).length ≤
      credit (face i M ++ group L i) + 2^d*L.length + defect L := by
    have := flexWeight p i
    have := subadd (face i M) (group L i)
    have := creditPaid (face i M)
    have b := creditPaid (face i M ++ group L i)
    rw [List.length_append,Nat.mul_add] at b;omega
  have e := (colours L (fun b n => (p b n).1)).1
  have t := congrArg (2^(d+2)*·) e
  have c : 2^(d+2)*L.length = 4*(2^d*L.length) := by
    rw [Nat.pow_add 2 d 2, Nat.mul_comm (2^d) (2^2),Nat.mul_assoc]
  have := a 0;have := a 1;have := a 2
  simp only [refunds,tri,Nat.mul_add] at t ⊢
  omega

private theorem turnDefect (L : List (Box (d+3))) : defect (L.map shift) = defect L := by
  simp [defect,data,EmberPattern.marked,total,List.map_map,Function.comp_def,tailVol,shift,tail]

theorem flexCredit (M : List (Box (d+3))) (p : Pairs L) :
    3*(2^d * L.length) ≤ jointCredit L M + 9*defect L := by
  have := flexRefund M p
  have b := flexRefund (M.map shift) (turnPairs p)
  have c := flexRefund ((M.map shift).map shift) (turnPairs (turnPairs p))
  simp only [List.length_map,turnDefect] at b c
  unfold jointCredit;omega

theorem busyZero (s : Busy L) : defect L = 0 := by
  have e (x : Window d) : shortfall (data x L) = 0 := by
    have := s x
    unfold shortfall;split <;> omega
  rw [defect,funext e,census_const,Nat.zero_mul]

theorem busyCredit (M : List (Box (d+3))) (p : Pairs L) (s : Busy L) :
    3*(2^d * L.length) ≤ jointCredit L M := by
  simpa [busyZero s] using flexCredit M p

noncomputable def edges (L : List (Box (d+3))) :=
  tri (fun i => CometInd.edges (group L i))

noncomputable def jointEdges (L : List (Box (d+3))) :=
  edges L + edges (L.map shift) + edges ((L.map shift).map shift)

theorem edgesCover (h : Mixed L M) (p : Pairs L) :
    bills L ≤ 2^(d+2)*edges L := by
  have q (t : Point (d+2)) : tally (group L 0) t ≤ 2 ∧
      tally (group L 1) t ≤ 2 ∧ tally (group L 2) t ≤ 2 := by
    have := (colours L (fun b n => (p b n).1)).2 t
    have := h (0,t);have := h (1,t);omega
  have := internal (L:=group L 0) (fun t => (q t).1)
  have := internal (L:=group L 1) (fun t => (q t).2.1)
  have := internal (L:=group L 2) (fun t => (q t).2.2)
  simp only [bills,edges,tri,Nat.mul_add];omega

theorem jointEdgesCover (h : Mixed L M) (p : Pairs L) :
    jointBill L ≤ 2^(d+2)*jointEdges L := by
  have := edgesCover h p
  have := edgesCover (rotate h) (turnPairs p)
  have := edgesCover (rotate (rotate h)) (turnPairs (turnPairs p))
  simp only [jointBill,jointEdges,Nat.mul_add];omega

/-- A purely combinatorial bound with no dimensional induction. -/
theorem flexBound (h : Mixed L M) (p : Pairs L) :
    2^d*(234*2^d + 6*free M + 15*L.length) ≤
      2^d*(30*(L.length+M.length) + 8*jointEdges L) + 9*defect L := by
  have a := bound h p
  have b := flexCredit M p
  have c := jointEdgesCover h p
  simp only [Nat.pow_add 2 d 2, Nat.mul_add, Nat.mul_assoc,
    Nat.mul_left_comm (2^d) 234, Nat.mul_left_comm (2^d) 117, Nat.mul_left_comm (2^d) 6,
    Nat.mul_left_comm (2^d) 3, Nat.mul_left_comm (2^d) 15, Nat.mul_left_comm (2^d) 30,
    Nat.mul_left_comm (2^d) 8, Nat.mul_left_comm (2^d) 4] at a b c ⊢
  omega

theorem busyBound (h : Mixed L M) (p : Pairs L) (s : Busy L) :
    234*2^d + 6*free M + 15*L.length ≤ 30*(L.length+M.length) + 8*jointEdges L := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  simpa only [busyZero s,Nat.mul_zero,Nat.add_zero] using flexBound h p

theorem busySufficient (h : Mixed L M) (p : Pairs L) (s : Busy L)
    (u : 6*2^d + 8*jointEdges L ≤ 6*free M + 15*L.length) :
    2^(d+3) ≤ L.length + M.length := by
  have := busyBound h p s
  rw [Nat.pow_add 2 d 3];omega

theorem busyPressure (h : Mixed L M) (p : Pairs L) (s : Busy L)
    (u : 5*(L.length+M.length) ≤ 39*2^d) :
    6*free M + 15*L.length ≤ 8*jointEdges L := by
  have := busyBound h p s;omega

theorem sufficientAtMix (h : Mixed L M) (p : Pairs L) (s : Busy L)
    (m : 12*2^d ≤ 5*L.length) (z : 16*jointEdges L ≤ 25*L.length) :
    2^(d+3) ≤ L.length + M.length := by
  apply busySufficient h p s;omega

/-- Pressure on actual same-colour intersections at the two-window mix. -/
theorem pressureAtMix (h : Mixed L M) (p : Pairs L) (s : Busy L)
    (m : 12*2^d ≤ 5*L.length) (u : 5*(L.length+M.length) ≤ 39*2^d) :
    9*2^d ≤ 2*jointEdges L := by
  have := busyPressure h p s u;omega

end Ternary.GaleLift
