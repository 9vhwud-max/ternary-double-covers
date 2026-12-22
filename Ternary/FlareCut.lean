import Ternary.FlareCutAxis

/-! Three signed cuts induced by the singleton colours on a peeled axis. -/
namespace Ternary.FlareCut
open Active Active.Refine Lower Chart SupportCode Beacon CometInd CometCore
open Active.Refine.Foot.Offset.Carrier
open DawnMix EmberPattern EmberLedger
open scoped Classical
set_option maxHeartbeats 2000000
variable {d : Nat} {L A B : List (Box d)}

open EmberAxis
variable {C : Bag (d+1)}

def rest (C : Bag (d+1)) (i : Fin 3) :=
  EmberAxis.select (fun b => single b - unitAt i b) C.s

theorem splitColours (C : Bag (d+1)) (i : Fin 3) :
    (rest C i).length + (byUnit C i).s.length = (R C).s.length ∧
    ∀ t, tally (rest C i) t + tally (byUnit C i).s t = tally (R C).s t := by
  have u (A : List (Box (d+1))) :
      (EmberAxis.select (fun b => single b - unitAt i b) A).length +
        (EmberAxis.select (unitAt i) A).length = (EmberAxis.select single A).length ∧
      ∀ t, tally (EmberAxis.select (fun b => single b - unitAt i b) A) t +
        tally (EmberAxis.select (unitAt i) A) t = tally (EmberAxis.select single A) t := by
    induction A with
    | nil => exact ⟨rfl,fun _ => rfl⟩
    | cons b A ih =>
      have z (s : Side) : single s - unitAt i s + unitAt i s = single s := by
        cases s <;> simp [EmberAxis.single,unitAt] <;> split <;> omega
      have e (f : Side → Nat) : EmberAxis.select f (b::A) =
          List.replicate (f b.1) b.2 ++ EmberAxis.select f A := by simp [EmberAxis.select]
      have a (f : Side → Nat) (t : Point d) : tally (EmberAxis.select f (b::A)) t =
          f b.1 * hit b.2 t + tally (EmberAxis.select f A) t := by
        rw [e,Cycle.count_join];simp [tally]
      constructor
      · have := ih.1;have := z b.1
        simp only [e,List.length_append,List.length_replicate];omega
      intro t
      have := ih.2 t
      have k := congrArg (· * hit b.2 t) (z b.1)
      rw [Nat.add_mul] at k
      simp only [a];omega
  exact u C.s

def billed (C : Bag (d+1)) (i : Fin 3) := (R C).m ++ (byPair C i).s

theorem paritySwap (h : exactTwo C) (i : Fin 3) (t : Point d) :
    (right C t + tally (byUnit C i).s t) % 2 = tally (billed C i) t % 2 := by
  have a := (formula h i t).2
  simp only [EmberAxis.mass,bundle,p,Cycle.count_join] at a
  rw [right,billed,Cycle.count_join];omega

def credit (L : List (Box d)) := 2^d*L.length - w (tally L)

theorem creditPaid (L : List (Box d)) :
    w (tally L) + credit L = 2^d*L.length := by
  have a : w (tally L) ≤ 2^d * L.length := estimate (H:=L) (tally L) (by
    intro x;rw [mass_tally];exact (totalMod L (vol x)).symm)
  unfold credit;omega

noncomputable def monoCost (C : Bag (d+1)) (i : Fin 3) :=
  CometInd.edges (rest C i) + CometInd.edges (byUnit C i).s

theorem colourBound (h : exactTwo C) (i : Fin 3) :
    2^d*2^d + credit (billed C i) ≤
      2^d*(monoCost C i + (R C).m.length + (byPair C i).s.length) := by
  have a := cut h (splitColours C i).2
  have e : w (fun t => right C t + tally (byUnit C i).s t) = w (tally (billed C i)) :=
    congrArg (census 1 1) (funext fun x => congruent x (paritySwap h i))
  rw [e] at a
  have b := creditPaid (billed C i)
  rw [show (billed C i).length = (R C).m.length + (byPair C i).s.length by
    rw [billed,List.length_append],Nat.mul_add] at b
  rw [Nat.mul_add,Nat.mul_add,monoCost];omega

theorem colourDemand (lo : Floor d) (h : exactTwo C)
    {g : Nat} (loss : EmberAxis.price C + g = 2^(d+1)) (i : Fin 3) :
    2^d*(g+slack C i+(rest C i).length+(byPair C i).m.length) + credit (billed C i) ≤
      2^d*(monoCost C i+(byUnit C i).m.length) := by
  have a := EmberAxis.identity lo h
  have b := gapColour lo h loss i
  rw [Nat.pow_succ] at loss
  unfold EmberAxis.price at a b loss
  have := (splitColours C i).1
  have split : g+slack C i+(rest C i).length+(byPair C i).m.length +
      ((R C).m.length+(byPair C i).s.length) = 2^d + (byUnit C i).m.length := by omega
  have comp := congrArg (2^d * ·) split
  have y := colourBound h i
  rw [Nat.mul_add,Nat.mul_add (2^d) (2^d),Nat.mul_add (2^d) (R C).m.length] at comp
  rw [Nat.mul_add,Nat.mul_add] at y
  rw [Nat.mul_add (2^d) (monoCost C i)];omega

theorem crossing (lo : Floor d) (h : exactTwo C) (i : Fin 3)
    (cheap : monoCost C i + (byUnit C i).m.length ≤
      slack C i + (rest C i).length + (byPair C i).m.length) :
    2^(d+1) ≤ EmberAxis.price C := by
  apply Classical.byContradiction;intro no
  obtain ⟨g,v⟩ := Nat.exists_eq_add_of_le (show EmberAxis.price C ≤ 2^(d+1) by omega)
  have a := colourDemand lo h v.symm i
  have b := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right ..) a) (Nat.two_pow_pos d)
  omega

end Ternary.FlareCut
