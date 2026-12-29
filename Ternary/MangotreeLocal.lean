import Ternary.MangotreeStatic

/-! The split prices and the four possible shared-side prices. -/
namespace Ternary.Mangotree
open Lower Chart
set_option maxHeartbeats 4180000
set_option maxRecDepth 4186

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}

theorem cap (b c : Box d) : capacity b c=capacity c b := by
  rw [←all_hits,←all_hits]
  exact congrArg (census 1 1) (funext fun x => litSwap x b c)

theorem affordable (b c : Box d) : headcount b c≤capacity b c := by
  rw [←all_hits]
  apply census_mono
  intro x
  unfold endMark
  have w : oddHit x b=0 ∨ oddHit x b=1 := by unfold oddHit;omega
  rcases w with w|w <;> simp [w]

noncomputable def leak (b c : Box d) (p q : Bool) :=
  if p then (if q then 0 else capacity b c-headcount c b)
  else if q then capacity b c-headcount b c else uneven b c

noncomputable def offer (b c : Box d) (p : Bool) :=
  if p then capacity b c else 2*headcount b c

noncomputable def cost (r : Layout d) (i : Fin d) (b c : Box d) :=
  if samePair (axis b i) (axis c i)=1 then 2*leak b c (r i b) (r i c)
  else isPair (axis b i)*offer b c (r i b)+isPair (axis c i)*offer c b (r i c)

theorem base (r : Layout d) (m : samePair (axis b i) (axis c i)=0) :
    2*(isPair (axis b i)*endFee (fixed r) i b c)=isPair (axis b i)*offer b c (r i b) := by
  have q : isPair (axis b i)=0 ∨ isPair (axis b i)=1 := by
    cases axis b i <;> simp [isPair]
  rcases q with q|q
  · simp [q]
  simp [q,quoted r q,m,offer]

theorem formula (r : Layout d) (i : Fin d) (b c : Box d) :
    2*census 1 1 (fun x => toll (fixed r) i x b c)=cost r i b c := by
  have w := window_cost (fixed r) i b c
  rcases (Stoneturner.column (axis b i) (axis c i)).2.2.2 with m|m
  · have n := (same_side (axis c i) (axis b i)).trans m
    rw [m,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at w
    rw [w,Nat.mul_add,base r m,base r n]
    simp [cost,m]
  obtain ⟨_,a,z⟩ := common_only m
  rw [rebate r m,m,a,z,Nat.one_mul,Nat.one_mul,Nat.mul_one] at w
  have e := quoted r a c
  have g := quoted r z b
  rw [m] at e
  rw [same_side,m,cap c b] at g
  have f := affordable b c
  have u := affordable c b
  rw [cap c b] at u
  have v := ends_eq b c
  unfold ends at v
  rw [cost,ite_eq_left m]
  cases s : r i b <;> cases t : r i c <;>
    simp only [together,leak,s,t,Bool.false_eq_true,ite_false,ite_true] at e g w ⊢ <;> omega

end Ternary.Mangotree
