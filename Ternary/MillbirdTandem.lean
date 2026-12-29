import Ternary.MillbirdDirection

/-! A cost of seventy for the two directions of one edge. -/
namespace Ternary.Millbird
open Lower Chart
set_option maxHeartbeats 4660000
set_option maxRecDepth 4666

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
open Quailthrush
open Ploverling
variable {C N : List (Box d)}
open Coucal
open Barnowl
open Whitecap
open Longclaw
open Weaverbird
open Waterpipit
open Beecreeper
open Treefinch
open Honeyguide
/-- Twenty units on an ascending end, thirty elsewhere, zero inside the key. -/
noncomputable def fee (b c : Box d) :=
  if Rise b c then 20*headcount b c else 30*spill b c

theorem reverse_pay (b c : Box d) : uneven c b=uneven b c := by
  rw [uneven,uneven,reverse_join c b,ends,ends,Nat.add_comm]

theorem asc (r : Rise b c) : fee b c+fee c b≤70*uneven b c := by
  have n : ¬Rise c b := fun v => v.2.2 (one_way r)
  have f := crossing r.1
  have t := dear (one_way r)
  rw [reverse_pay b c] at t
  unfold ends at f
  simp only [fee,spill,ite_eq_left r,ite_eq_right n,ite_eq_right (Ne.symm r.1)]
  omega

theorem tandem (b c : Box d) : fee b c+fee c b≤70*uneven b c := by
  by_cases r : Rise b c
  · exact asc r
  by_cases t : Rise c b
  · rw [Nat.add_comm,←reverse_pay b c]
    exact asc t
  by_cases e : key b=key c
  · simp [fee,spill,r,t,e]
  by_cases g : live b c
  · have u : StepOut b c := Classical.byContradiction fun p => r ⟨e,g,p⟩
    have v : StepOut c b := Classical.byContradiction fun p =>
      t ⟨Ne.symm e,reverse_live g,p⟩
    have z := incomparable u v
    unfold ends at z
    simp only [fee,spill,ite_eq_right r,ite_eq_right t,ite_eq_right e,ite_eq_right (Ne.symm e)]
    omega
  have w : ¬live c b := fun y => g (reverse_live y)
  simp [fee,spill,r,t,null_end g,null_end w]

theorem pooled (L : List (Box d)) :
    total L (fun b => total L (fee b))≤70*duos L uneven := by
  rw [Tuftedduck.aggregate L fee]
  have z (b : Box d) : fee b b=0 := by simp [fee,Rise,spill]
  simp only [z,total_const,Nat.zero_mul,Nat.zero_add]
  rw [←Mangotree.scale]
  exact Pinkfoot.duo_le (fun b _ c _ => tandem b c)

end Ternary.Millbird
