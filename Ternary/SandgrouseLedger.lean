import Ternary.SandgrouseCut

/-! Exact simultaneous edge and marked-end counts on a partial cover. -/
namespace Ternary.Sandgrouse
open Lower Chart
set_option maxHeartbeats 4480000
set_option maxRecDepth 4486

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
open CometCore DawnCut
variable {A : List (Box d)}

theorem mix_count (A : List (Box d)) (x : Window d) :
    duos A (fun b c => mixed x b c+mixed x c b) = total A (arrivals A x) := by
  have f (b : Box d) : mixed x b b=0 := by simp [mixed];omega
  have v := Tuftedduck.aggregate A (mixed x)
  simp only [f,total_const,Nat.zero_mul,Nat.zero_add] at v
  exact v.symm

theorem edges_at (h : Twice L) (x : Window d) :
    duos L (lit x) = duos L (bright x)+duos L (silent x)+boundary L x+2*refund L x := by
  have r (b : Box d) : oddHit x b=0 ∨ oddHit x b=1 := by unfold oddHit;omega
  have e : lit x = fun b c => bright x b c+silent x b c+(mixed x b c+mixed x c b) := by
    funext b c
    rcases r b with t|t <;> rcases r c with u|u <;>
      simp [bright,silent,mixed,t,u,litSwap x c b]
  rw [e,pair_add,pair_add,mix_count,paid h]
  omega

theorem vertices_at (h : Twice L) (x : Window d) :
    count L x=2*duos L (bright x)+boundary L x+2*refund L x := by
  have r (b : Box d) : oddHit x b=0 ∨ oddHit x b=1 := by unfold oddHit;omega
  have e (b c : Box d) : Scaup.endMark x b c+Scaup.endMark x c b =
      2*bright x b c+(mixed x b c+mixed x c b) := by
    rcases r b with t|t <;> rcases r c with u|u <;>
      simp [Scaup.endMark,bright,mixed,t,u,litSwap x c b] <;> omega
  have v := Scaup.at_window h x (fun _ => 1)
  simp only [Nat.one_mul,e] at v
  rw [pair_add,Greenlet.twice,mix_count,paid h] at v
  change 2*duos L (bright x)+(boundary L x+2*refund L x)=count L x at v
  omega

theorem arrivals_total (h : Twice L) :
    duos L Scaup.uneven=DawnCut.excess L+2*pairsSaved L := by
  have a : duos L Scaup.ends=2*duos L Scaup.joined+duos L Scaup.uneven := by
    conv => lhs;rw [funext fun b => funext (Scaup.ends_eq b)]
    rw [pair_add,Greenlet.twice]
  have r := Scaup.accounting h (fun _ => 1)
  unfold Scaup.contribution at r
  simp only [Nat.one_mul,total_const] at r
  change duos L Scaup.ends=2^d*L.length at r
  have v := congrArg (census 1 1) (funext (vertices_at h))
  rw [census_count,census_add,census_add,census_mul,census_mul] at v
  rw [Scaup.joinTotal] at a
  rw [r] at a
  unfold DawnCut.excess pairsSaved
  unfold isolated at a
  omega

end Ternary.Sandgrouse
