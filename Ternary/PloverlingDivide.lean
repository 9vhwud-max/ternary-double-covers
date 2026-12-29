import Ternary.PloverlingKey

/-! Cut along class status and spend the paired odd-window credit. -/
namespace Ternary.Ploverling
open Lower Chart
set_option maxHeartbeats 4510000
set_option maxRecDepth 4516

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
theorem divide (P : Box d → Prop) (L : List (Box d)) :
    ∃ A B, L.Perm (A++B) ∧ (∀ b∈A, P b) ∧ (∀ b∈B, ¬P b) := by
  induction L with
  | nil => exact ⟨[],[],List.Perm.refl _,by simp⟩
  | cons b L ih =>
    obtain ⟨A,B,g,v,w⟩ := ih
    by_cases e : P b
    · exact ⟨b::A,B,g.cons b,by simp [e];exact v,w⟩
    refine ⟨A,b::B,(g.cons b).trans ?_,v,by simp [e];exact w⟩
    exact List.perm_middle.symm

theorem by_status (L : List (Box d)) :
    ∃ A B, Split L A B ∧ AllOpen A ∧ Booby.Pure B := by
  obtain ⟨A,B,g,v,w⟩ := divide (OpenClass L) L
  have ua (b) (t : b∈A) : b∈L := g.mem_iff.mpr (List.mem_append.mpr (.inl t))
  have ub (b) (t : b∈B) : b∈L := g.mem_iff.mpr (List.mem_append.mpr (.inr t))
  have s : Split L A B := by
    refine ⟨g,Apart.rev ?_⟩
    intro b u c i f
    have e : key c≠key b := fun t => w b u ((same_class L t).mp (v c i))
    exact w b u ⟨b,ub b u,rfl,c,ua c i,Ne.symm e,f⟩
  refine ⟨A,B,s,fun b t => (s.is_open t).mp (v b t),?_⟩
  intro b t c i f
  exact Classical.byContradiction fun n => w b t ⟨b,ub b t,rfl,c,ub c i,n,f⟩

theorem combined (h : CometCore.Twice L) (s : Split L A B)
    (u : AllOpen A) (v : Booby.Pure B) :
    756*CometCore.weight L+1512*overlapCost A B+84*Greenthroat.residual A≤
      2^d*(326*A.length+170*CometInd.edges A+378*B.length+126*CometInd.edges B) := by
  have t := Greenthroat.open_support (s.left h) u
  have q := (Booby.short (s.rev.left h) v).2
  have := s.account h
  grind

end Ternary.Ploverling
