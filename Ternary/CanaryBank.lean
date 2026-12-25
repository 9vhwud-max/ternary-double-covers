import Ternary.CanarySeats

/-! Seventy-three necessary labels at the minimum four-dimensional price. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price)
variable {A : List (Box 4)} {i j k l : Fin 4}
theorem in_more (s : Seat) : more.any (alike s)=true ↔ s∈more := by
  simp [List.any_eq_true,alike_iff]

def classify (a b c : Nat) :=
  Xylem.over b b b b b fun i j k l =>
  Wren.upto (fun p =>
  Wren.upto (fun q =>
  Wren.upto (fun r =>
  Wren.upto (fun s =>
  Wren.upto (fun t =>
    let x : Ten := ⟨i,j,k,l,p,q,r,s,t,c-p-q-r-s-t⟩
    !hall a x || more.any (alike ⟨a,x⟩)) (c-p-q-r-s)) (c-p-q-r)) (c-p-q)) (c-p)) c

theorem four : classify 4 3 0=true := by decide +kernel
theorem six : classify 6 0 1=true := by decide +kernel

theorem read {a b c : Nat} (ok : classify a b c=true) (x : Ten)
    (h : hall a x=true) (u : card1 x=b) (v : card2 x=c) :
    (⟨a,x⟩ : Seat)∈more := by
  obtain ⟨i,j,k,l,p,q,r,s,t,w⟩ := x
  change i+j+k+l=b at u; change p+q+r+s+t+w=c at v
  unfold classify at ok
  have s0 := Xylem.over_use ok u (by omega) (by omega) (by omega) (by omega)
  have y := Wren.upto_use (v:=p) s0 (by omega)
  have y := Wren.upto_use (v:=q) y (by omega)
  have y := Wren.upto_use (v:=r) y (by omega)
  have y := Wren.upto_use (v:=s) y (by omega)
  have y := Wren.upto_use (v:=t) y (by omega)
  rw [show c-p-q-r-s-t=w by omega] at y
  simpa only [h,Bool.not_true,Bool.false_or,in_more] using y

theorem matching_list (x : Ten) (u : card1 x=0) (w : card2 x=8)
    (v : Bittern.Matching x) : (⟨2,x⟩ : Seat)∈more := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := x
  simp only [Bittern.Matching,card1,card2] at u w v
  simp only [more,List.mem_cons,Seat.mk.injEq]
  rcases v with r|r|r
  · refine Or.inr (Or.inr (.inl ⟨True.intro,?_⟩))
    congr 1 <;> omega
  · refine Or.inr (.inl ⟨True.intro,?_⟩)
    congr 1 <;> omega
  · refine Or.inl ⟨True.intro,?_⟩
    congr 1 <;> omega

theorem list_all (h : Double A) (f : Joint.Frame i j k l)
    (u : bill (sample A i j k l)=46) : sample A i j k l∈bank := by
  have y := u
  rw [sample_bill A f] at y
  have ⟨b,c⟩ := labelled A f
  have := Wren.empty_even h
  change 7*C A 0+price (label A i j k l)=46 at u
  unfold bank
  apply List.mem_append.mpr
  by_cases e : C A 0=0
  · right
    refine List.mem_map.mpr ⟨_,Albatross.listed h e f (by omega),?_⟩
    simp only [sample,e]
  left
  unfold sample
  by_cases v : C A 0=2
  · have p := (Bittern.point_cut h v f).common (by omega)
    have := Albatross.paid h v f
    rw [v]
    exact matching_list _ (by omega) (by omega) p
  by_cases r : C A 0=4
  · have j : C A 1≠1 := by
      intro g
      have := Avocet.four_one h r g
      omega
    rw [r]; exact read four _ (by simpa only [r] using rows h f) (by omega) (by omega)
  have t : C A 0=6 := by omega
  rw [t]; exact read six _ (by simpa only [t] using rows h f) (by omega) (by omega)

end Ternary.Canary
