import Ternary.WoodcockRepeat

/-! Three selected singletons have three distinct letters at any minimal size. -/
namespace Ternary.Woodcock
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open OpalMerge
open scoped Classical
variable {d : Nat} {A : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem thirds (h : Minimal A)
    (i : Fin (d+1)) (u : total A (HaloAxis.flag i)=3) :
    ∃ a b c : Box (d+1), ∃ x y z : Fin 3,
      a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ axis a i=.one x ∧ axis b i=.one y ∧ axis c i=.one z ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      HaloLiftAxis.singles A i = [shrink a i,shrink b i,shrink c i] := by
  let f := fun b => decide (flag i b=1)
  let R := A.filter (fun b => !f b)
  have t : (A.filter f).length = 3 := (selected A i).1.trans u
  obtain ⟨a,b,c,e⟩ : ∃ a b c, A.filter f=[a,b,c] := by
    generalize A.filter f=L at *
    cases L with
    | nil => contradiction
    | cons a L =>
      cases L with
      | nil => simp at t
      | cons b L =>
        obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (show L.length=1 by simpa using t)
        exact ⟨a,b,c,rfl⟩
  have perm : A.Perm (a::b::c::R) := by
    have m := (List.filter_append_perm f A).symm
    rw [e] at m
    exact m
  have r (t) : tally A t = hit a t + hit b t + hit c t + tally R t := by
    rw [KiteCore.tallyPerm perm];simp [tally];omega
  have l : R.length+3=A.length := by
    have := perm.length_eq;simp only [List.length_cons] at this;omega
  have m : HaloLiftAxis.singles A i = [shrink a i,shrink b i,shrink c i] := by
    rw [← (selected A i).2]
    change (A.filter f).map (fun b => shrink b i) = _
    rw [e];rfl
  have p (t) : (hit (shrink a i) t + hit (shrink b i) t + hit (shrink c i) t)%2 = 0 := by
    have z := LimeFree.evenSingles (A:=A) (fun t => by have := h.1 t;omega) i t
    rw [m] at z;simp [tally] at z;omega
  have sel (w) (q : w ∈ [a,b,c]) : w ∈ A ∧ ∃ j, axis w i=.one j := by
    rw [←e] at q
    exact ⟨(List.mem_filter.mp q).1,singleton _ (of_decide_eq_true (List.mem_filter.mp q).2)⟩
  obtain ⟨ma,x,ea⟩ := sel a (by simp)
  obtain ⟨mb,y,eb⟩ := sel b (by simp)
  obtain ⟨mc,z,ec⟩ := sel c (by simp)
  refine ⟨a,b,c,x,y,z,ma,mb,mc,ea,eb,ec,?_,?_,?_,m⟩
  · rintro rfl;exact no_repeat h i l r p ea eb ec
  · rintro rfl
    exact no_repeat (a:=a) (b:=c) (c:=b) h i l (fun t => by have := r t;omega)
      (fun t => by have := p t;omega) ea ec eb
  · rintro rfl
    exact no_repeat (a:=b) (b:=c) (c:=a) h i l (fun t => by have := r t;omega)
      (fun t => by have := p t;omega) eb ec ea

theorem coloured (h : Minimal A)
    (i : Fin (d+1)) (u : total A (HaloAxis.flag i)=3) :
    ∀ v, KiteCore.amount A i v = 1 := by
  obtain ⟨a,b,c,x,y,z,ma,mb,mc,ea,eb,ec,xy,xz,yz,_⟩ := thirds h i u
  have pos (v) : 0 < KiteCore.amount A i v := by
    have w : ∃ r ∈ A, axis r i = .one v := by
      rcases (show v=x ∨ v=y ∨ v=z by omega) with rfl|rfl|rfl
      · exact ⟨a,ma,ea⟩
      · exact ⟨b,mb,eb⟩
      · exact ⟨c,mc,ec⟩
    obtain ⟨r,m,e⟩ := w
    unfold KiteCore.amount KiteCore.bucket
    rw [List.length_map]
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨m,by simp [e]⟩)
  have t : sum3 (KiteCore.amount A i) = 3 := (KiteCore.classLength A i).trans u
  have := pos 0;have := pos 1;have := pos 2;unfold sum3 at t
  intro v
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega

end Ternary.Woodcock
