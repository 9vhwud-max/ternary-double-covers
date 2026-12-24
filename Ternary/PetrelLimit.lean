import Ternary.PetrelScore

/-! Only six rank prefixes remain in the two top depth levels, all on a three-line star. -/
namespace Ternary.Petrel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s r i j k : Fin d} {v w : Z}

open Ibis

variable {A : List (Box 6)} {B : List (Box 5)}
variable {u₀ r₀ s₀ : Fin 6}



theorem project (h : Double A) (w : 10*A.length≤Skylark.W A+22) :
    1179*C A 0+478*C A 1+92*C A 2≤4086 ∧
    1179*C A 0+718*C A 1+284*C A 2≤6678 := by
  have g := Skylark.depth_identity h
  unfold Skylark.phi at g
  have f : 129*C A 0+98*C A 1+68*C A 2+40*C A 3+16*C A 4≤2162 := by omega
  clear g w
  obtain ⟨p,q⟩ := six h
  have l := Skylark.front_lift h
  have x : 441*C A 0+202*C A 1+68*C A 2+24*C A 3≤2226 := by clear p q; omega
  have y : 147*C A 0+94*C A 1+44*C A 2+8*C A 3≤1030 := by clear p l x; omega
  clear f q l
  constructor
  · clear y; omega
  · clear x; omega

theorem exclude_seven (H : Small A) :
    Skylark.W A+23≤10*A.length := by
  have a := H.a; have b := H.b; have e := H.c; have h := H.double
  have f := H.four
  have u := sparse h (m:=1) (by decide) (by omega)
  have m := mod32 h
  have r : (C A 0+2*C A 1+4*C A 2)%8=2 := by omega
  clear m
  have c : C A 2=5 := by omega
  have g := Skylark.depth_identity h
  unfold Skylark.phi at g
  have v := H.score
  have q := (rates h).2
  have p := (six h).1
  rw [a,b,c] at g q p
  omega

theorem face (h : Double A) (w : 10*A.length≤Skylark.W A+22) :
    C A 0=0 ∧ C A 1=3 ∧ (C A 2=11 ∨ C A 2=13 ∨ C A 2=15) := by
  obtain ⟨x,y⟩ := project h w
  have q := Avocet.even_price (by decide) (by decide) h
  have r := base_price h
  have b : (C A 0+2*C A 1+4*C A 2)%8=2 := by have := mod32 h; omega
  have a : C A 0=0 ∨ (C A 0=2 ∧ C A 1=0) := by
    have z : C A 0=0 ∨ C A 0=2 := by omega
    rcases z with e|e
    · exact .inl e
    right; refine ⟨e,?_⟩
    have : C A 1=0 ∨ C A 1=2 := by omega
    omega
  rcases a with a|⟨a,e⟩
  · have z : C A 1=3 ∨ C A 1=5 ∨ (C A 1=7 ∧ C A 2≤5) := by omega
    rcases z with d|d|⟨d,e⟩
    · exact ⟨a,d,by omega⟩
    · have := depth h a d; omega
    · have := exclude_seven (A:=A) ⟨h,a,d,e⟩; omega
  · have := Harrier.depth h a e; omega

def Tail (c t e : Nat) : Prop :=
  (c=11 ∧ t=20 ∧ (e=18 ∨ e=20)) ∨ (c=11 ∧ t=22 ∧ e=15) ∨
  (c=13 ∧ t=15 ∧ e=24) ∨ (c=13 ∧ t=17 ∧ e=19) ∨ (c=15 ∧ t=10 ∧ e=28)

theorem six_cases (h : Double A) :
    10*A.length≤Skylark.W A+22 ↔
    C A 0=0 ∧ C A 1=3 ∧ Tail (C A 2) (C A 3) (C A 4) := by
  have g := Skylark.depth_identity h
  unfold Skylark.phi at g
  unfold Tail
  constructor
  · intro w
    obtain ⟨a,b,c⟩ := face h w
    have q := Nuthatch.small (by decide) h a b
    have r := Skylark.top_lift h
    have t := Wagtail.six h a b
    have m := mod32 h
    rw [a,b] at g r m
    have k : 168*C A 2+64*C A 3≤3272 := by omega
    refine ⟨a,b,?_⟩
    rcases c with e|e|e
    · have := t e
      have u : C A 3=20 ∨ C A 3=22 := by omega
      rcases u with f|f
      · exact .inl ⟨e,f,by rw [e,f] at r g; clear m; omega⟩
      · exact .inr (.inl ⟨e,f,by rw [e,f] at r g; clear m; omega⟩)
    · have u : C A 3=15 ∨ C A 3=17 := by omega
      right; right
      rcases u with f|f
      · have l := (six h).2
        rw [a,b,e,f] at l
        exact .inl ⟨e,f,by rw [e,f] at g; clear m r; omega⟩
      · exact .inr (.inl ⟨e,f,by rw [e,f] at r g; clear m; omega⟩)
    · have f : C A 3=10 := by omega
      exact .inr (.inr (.inr (.inr ⟨e,f,by rw [e,f] at r g; clear m; omega⟩)))
  rintro ⟨a,b,q⟩
  rw [a,b] at g
  rcases q with ⟨a,b,c|c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> omega

theorem global_depth (h : Double A) :
    Skylark.W A+21≤10*A.length ∧
    (Skylark.W A+21=10*A.length ↔
      C A 0=0 ∧ C A 1=3 ∧ C A 2=11 ∧ C A 3=20 ∧ C A 4=18) := by
  have g := Skylark.depth_identity h
  unfold Skylark.phi at g
  by_cases w : 10*A.length≤Skylark.W A+22
  · have t := (six_cases h).mp w
    unfold Tail at t
    omega
  omega

end Ternary.Petrel
