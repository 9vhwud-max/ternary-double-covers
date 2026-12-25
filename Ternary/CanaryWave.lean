import Ternary.CanaryCombine

/-! Maximize a score on all axes and on the two tight letters. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price Join bound totalOK rest actual outside inside
  focus second_frame)
open Spruce (Rib)
open Zinc (Five Keeps)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
variable {L : List (Box 5)} {s i j k l : Fin 5}
variable {p q x y z : Seat}
structure Wave (L : List (Box 5)) (s i j k l : Fin 5) (x y z : Seat) : Prop where
  fr : Five s i j k l
  hit : Meet (old L i j k l) (fresh L s i j k l) x y z
  first : x∈bank
  second : y∈bank
  third : bill z=54

theorem build_wave (h : Thin L) (v : Level L) (fr : Five s i j k l) :
    ∃ x y z, Wave L s i j k l x y z := by
  obtain ⟨x,y,z,m,a,b,c,_⟩ := (passage h.double fr).near (level_all h v fr).2.2
  exact ⟨x,y,z,fr,m,a,b,c⟩

theorem Wave.switch (h : Wave L s i j k l x y z) : Wave L s i j k l y x z :=
  ⟨h.fr,h.hit.turn.flip,h.second,h.first,h.third⟩

theorem Wave.move0 (h : Wave L s i j k l x y z) :
    Wave L s j i k l (flip0 x) (flip0 y) (flip0 z) := by
  refine ⟨?_,?_,preserve stable0 h.first,preserve stable0 h.second,?_⟩
  · obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := h.fr
    refine ⟨sj,si,sk,sl,ij.symm,jk,jl,ik,il,kl,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  · simpa only [flip0,old,fresh,outside,inside,Merlin.triple,Xij_symm L j i,
      count23 L _ j i] using h.hit.move0
  · rw [← h.third]
    simp only [bill,price,card1,card2,flip0]; omega

theorem Wave.move1 (h : Wave L s i j k l x y z) :
    Wave L s i k j l (flip1 x) (flip1 y) (flip1 z) := by
  refine ⟨?_,?_,preserve stable1 h.first,preserve stable1 h.second,?_⟩
  · obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := h.fr
    refine ⟨si,sk,sj,sl,ik,ij,il,jk.symm,kl,jl,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  · simpa only [flip1,old,fresh,outside,inside,Merlin.triple,Xij_symm L k j,
      count23 L _ k j] using h.hit.move1
  · rw [← h.third]
    simp only [bill,price,card1,card2,flip1]; omega

theorem Wave.move2 (h : Wave L s i j k l x y z) :
    Wave L s i j l k (flip2 x) (flip2 y) (flip2 z) := by
  refine ⟨?_,?_,preserve stable2 h.first,preserve stable2 h.second,?_⟩
  · obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := h.fr
    refine ⟨si,sj,sl,sk,ij,il,ik,jl,jk,kl.symm,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  · simpa only [flip2,old,fresh,outside,inside,Merlin.triple,Xij_symm L l k,
      count23 L _ l k] using h.hit.move2
  · rw [← h.third]
    simp only [bill,price,card1,card2,flip2]; omega

def localRank (x : Seat) :=
  min 31 (if x.n=2 then 10+2*x.x.g+x.x.f else 3*x.x.d+2*x.x.c+x.x.b)

def duo (x y : Seat) := 32*localRank x+localRank y

def waveKey (L : List (Box 5)) (s l : Fin 5) (x y : Seat) :=
  1024*(6*Xi L s+Xi L l)+duo x y

def Summit (L : List (Box 5)) (s l : Fin 5) (x y : Seat) :=
  ∀ {f a b c d u v w}, Wave L f a b c d u v w →
    waveKey L f d u v ≤ waveKey L s l x y

theorem duo_bound (x y : Seat) : duo x y<1024 := by
  have k (w : Seat) : localRank w≤31 := Nat.min_le_left _ _
  have := k x; have := k y; unfold duo; omega

theorem line_sum (h : Thin L) (v : Level L) (fr : Five s i j k l) :
    Xi L i+Xi L j+Xi L k+Xi L l+Xi L s=5 :=
  ((totals L fr).1.trans (level_all h v fr).2.1)

theorem summit (h : Thin L) (v : Level L) :
    ∃ s i j k l x y z, Wave L s i j k l x y z ∧ Summit L s l x y := by
  let P (n : Nat) := ∃ s i j k l x y z, Wave L s i j k l x y z ∧ n=waveKey L s l x y
  have ne : ∃ n,P n := by
    obtain ⟨i,j,k,l,f,_⟩ := Albatross.sort L 0
    obtain ⟨x,y,z,u⟩ := build_wave h v f
    exact ⟨_,0,i,j,k,l,x,y,z,u,rfl⟩
  have bd : ∀ n,P n → n≤31744 := by
    rintro _ ⟨s,i,j,k,l,x,y,z,g,rfl⟩
    have := line_sum h v g.fr; have := duo_bound x y
    unfold waveKey; omega
  obtain ⟨_,⟨s,i,j,k,l,x,y,z,g,rfl⟩,t⟩ := Albatross.best P ne bd
  exact ⟨s,i,j,k,l,x,y,z,g,fun {f a b c d u r w} z' => t _ ⟨f,a,b,c,d,u,r,w,z',rfl⟩⟩

end Ternary.Canary
