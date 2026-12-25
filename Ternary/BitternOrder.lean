import Ternary.BitternDoors

/-! Choose a maximal labelling using all five axes. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (honest Join actual outside inside price focus second_frame card1 card2)
open Zinc (Five Keeps)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
variable {L : List (Box 5)} {A : List (Box 6)} {s i j k l : Fin 5}
open Albatross (score leading sorted relabel best)

def front (p : Ten) : Prop := p.d≤p.c ∧ p.g≤p.b ∧ p.i≤p.a ∧ p.j≤p.a

set_option maxHeartbeats 3400000 in
theorem leading17 {p : Ten} (h : Spruce.mass p≤17) (r : sorted p=true) :
    leading p=true := by
  unfold Spruce.mass at h
  unfold sorted at r
  have high : score p < 35184372088832*p.a+1099511627776*p.b+1099511627776 := by
    unfold Albatross.score; omega
  have high' : score p < 35184372088832*p.a+35184372088832 := by
    unfold Albatross.score; omega
  have low (x : Ten) : 35184372088832*x.a+1099511627776*x.b≤score x := by
    unfold Albatross.score; omega
  have front {x : Ten} (t : score x≤score p) : x.a≤p.a := by
    have a := Nat.lt_of_le_of_lt (Nat.le_trans (low _) t) high'
    clear t high high' r h
    omega
  have later {x : Ten} (t : score x≤score p) (eq : x.a=p.a) : x.b≤p.b := by
    have a := Nat.lt_of_le_of_lt (Nat.le_trans (low _) t) high
    clear t high high' r h
    omega
  obtain ⟨a,_,_,_,b,c,d,e,_⟩ := of_decide_eq_true r
  exact decide_eq_true ⟨front a,later c rfl,later d rfl,later e rfl,front b⟩

theorem high {p : Ten} (h : Spruce.mass p≤17) (y : Ten) (t : score y≤score p) :
    y.a≤p.a ∧ (y.a=p.a → y.b≤p.b) ∧ (y.a=p.a → y.b=p.b → y.c≤p.c) := by
  unfold Spruce.mass at h
  have u : score p<35184372088832*p.a+1099511627776*p.b+34359738368*p.c+34359738368 := by
    unfold Albatross.score; omega
  have v : 35184372088832*y.a+1099511627776*y.b+34359738368*y.c≤score y := by
    unfold Albatross.score; omega
  omega

theorem further (fr : Five s i j k l) (m : C L 2≤17)
    (r : ∀ {u a b c d}, Five u a b c d →
        score (pairs5 L a b c d u) ≤ score (pairs5 L i j k l s)) :
    front (pairs5 L i j k l s) := by
  have y := high (Nat.le_trans (Nat.le_of_eq (Finch.mass_pairs L fr)) m)
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := fr
  have fl : Five l i j k s := by
    refine ⟨il.symm,jl.symm,kl.symm,sl.symm,ij,ik,si.symm,jk,sj.symm,sk.symm,?_⟩
    intro x; rcases all x with t|t|t|t|t <;> simp [t]
  have fk : Five k j i s l := by
    refine ⟨jk.symm,ik.symm,sk.symm,kl,ij.symm,sj.symm,jl,si.symm,il,sl,?_⟩
    intro x; rcases all x with t|t|t|t|t <;> simp [t]
  have fi : Five i k s j l := by
    refine ⟨ik,si.symm,ij,il,sk.symm,jk.symm,kl,sj,sl,jl,?_⟩
    intro x; rcases all x with t|t|t|t|t <;> simp [t]
  have fj : Five j l s i k := by
    refine ⟨jl,sj.symm,ij.symm,jk,sl.symm,il.symm,kl.symm,si,sk,ik,?_⟩
    intro x; rcases all x with t|t|t|t|t <;> simp [t]
  refine ⟨(y _ (r fl)).2.2 rfl rfl,(y _ (r fk)).2.1 ?_,(y _ (r fi)).1,(y _ (r fj)).1⟩
  exact Xij_symm L j i

theorem sort_all (L : List (Box 5)) (m : C L 2≤17) :
    ∃ s i j k l, Five s i j k l ∧ sorted (pairs5 L i j k l s)=true ∧
      front (pairs5 L i j k l s) := by
  let P (x : Nat) := ∃ s a b c d, Five s a b c d ∧ x=score (pairs5 L a b c d s)
  have ne : ∃ x, P x := by
    obtain ⟨i,j,k,l,f,_⟩ := Albatross.sort L 0
    exact ⟨_,0,i,j,k,l,f,rfl⟩
  have bd : ∀ x, P x → x≤35184372088832*C L 2 := by
    rintro x ⟨s,a,b,c,d,h,rfl⟩
    have e := Finch.mass_pairs L h
    unfold Spruce.mass at e; unfold Albatross.score
    omega
  obtain ⟨x,⟨s,i,j,k,l,fr,rfl⟩,u⟩ := best P ne bd
  have top {v a b c d} (f : Five v a b c d) :=
    u _ ⟨v,a,b,c,d,f,rfl⟩
  exact ⟨s,i,j,k,l,fr,relabel fr top,further fr m top⟩

end Ternary.Bittern
