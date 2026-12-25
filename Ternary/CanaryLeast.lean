import Ternary.CanaryRows

/-! A least-price axis supplies bounds in all four other directions. -/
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
variable {r : End4}

def Pick (L : List (Box 5)) (s i j k l : Fin 5) : Prop :=
  ∀ {t a b c d}, Five t a b c d → amount L s i j k l ≤ amount L t a b c d

theorem pick_low (h : Double L) (hh : amount L s i j k l=138) : Pick L s i j k l := by
  intro t a b c d f
  obtain ⟨u,v⟩ := (passage h f).low
  rw [hh,amount,v]
  omega

theorem pick_level (h : Thin L) (r : Level L) (fr : Five s i j k l) : Pick L s i j k l :=
  fun {_ _ _ _ _} g => Nat.le_of_eq ((level_all h r fr).2.2.trans (level_all h r g).2.2.symm)

structure Choice (p q : Seat) (r : End4) : Prop where
  cuts : Across p q r
  cost : G p q r=250
  low : lineCounts p q=true
  edges : support p q=true
  degrees : degreeOK p q=true
  first : paid p q≤paid (ext0 p q) (inc0 p q r)
  second : paid p q≤paid (ext1 p q) (inc1 p q r)
  third : paid p q≤paid (ext2 p q) (inc2 p q r)
  fourth : paid p q≤paid (ext3 p q) (inc3 p q r)

theorem choice (h : Thin L) (fr : Five s i j k l) (pick : Pick L s i j k l) :
    Choice (old L i j k l) (fresh L s i j k l) (back L i j k l) := by
  have lead {s' i' j' k' l'} (g : Five s' i' j' k' l') : amount L s i j k l≤amount L i' j' k' l' s' := by
    obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := g
    apply pick
    refine ⟨ij,ik,il,si.symm,jk,jl,sj.symm,kl,sk.symm,sl.symm,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  have u := lead fr
  have w := lead (second_frame fr)
  have x := lead (Merlin.third_first fr)
  have y := lead (Merlin.last_first fr)
  refine ⟨across h.double fr,h.total fr,h.lineCounts_ok fr,support_ok h.double fr,
    degree_ok h.double fr,?_,?_,?_,?_⟩
  all_goals
    simp only [amount,inc0,inc1,inc2,inc3,ext0,ext1,ext2,ext3,
      back,old,fresh,outside,inside,Merlin.triple,
      Xij_symm L j i,Xij_symm L k i,Xij_symm L l i,
      Xij_symm L k j,Xij_symm L l j,Xij_symm L l k,Xij_symm L s i,
      Xij_symm L s j,Xij_symm L s k,Xij_symm L s l,
      count12 L j i,count12 L k i,count12 L l i,count12 L k j,count23 L _ k j,
      count12 L l j,count23 L _ l j,count12 L l k,count23 L _ l k,
      count12 L s i,count12 L s j,count12 L s k,count23 L _ s j,count23 L _ s k,
      count23 L _ s l] at u w x y ⊢
    assumption

end Ternary.Canary
