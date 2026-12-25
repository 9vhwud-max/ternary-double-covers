import Ternary.AlbatrossLeaves

/-! Glue disjoint finite checks; pass from counts of an actual cover to a surviving leaf. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Sora (Hub)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
open Zinc (Keeps Five)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}
theorem fiscal_ok {p q : Ten} {c t : Nat} (m : Spruce.mass q=t)
    (n : Spruce.mass p=c) (r : p.d+p.g+p.i+p.j≠1)
    (h : allRows p q=true) : fiscal c t p=true := by
  have u := early_ok h
  have z := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h).1).1).1).1
  simp only [quick,cash0,cash1,cash2,cash3,early,Bool.and_eq_true] at u
  obtain ⟨⟨⟨a,b⟩,w⟩,d⟩ := u
  unfold pay4 central at z
  replace a := of_decide_eq_true a
  replace b := of_decide_eq_true b
  replace w := of_decide_eq_true w
  replace d := of_decide_eq_true d
  replace z := of_decide_eq_true z
  simp only [price,card1,card2] at a b w d z
  unfold Spruce.mass at m n
  simp only [fiscal,Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · clear a b w d
    unfold star; apply decide_eq_true; omega
  · clear b w d z r
    unfold can; apply decide_eq_true; omega
  · clear a w d z r
    unfold can; apply decide_eq_true; omega
  · clear a b d z r
    unfold can; apply decide_eq_true; omega
  · clear a b w z r
    unfold can; apply decide_eq_true; omega

def index (p : Ten) :=
  1419857*p.d+83521*p.e+4913*p.f+289*p.g+17*p.h+p.i

def zone (lo hi a b c t : Nat) :=
  pairSweep lo hi c t fun p =>
    !decide (a≤index p ∧ index p<b) || tripleSweep p t wanted

def Patch (lo hi a b c t : Nat) : Prop :=
  ∀ w, a≤w → w<b → ∃ i j, i≤w ∧ w<j ∧ zone lo hi i j c t=true

def Safe (lo hi c t : Nat) : Prop :=
  ∀ z, lo≤z → z<hi → ∃ u v, u≤z ∧ z<v ∧ Patch u v 0 25000000 c t

variable {lo mid hi a b d c t : Nat}

theorem leaf (h : zone lo hi a b c t=true) : Patch lo hi a b c t :=
  fun _ x y => ⟨a,b,x,y,h⟩

theorem splice (h : Patch lo hi a b c t) (k : Patch lo hi b d c t) :
    Patch lo hi a d c t := by
  intro z x y
  rcases Nat.lt_or_ge z b with u|u
  · exact h z x u
  · exact k z u y

theorem sealedBand (h : Patch lo hi 0 25000000 c t) : Safe lo hi c t :=
  fun _ x y => ⟨lo,hi,x,y,h⟩

theorem link (h : Safe lo mid c t) (k : Safe mid hi c t) : Safe lo hi c t := by
  intro z a b
  rcases Nat.lt_or_ge z mid with u|u
  · exact h z a u
  · exact k z u b

theorem output (H : Hub L s o) (m : c≤16) (a : C L 2=c) (b : C L 3=t)
    (ok : Safe 0 17000 c t) :
    ∃ i j k l, Five s i j k l ∧ wanted (pairs5 L i j k l s) (triples5 L i j k l s)=true := by
  obtain ⟨i,j,k,l,fr,r⟩ := sort L s
  refine ⟨i,j,k,l,fr,?_⟩
  have u := (Finch.mass_pairs L fr).trans a
  have v := (Finch.mass_triples L fr).trans b
  have h := all_ok H fr
  have y := Finch.screen H fr
  simp only [Finch.edgeTest,decide_eq_true_eq] at y
  obtain ⟨_,_,_,_,_,w,_⟩ := y
  have nn := fiscal_ok v u w h
  obtain ⟨x,z,q,q',test⟩ := ok (rank (pairs5 L i j k l s)) (Nat.zero_le _)
    (by unfold rank; unfold Spruce.mass at u; omega)
  obtain ⟨i₀,j₀,p₀,p₁,T⟩ := test (index (pairs5 L i j k l s)) (Nat.zero_le _)
    (by unfold index; unfold Spruce.mass at u; omega)
  unfold zone at T
  have g := visit_actual H fr r T a b m nn ⟨q,q'⟩
  have res := pass g (decide_eq_true ⟨p₀,p₁⟩)
  have ff := fuel_ok H fr
  rw [b] at ff
  exact triple_use _ _ res v ff (Merlin.row_test H fr) h

end Ternary.Albatross
