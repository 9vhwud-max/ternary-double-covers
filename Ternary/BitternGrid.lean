import Ternary.BitternPairs

/-! Combine the pair and triple tests and their proofs of completeness. -/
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
open Albatross (rank index pass)

def zone (lo hi a b c t : Nat) :=
  pairSweep lo hi c t fun p =>
    !decide (a≤index p ∧ index p<b) || tripleSweep p t (fun _ _ => false)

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

theorem impossible (H : Bare L) (R : Raised L A) (m : c≤17) (a : C L 2=c)
    (b : C L 3=t) (ok : Safe 0 18000 c t) : False := by
  obtain ⟨s,i,j,k,l,fr,r,y⟩ := sort_all L (by omega)
  have u := (Finch.mass_pairs L fr).trans a
  have v := (Finch.mass_triples L fr).trans b
  have h := all_ok H fr
  obtain ⟨x,z,q,q',test⟩ := ok (rank (pairs5 L i j k l s)) (Nat.zero_le _)
    (by unfold rank; unfold Spruce.mass at u; omega)
  obtain ⟨i₀,j₀,p₀,p₁,T⟩ := test (index (pairs5 L i j k l s)) (Nat.zero_le _)
    (by unfold index; unfold Spruce.mass at u; omega)
  unfold zone at T
  have ff := fuel_ok R fr
  rw [b] at ff
  have g := visit T u (leading17 (by omega) r) y (doors_ok R fr) (fifth_ok R fr)
    (blanks H fr) r ff.1 ⟨q,q'⟩
  have res := pass g (decide_eq_true ⟨p₀,p₁⟩)
  have := triple_use _ _ res v ff.2 h
  contradiction

end Ternary.Bittern
