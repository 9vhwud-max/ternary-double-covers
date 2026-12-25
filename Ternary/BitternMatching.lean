import Ternary.BitternLoss

/-! A tight cut through the double point must support a fourfold matching. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross hiding gate test tailOK
open Zinc (Five Keeps)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
variable {L : List (Box 5)} {A : List (Box 6)} {s i j k l : Fin 5}
def Matching (z : Ten) : Prop :=
  (z.e=4 ∧ z.j=4) ∨ (z.f=4 ∧ z.i=4) ∨ (z.g=4 ∧ z.h=4)

structure PointCut (z : Ten) : Prop where
  fee : price z=32 ∨ 40≤price z
  common : price z=32 → Matching z

theorem arithmetic {e f g h i j : Nat}
    (a : e+f+g=4 ∧ (e=4 ∨ f=4 ∨ g=4))
    (b : e+h+i=4) (c : f+h+j=4) (d : g+i+j=4) :
    (e=4 ∧ j=4) ∨ (f=4 ∧ i=4) ∨ (g=4 ∧ h=4) := by
  obtain ⟨u,w|w|w⟩ := a
  · exact .inl ⟨w,by omega⟩
  · exact .inr (.inl ⟨w,by omega⟩)
  · exact .inr (.inr ⟨w,by omega⟩)

theorem point_cut {A : List (Box 4)} {a b c d : Fin 4}
    (h : Double A) (z : C A 0=2) (f : Joint.Frame a b c d) :
    PointCut (label A a b c d) := by
  have t := paid h z f
  refine ⟨by omega,?_⟩
  intro u
  have q := (at_center h z f (by omega)).edge u
  have r := labelled A f
  have fee : 7*C A 0+6*C A 1+4*C A 2=46 := by
    unfold price at u; rw [r.1,r.2] at u; omega
  have ⟨ab,ac,ad,bc,bd,cd,_⟩ := f
  have b₁ := ((Zinc.pattern h (Zinc.frame_intro ab.symm bc bd ac ad cd) fee (.inl z)).1 z).2
  have c₁ := ((Zinc.pattern h (Zinc.frame_intro ac.symm bc.symm cd ab ad bd) fee (.inl z)).1 z).2
  have d₁ := ((Zinc.pattern h (Zinc.frame_intro ad.symm bd.symm cd.symm ab ac bc) fee (.inl z)).1 z).2
  simp only [Xij_symm A b a,Xij_symm A c a,Xij_symm A d a,Xij_symm A c b,Xij_symm A d b,
    Xij_symm A d c] at b₁ c₁ d₁
  simp only [Matching,label] at q ⊢
  exact arithmetic q b₁ c₁ d₁

def holds (p q : Ten) := decide
  ((4≤p.e+q.e ∧ 4≤p.j+q.j) ∨ (4≤p.f+q.f ∧ 4≤p.i+q.i) ∨ (4≤p.g+q.g ∧ 4≤p.h+q.h))

def twice (p q : Ten) :=
  let xs := candidates p q
  xs.any fun x => xs.any (totalOK p q x)

def gate (p q : Ten) :=
  decide (124≤price p+2*price q) &&
    (decide (140≤price p+2*price q) || holds p q ||
      (decide (132≤price p+2*price q) && twice p q))

theorem go {p q x y z : Ten} (h : Join p q x y z) (a : Honest x) (b : Honest y)
    (w : PointCut z) : gate p q=true := by
  have u := h.total
  have := a.at_least
  have := b.at_least
  have := w.fee
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  by_cases t : 140≤price p+2*price q
  · exact .inl (.inl t)
  rcases w.fee with r|r
  · left; right
    have k := h.turn.turn.le
    have v := w.common r
    simp only [bound,Bool.and_eq_true,decide_eq_true_eq] at k
    obtain ⟨⟨⟨⟨⟨⟨_,e⟩,f⟩,g⟩,n⟩,i⟩,j⟩ := k
    apply decide_eq_true
    rcases v with ⟨s,t⟩|⟨s,t⟩|⟨s,t⟩
    · exact .inl ⟨s ▸ e,t ▸ j⟩
    · exact .inr (.inl ⟨s ▸ f,t ▸ i⟩)
    · exact .inr (.inr ⟨s ▸ g,t ▸ n⟩)
  right
  refine ⟨by omega,?_⟩
  have X : x ∈ candidates p q := List.mem_filter.mpr ⟨a.minimal (by omega),h.le⟩
  have Y : y ∈ candidates p q := List.mem_filter.mpr ⟨b.minimal (by omega),h.turn.le⟩
  exact List.any_eq_true.mpr ⟨x,X,List.any_eq_true.mpr ⟨y,Y,h.pair⟩⟩

end Ternary.Bittern
