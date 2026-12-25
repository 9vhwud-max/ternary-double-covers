import Ternary.AlbatrossAnchor

/-! All three crossing letters see at least two occurrences. -/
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
theorem bar {A : List (Box 4)} {a b c d : Fin 4} (h : Double A)
    (z : C A 0=2) (f : Joint.Frame a b c d)
    (sa : Xi A a=0) (sb : Xi A b=0) (sc : Xi A c=0) (sd : Xi A d=0)
    (ab : Xij A a b=0) (ac : Xij A a c=0) (ad : Xij A a d=4) (v : Z) :
    2≤Y A a d v := by
  have ⟨ij,ik,il,_⟩ := f
  have u (w : Z) (e : C (restrictList A a w) 0=0) :
      Y A a d w=3 := by
    have g := Wren.low_parity (restrict_double h a w)
    rw [e,← sumY A a w,four_sum f,Wren.diag] at g
    have b₀ := Y_cap A a b ij w
    have c₀ := Y_cap A a c ik w
    have d₀ := Y_cap A a d il w
    have := Wren.no_unit h a d w e
    omega
  obtain ⟨v₁,v₂,r₁,r₂,r₃⟩ := Sora.other v
  have s := Wren.empty_faces A a
  rw [Sora.perm3 _ r₁ r₂ r₃] at s
  have t := Y_sum A a d il
  rw [Sora.perm3 _ r₁ r₂ r₃] at t
  by_cases e : C (restrictList A a v) 0=0
  · have := u v e; omega
  have := Wren.empty_even (restrict_double h a v)
  have := u v₁ (by omega)
  have := u v₂ (by omega)
  omega

def scant (x : Ten) := decide (x.j≤1)

theorem isolated (H : Hub L s o) (fr : Five s i j k l)
    {p q : Ten} (y : Read L s i j k l p q)
    (m : price p+2*price q=112) (z : card1 p=0) (w : card1 q=0)
    (a₀ : p.e≤4) (b₀ : p.f≤3) (c₀ : p.g=0)
    (d₀ : q.e=0) (e₀ : q.f=0) (g₀ : q.g=4)
    (miss : Seen L i j k l s scant) : False := by
  obtain ⟨d,a,b,c,dl,ai,bj,ck,ad,ab,ac,db,dc,bc,_⟩ := Zinc.remaining (focus fr)
  have f := Zinc.frame_intro ab ac ad bc db.symm dc.symm
  let x := fun v => label (restrictList L s v) a b c d
  have jn := actual L (focus fr) ai bj ck dl
  rw [y.1,y.2] at jn
  change Join p q (x 0) (x 1) (x 2) at jn
  have col (v : Z) : card1 (x v)=0 := by
    have h := jn
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h
    unfold Spruce.Rib at h₁ h₂ h₃ h₄
    unfold card1 at z w ⊢
    rcases Sora.three v with rfl|rfl|rfl <;> omega
  have r (v : Z) := at_center (restrict_double H.double s v) (two H v) f (col v)
  obtain ⟨v,ev⟩ : ∃ v, Quart (x v) := by
    rcases find_quart jn (r 0) (r 1) (r 2) m a₀ b₀ c₀ d₀ e₀ g₀ with t|t|t
    · exact ⟨0,t⟩
    · exact ⟨1,t⟩
    · exact ⟨2,t⟩
  have u := col v
  simp only [x,card1,label] at u
  obtain ⟨t,_,_,c',d',_,_,cl,ds,_,_,low⟩ := miss
  have high := bar (restrict_double H.double s v) (two H v) f
    (by omega) (by omega) (by omega) (by omega) ev.1 ev.2.1 ev.2.2 t
  have h := Spruce.cross_charge L ai dl ds cl fr.2.2.2.1 fr.2.2.2.2.2.2.1 v t
  have zero : Xij L i l=0 := by rw [← c₀,← y.1]; rfl
  unfold scant at low
  replace low := of_decide_eq_true low
  simp only [label] at low
  rw [Xij_symm (restrictList L i t) d' c'] at h
  omega

end Ternary.Albatross
