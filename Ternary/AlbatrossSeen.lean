import Ternary.AlbatrossRead

/-! Move from a label witness to an actual letter. -/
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
def Seen (L : List (Box 5)) (i j k l s : Fin 5) (f : Ten → Bool) : Prop :=
  ∃ (v : Z) (a b c d : Fin 4), Keeps i j a ∧ Keeps i k b ∧ Keeps i l c ∧ Keeps i s d ∧
    Joint.Frame a b c d ∧ C (restrictList L i v) 0=0 ∧
    f (label (restrictList L i v) a b c d)=true

variable {p q : Ten} {f : Ten → Bool}

theorem observed (H : Hub L s o) (fr : Five s i j k l) (y : Read L i j k l s p q)
    (m : price p+2*price q<154) (t : peek p q f=true) : Seen L i j k l s f := by
  obtain ⟨d,a,b,c,ds,aj,bk,cl,dj,ak,al,dk,dl,bl,_⟩ := Zinc.remaining fr
  have h := Zinc.frame_intro ak al dj bl dk.symm dl.symm
  have z (v : Z) : C (restrictList L i v) 0=0 := by
    have u := one_cut L i v; rw [H.noPoints,H.rest i fr.1.symm] at u
    omega
  have r (v : Z) := honest (restrict_double H.double i v) (z v) h
  have jn := actual L fr aj bk cl ds
  rw [y.1,y.2] at jn
  obtain ⟨v,e⟩ : ∃ u, f (label (restrictList L i u) a b c d)=true := by
    rcases jn.seen (r 0) (r 1) (r 2) m t with g|g|g
    · exact ⟨0,g⟩
    · exact ⟨1,g⟩
    · exact ⟨2,g⟩
  exact ⟨v,a,b,c,d,aj,bk,cl,ds,h,z v,e⟩

theorem rejected (H : Hub L s o) (fr : Five s i j k l) (y : Read L i j k l s p q)
    (m : price p+2*price q<162) (t : full p q=false) : False := by
  obtain ⟨d,a,b,c,ds,aj,bk,cl,dj,ak,al,dk,dl,bl,_⟩ := Zinc.remaining fr
  have h := Zinc.frame_intro ak al dj bl dk.symm dl.symm
  have z (v : Z) : C (restrictList L i v) 0=0 := by
    have u := one_cut L i v; rw [H.noPoints,H.rest i fr.1.symm] at u
    omega
  have r (v : Z) := honest (restrict_double H.double i v) (z v) h
  have jn := actual L fr aj bk cl ds
  rw [y.1,y.2] at jn
  have g := jn.allTested (r 0) (r 1) (r 2) m
  rw [t] at g
  contradiction

end Ternary.Albatross
