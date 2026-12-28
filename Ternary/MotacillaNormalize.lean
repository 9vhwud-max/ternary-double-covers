import Ternary.MotacillaChanged

/-! Normalize both centres while retaining the original list. -/
namespace Ternary.Motacilla
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}

variable {δ₀ : Bool}
theorem rear_cycle (f : Six s a b c t j) : Six s b c a t j := by
  obtain ⟨xsa,xsb,xsc,xst,xsj,xab,xac,xat,xaj,xbc,xbt,xbj,xct,xcj,xtj,k⟩ := f
  refine ⟨xsb,xsc,xsa,xst,xsj,xbc,xab.symm,xbt,xbj,xac.symm,xct,xcj,xat,xaj,xtj,?_⟩
  intro i; rcases k i with l|l|l|l|l|l <;> simp [l]

/-- No prior convention on the order of the rear triple is required. -/
theorem tables_exist (h : Double L) (m : L.length=78) (p : 2≤many L s) :
    ∃ (d : Bool) (D : Field d), D.L=L ∧ D.s=s := by
  obtain ⟨α,t,j,z⟩ := Groundjay.aligned h m p
  obtain ⟨u,v,o,n,r⟩ := Sora.other α
  obtain ⟨a,b,c,f⟩ := z u o
  obtain ⟨d,e,i,g⟩ := z v n
  obtain ⟨_,_,si,_,_,_,ti,_,_,ji,_⟩ := Palmchat.switch g.sep
  rcases rem_three (Palmchat.switch f.sep) si ti ji with k|k|k <;> subst i
  · have g' := reframeJ f.sep g
    exact ⟨false,⟨L,s,t,j,a,b,c,u,v,h,m,p,r,f,g'⟩,rfl,rfl⟩
  · have g' := reframeJ (rear_cycle f.sep) g
    exact ⟨true,⟨L,s,t,j,a,b,c,u,v,h,m,p,r,f,g'⟩,rfl,rfl⟩
  have g' := reframeJ (rear_cycle f.ab.sep) g
  exact ⟨true,⟨L,s,t,j,b,a,c,u,v,h,m,p,r,f.ab,g'⟩,rfl,rfl⟩

def Oriented (D : Field δ₀) (i : Pos) := Parallel D.L (D.axisAt i)

def Field.reverseJ (D : Field δ₀) : Field δ₀ :=
  ⟨D.L,D.s,D.j,D.t,D.a,D.b,D.c,D.u,D.v,D.cov,D.size,D.dbl,D.uv,D.fst.ij,D.snd.ij⟩

def Field.reverseA (D : Field false) : Field false :=
  ⟨D.L,D.s,D.t,D.j,D.b,D.a,D.c,D.u,D.v,D.cov,D.size,D.dbl,D.uv,D.fst.ab,D.snd.ab⟩

def Field.reverseC (D : Field true) : Field true :=
  ⟨D.L,D.s,D.t,D.j,D.c,D.b,D.a,D.v,D.u,D.cov,D.size,D.dbl,D.uv.symm,D.snd.ab,D.fst.ab⟩

end Ternary.Motacilla
