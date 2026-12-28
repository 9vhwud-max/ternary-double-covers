import Ternary.SheathbillFront

/-! Crossing prices 238 versus 234 rule out parallel lines. -/
namespace Ternary.Sheathbill
open Lower Chart
set_option maxHeartbeats 2460000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater Potoo Jacamar Saddleback
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

variable {r z : I}

theorem Solo.rear (F : Solo L z) (x : Xi L t=0) (y : Xi L j=0)
    (v : nPair L t 2=4) (w : nPair L j 2=4)
    (ti : t≠i) (ji : j≠i) (l : Xij L t i=0) (k : Xij L j i=0) :
    5*(62+Saddleback.S L i)≤
      5*(4*degree L i+ticket L t i+ticket L j i)+23*Xi L i := by
  have u₀ := eleven F.double F.a F.b ti; have u₁ := eleven F.double F.a F.b ji
  unfold Saddleback.ticket Saddleback.S at u₀ u₁ ⊢
  rcases F.shape i with a|a
  · have := F.cap a
    have q := blank_price F.double F.a F.b F.c a
    by_cases g : degree L i=10
    · have e := q.2 (by omega); omega
    omega
  have := full_hub F.double F.a F.b F.c a; omega

theorem Solo.reject (F : Solo L z) (T : C L 3=16) (f : Frame L s u a b c t j) : False := by
  obtain ⟨e,x,y,p,v,w,l,k⟩ := F.front T f
  have q := reorder f.sep
  have m := combined f F.b F.c T
  have b₀ := (balance L q F.b F.c).1
  have b₁ := (Cockatiel.readout L q).2.2
  obtain ⟨_,_,_,_,_,_,ta,tb,tc,ja,jb,jc,_⟩ := q
  unfold Cockatiel.span at l k
  have f₀ := F.rear x y v w ta ja (by omega) (by omega)
  have f₁ := F.rear x y v w tb jb (by omega) (by omega)
  have f₂ := F.rear x y v w tc jc (by omega) (by omega)
  have := F.b
  have := s_mark f; have := F.floor s; have := at_least_two F.double F.a F.b s
  unfold Cockatiel.head at b₁
  unfold sixFees D at m
  have : Saddleback.S L t=4 := by unfold Saddleback.S; omega
  have : Saddleback.S L j=4 := by unfold Saddleback.S; omega
  omega

theorem twins (h : Double L) (m : L.length=78) : ∃ r z, Petrel.Twin L r z := by
  obtain ⟨A,B,K,T,_⟩ := Saddleback.only_ten h m
  obtain ⟨z,y⟩ := find_odd (Xi L) (by rw [sum_Xi,B])
  have n := Xi_no_one h A z
  by_cases e : ∃ r, r≠z ∧ 0<Xi L r
  · obtain ⟨r,rz,x⟩ := e
    have := Xi_no_one h A r
    have t := Sora.sum_two_le (Xi L) rz; rw [sum_Xi,B] at t
    have g (i : I) (ir : i≠r) (iz : i≠z) : Xi L i=0 := by
      have w := Sora.sum_three_le (Xi L) ir iz rz
      rw [sum_Xi,B] at w; omega
    exact ⟨r,z,h,A,B,K,rz,by omega,by omega,g⟩
  have g (i : I) : Xi L i=Xi L z*(if i=z then 1 else 0) := by
    by_cases r : i=z
    · simp [r]
    have : ¬0<Xi L i := fun x => e ⟨i,r,x⟩
    rw [ite_eq_right r]; omega
  have q := sum_Xi L
  rw [funext g,sumI_mul,sumI_delta,Nat.mul_one,B] at q
  have F : Solo L z := ⟨h,A,B,K,q⟩
  obtain ⟨s,u,a,b,c,t,j,f⟩ := Bateleur.have_frame h m
  exact (F.reject T f).elim

end Ternary.Sheathbill
