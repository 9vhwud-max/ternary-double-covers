import Ternary.SilvereyeWait

/-! Three binary tickets or one binary ticket with one able to use all letters. -/
namespace Ternary.Silvereye
open Lower Chart
set_option maxHeartbeats 2730000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Kittiwake
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {C : List (Ticket d)} {P Q : Ticket d} {S : Fin d → Prop}
  {D : List (Ticket (d+1))} {i : Fin (d+1)}

def Three (A M : List (Box d)) (S : Fin d → Prop) (i : Fin d) :=
  ∃ P Q R : Ticket d, NarrowOn P S ∧ NarrowOn Q S ∧ NarrowOn R S ∧
    ∀ x, Source A M i x → fitsOn S P x ∨ fitsOn S Q x ∨ fitsOn S R x

def Tandem (A M : List (Box d)) (S : Fin d → Prop) (i : Fin d) :=
  ∃ P Q : Ticket d, SimpleOn P S ∧ NarrowOn Q S ∧
    ∀ x, Source A M i x → fitsOn S P x ∨ fitsOn S Q x

theorem simple_of_narrow (h : NarrowOn P S) : SimpleOn P S := fun _ a => .inl (h _ a)

theorem issue_three (p : FlareCut.Balanced L) (h : Stack D) (a : Inactive D (Solo L))
    (e : Solo L i) (z : Three L U (Solo L) i) :
    ∃ F, Repairs L U i F ∧ Fee L D i F ∧ Stack (F ++ route D i none) ∧
      Inactive (F ++ route D i none) (sub i (Solo L)) := by
  have b : BinaryAt D i := fun _ m => a _ m _ e
  have w := binary_bill b
  have hs := stack_route h i none
  have hn : Inactive (route D i none) (sub i (Solo L)) := inactive_down a (fun _ t => t)
  by_cases t : Tri L i
  · obtain ⟨P,Q,R,hp,hq,hr,g⟩ := z
    let H := guardRow (Solo L) i
    refine ⟨[H P,H Q,H R],?_,?_,?_,?_⟩
    · intro x u v
      have y := issued p i x u v
      rcases g _ y with u|u|u
      · exact ⟨H P,by simp,covered p (fun _ t => t) y u⟩
      · exact ⟨H Q,by simp,covered p (fun _ t => t) y u⟩
      exact ⟨H R,by simp,covered p (fun _ t => t) y u⟩
    · have := reach_all t e
      have u : live L≤1 := by unfold live;split <;> decide
      simp only [Fee,List.length_cons,List.length_nil];omega
    · have sr := push_guard hs hn (simple_of_narrow hr)
      have br := fixed_guard hn hr
      have sq := push_guard sr br (simple_of_narrow hq)
      exact push_guard sq (fixed_guard br hq) (simple_of_narrow hp)
    exact fixed_guard (fixed_guard (fixed_guard hn hr) hq) hp
  refine ⟨[],empty_issue p t,?_,hs,hn⟩
  have := reach_base L i
  unfold Fee
  rw [List.length_nil]; omega

def PointsTo (P : Ticket d) (S G : Fin d → Prop) :=
  ∀ j, S j → 2<width (P j) → G j

def Aimed (A M : List (Box d)) (S G : Fin d → Prop) (i : Fin d) :=
  ∃ P Q : Ticket d, SimpleOn P S ∧ NarrowOn Q S ∧ PointsTo P S G ∧
    ∀ x, Source A M i x → fitsOn S P x ∨ fitsOn S Q x

def Directed (C : List (Ticket d)) (S G : Fin d → Prop) :=
  ∀ P∈C, PointsTo P S G

theorem inactive_points {G : Fin d → Prop} (h : Inactive C S) : Directed C S G :=
  fun P hP j hj hk => False.elim (Nat.not_lt_of_le (h P hP j hj) hk)

theorem aim_guard {G R : Fin (d+1) → Prop} {V : Ticket (d+1)}
    (h : Inactive C (sub i R)) (hp : PointsTo V R G) :
    Directed (guardRow R i V::C) (sub i R) (sub i G) := by
  intro Q hQ
  rcases List.mem_cons.mp hQ with rfl|a
  · intro j e
    have he : guardRow R i V j=V (old i j) := by
      funext u; simp [guardRow,show R (old i j) from e]
    rw [he]; exact hp _ e
  exact inactive_points h _ a

theorem issue_aimed {G : Fin (d+1) → Prop} (p : FlareCut.Balanced L) (h : Waiting D (Solo L))
    (e : Solo L i) (z : Aimed L U (Solo L) G i)
    (m : BinaryAt D i → Inactive D (Solo L)) :
    ∃ F, Repairs L U i F ∧ Fee L D i F ∧ Waiting (F ++ route D i none) (sub i (Solo L)) ∧
      Directed (F ++ route D i none) (sub i (Solo L)) (sub i G) := by
  have w := head_price h.1 (j:=i) (fun _ b => h.2 _ b _ e)
  have hs := stack_route h.1 i none
  have hn := discharge h e m
  by_cases t : Tri L i
  · obtain ⟨P,Q,hp,hq,ha,g⟩ := z
    let H := guardRow (Solo L) i
    refine ⟨[H P,H Q],?_,?_,⟨?_,fixed_guard hn hq⟩,aim_guard (fixed_guard hn hq) ha⟩
    · intro x u v
      have y := issued p i x u v
      rcases g _ y with u|u
      · exact ⟨H P,by simp,covered p (fun _ t => t) y u⟩
      exact ⟨H Q,by simp,covered p (fun _ t => t) y u⟩
    · have := reach_all t e
      have u : live L≤1 := by unfold live;split <;> decide
      simp only [Fee,List.length_cons,List.length_nil];omega
    exact push_guard (push_guard hs hn (simple_of_narrow hq)) (fixed_guard hn hq) hp
  refine ⟨[],empty_issue p t,?_,⟨hs,rest_inactive hn⟩,inactive_points hn⟩
  have := reach_base L i
  unfold Fee
  rw [List.length_nil]; omega

theorem issue_tandem (p : FlareCut.Balanced L) (h : Waiting D (Solo L))
    (e : Solo L i) (z : Tandem L U (Solo L) i)
    (m : BinaryAt D i → Inactive D (Solo L)) :
    ∃ F, Repairs L U i F ∧ Fee L D i F ∧ Waiting (F ++ route D i none) (sub i (Solo L)) := by
  obtain ⟨P,Q,hp,hq,g⟩ := z
  obtain ⟨F,r,b,k,_⟩ := issue_aimed (G:=fun _ => True) (U:=U) p h e
    ⟨P,Q,hp,hq,fun _ _ _ => trivial,g⟩ m
  exact ⟨F,r,b,k⟩

end Ternary.Silvereye
