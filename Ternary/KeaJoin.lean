import Ternary.KeaPivot

/-! Cover each occurrence by two sections with just one extra incidence. -/
namespace Ternary.Kea
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem pick_letters (v : Fin 3) :
    ∃ u w, (Side.omitOne v).hit u=1 ∧ (Side.omitOne v).hit w=1 ∧
      ∀ s : Side, s≠.one v → s.hit u+s.hit w=1+(if s=.omitOne v then 1 else 0) := by
  have t : ∀ v : Fin 3, ∃ u w, (Side.omitOne v).hit u=1 ∧ (Side.omitOne v).hit w=1 ∧
      (∀ a, a≠v → (Side.one a).hit u+(Side.one a).hit w=1) ∧
      ∀ a, (Side.omitOne a).hit u+(Side.omitOne a).hit w=1+(if a=v then 1 else 0) := by
    decide +kernel
  obtain ⟨u,w,g,f,a,b⟩ := t v
  refine ⟨u,w,g,f,?_⟩
  intro s e
  cases s with
  | one t => simpa using a t (by simpa using e)
  | omitOne t => simpa using b t

theorem meet_count {v u w : Fin 3}
    (r : ∀ b∈L, axis b i≠.one v)
    (f : ∀ s : Side, s≠.one v → s.hit u+s.hit w=1+(if s=.omitOne v then 1 else 0)) :
    (restrictList L i u).length+(restrictList L i w).length=L.length+pop L i v := by
  have z (t) : (restrictList L i t).length=total L (fun b => (axis b i).hit t) := by
    simpa only [total_const,Nat.one_mul,Nat.mul_one] using
      restrict_total L i t (fun _ => 1)
  rw [z,z,←total_plus,pop]
  clear z
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [total_cons,total_cons,List.length_cons,f _ (r _ List.mem_cons_self),
      ih (fun a ha => r _ (List.mem_cons_of_mem _ ha))]
    omega

structure Team (A B : List (Box d)) : Prop where
  left : FlareCut.Balanced A
  right : FlareCut.Balanced B
  two : 2≤A.length
  order : A.length≤B.length
  shared : ∃ a, a∈A ∧ a∈B

def Span (L : List (Box (d+1))) (i : Fin (d+1)) (A : List (Box d)) :=
  ∀ b∈L, shrink b i∈A

end Ternary.Kea
